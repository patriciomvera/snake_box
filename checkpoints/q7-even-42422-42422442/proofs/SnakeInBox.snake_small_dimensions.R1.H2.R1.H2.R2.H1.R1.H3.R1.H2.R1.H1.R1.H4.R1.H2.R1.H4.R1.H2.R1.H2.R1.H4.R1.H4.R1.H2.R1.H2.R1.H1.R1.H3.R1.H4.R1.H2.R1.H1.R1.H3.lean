import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1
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
private def s35234 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359007) (lf 1153059509289091182) (lf 57349)) (node (lf 8486322024707295297670) (lf 1144014369366499382) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8523341879) (lf 7896017198347805163550) (lf 8523341879) (lf 8523341879)) (node (lf 7852597349) (lf 139653010145376) (lf 7852597349) (lf 7852597349))) (node (node (lf 1155085) (lf 3244369) (lf 9445624759837960749076) (lf 1155085)) (node (lf 26941189349391) (lf 963856092365504540) (lf 26941189349391) (lf 26941189349391)) (node (lf 57730333810761) (lf 7896071249239915102252) (lf 57730333810761) (lf 57730333810761)) (node (lf 1135037413930598604) (lf 1107970729880502284) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 117108257235091) (lf 10939990083) (lf 8707755012281399296048) (lf 117108257235091)) (node (lf 64325255864341) (lf 1135012669415194688) (lf 64325255864341) (lf 64325255864341)) (node (lf 16443416725) (lf 8265096203806836424750) (lf 16443416725) (lf 16443416725)) (node (lf 2023543) (lf 137999715860516) (lf 2023543) (lf 2023543))) (node (node (lf 1286173) (lf 1008895937332641822) (lf 9076897092324469669996) (lf 1286173)) (node (lf 12416639129) (lf 9371756723147742019612) (lf 12416639129) (lf 12416639129)) (node (lf 8389369941) (lf 9371954895824997842998) (lf 8389369941) (lf 8389369941)) (node (lf 141304358887615) (lf 1130538758749208632) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 729663413244969092) (lf 3309863) (lf 828759092217905160) (lf 729663413244969092)) (node (lf 127555698294948) (lf 1135017068199903304) (lf 127555698294948) (lf 127555698294948)) (node (lf 4362592313) (lf 7822338308443889827870) (lf 4362592313) (lf 4362592313)) (node (lf 7449944167) (lf 90170355646472) (lf 7449944167) (lf 7449944167))) (node (node (lf 13758603405) (lf 3391835) (lf 6494001601647080685604) (lf 13758603405)) (node (lf 131403519221903) (lf 1144001176972279838) (lf 131403519221903) (lf 131403519221903)) (node (lf 59928551710733) (lf 117659287601196) (lf 59928551710733) (lf 59928551710733)) (node (lf 139654017630382) (lf 1153059502846640142) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 7822230220957683957892) (lf 112160387203139) (lf 9445804919216218685488) (lf 7822230220957683957892)) (node (lf 6936804533563976614036) (lf 16912679036) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 135804653068439) (lf 9298023803242437673012) (lf 135804653068439) (lf 135804653068439)) (node (lf 140204310323415) (lf 1130512369261789222) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 999886538786652302) (lf 11544059948) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 516123) (lf 9371810766343270563868) (lf 516123) (lf 516123)) (node (lf 1826911) (lf 139650862661696) (lf 1826911) (lf 1826911)) (node (lf 70926889394241) (lf 1130538759688732742) (lf 70926889394241) (lf 70926889394241)))) (node (node (node (lf 1006706695) (lf 3473717) (lf 129749620555784) (lf 1006706695)) (node (lf 59926403964965) (lf 14362001475) (lf 59926403964965) (lf 59926403964965)) (node (lf 614467) (lf 9371909846634584522782) (lf 614467) (lf 614467)) (node (lf 16040911015) (lf 129752774836232) (lf 16040911015) (lf 16040911015))) (node (node (lf 11745222791) (lf 3342697) (lf 9445624768634053771300) (lf 11745222791)) (node (lf 4362477615) (lf 918829991696367662) (lf 4362477615) (lf 4362477615)) (node (lf 130306155323533) (lf 7084369475098456277038) (lf 130306155323533) (lf 130306155323533)) (node (lf 7047094321) (lf 1130538756333289492) (lf 7047094321) (lf 7047094321))) (node (node (lf 100615985504407) (lf 810737553593761820) (lf 8707908146763358076998) (lf 100615985504407)) (node (lf 93696104730989123407855654) (lf 8264852999531353325596) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1549291054346960968) (lf 139650057355316) (lf 1549291054346960968) (lf 1549291054346960968)) (node (lf 135256306679992) (lf 1153059504457252902) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 1368227) (lf 1008901980485607470) (lf 1368227) (lf 1368227)) (node (lf 2056363) (lf 138548935098396) (lf 2056363) (lf 2056363)) (node (lf 70925010280529) (lf 123158724870216) (lf 70925010280529) (lf 70925010280529)) (node (lf 3219847) (lf 130852286480472) (lf 3219847) (lf 3219847)))) (node (node (node (lf 891803995751956615) (lf 3375425) (lf 9445561705045130936332) (lf 891803995751956615)) (node (lf 97318390243469) (lf 1135030262339436640) (lf 97318390243469) (lf 97318390243469)) (node (lf 12027736542807803314182) (lf 98967589650476) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 16040943787) (lf 738675560435449868) (lf 16040943787) (lf 16040943787))) (node (node (lf 5570207763) (lf 3187075) (lf 9445561719338782097446) (lf 5570207763)) (node (lf 7717969971) (lf 1144013271600185396) (lf 7717969971) (lf 7717969971)) (node (lf 5839167571) (lf 109962840309806) (lf 5839167571) (lf 5839167571)) (node (lf 68727329415221) (lf 1130534358420930582) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 101715094462613) (lf 783713201077731358) (lf 9445831958406169002064) (lf 101715094462613)) (node (lf 9076653869361651826838) (lf 7084333436405832597532) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1827027) (lf 9371846809433940754486) (lf 1827027) (lf 1827027)) (node (lf 114852565098911132447113276) (lf 1130534360165761072) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 125906229502117) (lf 1135006070465912884) (lf 125906229502117) (lf 125906229502117)) (node (lf 12953559197) (lf 7822194193255813709854) (lf 12953559197) (lf 12953559197)) (node (lf 843843) (lf 7896161338824648720460) (lf 843843) (lf 843843)) (node (lf 3195149) (lf 1153059508886437992) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 155659) (lf 3244321) (lf 1153059509825962102) (lf 155659)) (node (lf 12416589991) (lf 12886237248) (lf 12416589991) (lf 12416589991)) (node (lf 12953575607) (lf 7527091324072197799966) (lf 12953575607) (lf 12953575607)) (node (lf 7852564517) (lf 9371954912317672259668) (lf 7852564517) (lf 7852564517))) (node (node (lf 9887652997285959254020) (lf 3473749) (lf 9076897043945958047764) (lf 9887652997285959254020)) (node (lf 61026184060943) (lf 774706007527227422) (lf 61026184060943) (lf 61026184060943)) (node (lf 14027399367) (lf 7527172396562072010796) (lf 14027399367) (lf 14027399367)) (node (lf 9298226494919463764140) (lf 1130493675953225742) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 99516339658901) (lf 86871619690526) (lf 8781587024572645507120) (lf 99516339658901)) (node (lf 93091568025198314593337364) (lf 963880281621315656) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 48934106488855) (lf 9298122879135705120814) (lf 48934106488855) (lf 48934106488855)) (node (lf 13798700558169410289718) (lf 1071946881670430756) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 103914386137229) (lf 1144003926154002462) (lf 103914386137229) (lf 103914386137229)) (node (lf 12416622745) (lf 7822239228152575868956) (lf 12416622745) (lf 12416622745)) (node (lf 8389369885) (lf 7896107289032050409536) (lf 8389369885) (lf 8389369885)) (node (lf 9445881521099733975230) (lf 1130517868967493702) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 2483101701) (lf 3391789) (lf 1062946276330831880) (lf 2483101701)) (node (lf 7181017131) (lf 954875276826345539) (lf 7181017131) (lf 7181017131)) (node (lf 70922862534705) (lf 9371864810638310735902) (lf 70922862534705) (lf 70922862534705)) (node (lf 7986864231) (lf 96767425511432) (lf 7986864231) (lf 7986864231))) (node (node (lf 112711552835717) (lf 3539291) (lf 7305703376888051138596) (lf 112711552835717)) (node (lf 105015105872015) (lf 864785696656195628) (lf 105015105872015) (lf 105015105872015)) (node (lf 12249052440094493458444) (lf 7896161321232462676012) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 7449976881) (lf 792718756500865044) (lf 7449976881) (lf 7449976881))) (node (node (lf 47832446984211) (lf 116558433779779) (lf 8781713129760258621496) (lf 47832446984211)) (node (lf 9002857884217955877012) (lf 1144030863786229844) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1108007568553951382) (lf 7896107282434980642868) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16577896681) (lf 137999850078246) (lf 16577896681) (lf 16577896681))) (node (node (lf 4362330141) (lf 1008900885470511148) (lf 4362330141) (lf 4362330141)) (node (lf 1548467) (lf 8265042150715703230492) (lf 1548467) (lf 1548467)) (node (lf 8523604055) (lf 9371900858127027437632) (lf 8523604055) (lf 8523604055)) (node (lf 141304359002305) (lf 1062963871671484496) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 1543626759) (lf 3424567) (lf 1071986461069115400) (lf 1543626759)) (node (lf 33538124849165) (lf 16912769148) (lf 33538124849165) (lf 33538124849165)) (node (lf 13758963845) (lf 6715398563727063498796) (lf 13758963845) (lf 13758963845)) (node (lf 9076870068535266164902) (lf 134150821412872) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 783713206178758790) (lf 3408241) (lf 8781587017975575740452) (lf 783713206178758790)) (node (lf 106114751783085) (lf 1008901984243941422) (lf 106114751783085) (lf 106114751783085)) (node (lf 8707854109071898132620) (lf 7822239238048180518958) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 13577380159482652917808) (lf 1130493676490096662) (lf 13577380159482652917808) (lf 13577380159482652917808))) (node (node (lf 118209782161559) (lf 900805692213452828) (lf 9445795924111591833670) (lf 118209782161559)) (node (lf 105015777091751) (lf 6715389547731715719196) (lf 105015777091751) (lf 105015777091751)) (node (lf 761883) (lf 9298167918430513791028) (lf 761883) (lf 761883)) (node (lf 1040507) (lf 891809493645049904) (lf 1040507) (lf 1040507))) (node (node (lf 29140078338053) (lf 819754099167117364) (lf 29140078338053) (lf 29140078338053)) (node (lf 4362575925) (lf 9371900838335818137628) (lf 4362575925) (lf 4362575925)) (node (lf 141302345474257) (lf 9298113886230101524552) (lf 141302345474257) (lf 141302345474257)) (node (lf 3416479) (lf 140747891277912) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1188989884648439812) (lf 3522881) (lf 9445831921022773657612) (lf 1188989884648439812)) (node (lf 103915460010125) (lf 1144052854756982908) (lf 103915460010125) (lf 103915460010125)) (node (lf 126458200129735) (lf 9371756731943835041836) (lf 126458200129735) (lf 126458200129735)) (node (lf 68726792478765) (lf 828747552983023628) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 12013723795) (lf 3416479) (lf 9076861025044543668262) (lf 12013723795)) (node (lf 12282388627) (lf 12215058486) (lf 12282388627) (lf 12282388627)) (node (lf 16309215443) (lf 9298059828740921819182) (lf 16309215443) (lf 16309215443)) (node (lf 13724904574675183108148) (lf 1153059503383511062) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 101165338640532) (lf 819741998096760862) (lf 1108015258624950360) (lf 101165338640532)) (node (lf 171527639580724) (lf 7822203199355556839452) (lf 171527639580724) (lf 171527639580724)) (node (lf 1728715) (lf 9298077847537477845046) (lf 1728715) (lf 1728715)) (node (lf 9445872513900345000124) (lf 1130538758212337712) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 56628540203047) (lf 900819985864613942) (lf 56628540203047) (lf 56628540203047)) (node (lf 16980091061) (lf 6715398556030482104350) (lf 16980091061) (lf 16980091061)) (node (lf 1925349) (lf 9298122895628379537484) (lf 1925349) (lf 1925349)) (node (lf 3244303) (lf 1099008061853302892) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 1204357) (lf 3227941) (lf 747680004065902600) (lf 1204357)) (node (lf 15637815461) (lf 1008911880586788928) (lf 15637815461) (lf 15637815461)) (node (lf 12819292335) (lf 9371765731446508404766) (lf 12819292335) (lf 12819292335)) (node (lf 15638241445) (lf 9372081019704308629600) (lf 15638241445) (lf 15638241445))) (node (node (lf 11610988683) (lf 3408215) (lf 7305658333195195957270) (lf 11610988683)) (node (lf 91276186993368266130636814) (lf 864778000074801182) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 127557309112518) (lf 9298059827641410191404) (lf 127557309112518) (lf 127557309112518)) (node (lf 7449927727) (lf 936833944174329870) (lf 7449927727) (lf 7449927727))) (node (node (lf 117110136316053) (lf 98966986489908) (lf 1153018270220746800) (lf 117110136316053)) (node (lf 134702322573477) (lf 13691453516) (lf 134702322573477) (lf 134702322573477)) (node (lf 103366625961301253300994070) (lf 9372080992216517935150) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 17114783975) (lf 1130538757407031332) (lf 17114783975) (lf 17114783975))) (node (node (lf 990895282651873428) (lf 810742501865848876) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1581241) (lf 9371765730346996776988) (lf 1581241) (lf 1581241)) (node (lf 15101304989) (lf 7896125303430559924288) (lf 15101304989) (lf 15101304989)) (node (lf 8658083965) (lf 1130531063107223622) (lf 8658083965) (lf 8658083965)))) (node (node (node (lf 9592469058911473827845) (lf 3359023) (lf 108857557303304) (lf 9592469058911473827845)) (node (lf 11611234443) (lf 1008918473160097859) (lf 11611234443) (lf 11611234443)) (node (lf 141300197728441) (lf 138549069316126) (lf 141300197728441) (lf 141300197728441)) (node (lf 7986798631) (lf 108862053597192) (lf 7986798631) (lf 7986798631))) (node (node (lf 25840603750411) (lf 3490145) (lf 8707655926492527198244) (lf 25840603750411)) (node (lf 8781505959783715651750) (lf 954857689203769388) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 12249124504285802504204) (lf 9371909854331165917228) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 8657952817) (lf 1130512368053829652) (lf 8657952817) (lf 8657952817))) (node (node (lf 10256777031044682629126) (lf 138549405089916) (lf 9445804923614265196600) (lf 10256777031044682629126)) (node (lf 31339772796951) (lf 1144037460855996512) (lf 31339772796951) (lf 31339772796951)) (node (lf 53332287348821) (lf 112162266251316) (lf 53332287348821) (lf 53332287348821)) (node (lf 16577798329) (lf 1130533259983028262) (lf 16577798329) (lf 16577798329))) (node (node (lf 158333969612828) (lf 1144008871808360492) (lf 158333969612828) (lf 158333969612828)) (node (lf 1564851) (lf 7822338307344378200092) (lf 1564851) (lf 1564851)) (node (lf 17114603743) (lf 9371954901322555981888) (lf 17114603743) (lf 17114603743)) (node (lf 17249050849) (lf 1130537660848177232) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 4764917767) (lf 3277113) (lf 1153052355081388040) (lf 4764917767)) (node (lf 90673421184014633310388236) (lf 963886874261880899) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 125358554317000) (lf 7822203208151649861676) (lf 125358554317000) (lf 125358554317000)) (node (lf 15638241481) (lf 140746078511112) (lf 15638241481) (lf 15638241481))) (node (node (lf 14027202701) (lf 3277173) (lf 1153011673150980132) (lf 14027202701)) (node (lf 12953460911) (lf 864790094702706740) (lf 12953460911) (lf 12953460911)) (node (lf 6510223437) (lf 9371765740242601426990) (lf 6510223437) (lf 6510223437)) (node (lf 7986896947) (lf 1130504671606538262) (lf 7986896947) (lf 7986896947))) (node (node (lf 118208171532423) (lf 1008895937198424092) (lf 1153035862406791248) (lf 118208171532423)) (node (lf 100617327796375) (lf 94568469331996) (lf 100617327796375) (lf 100617327796375)) (node (lf 680011) (lf 105565330604086) (lf 680011) (lf 680011)) (node (lf 2056435) (lf 96767425839152) (lf 2056435) (lf 2056435))) (node (node (lf 10773348927598900822020) (lf 12080930868) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 4094074925) (lf 9298167905236374257692) (lf 4094074925) (lf 4094074925)) (node (lf 1153045214564942032) (lf 9298167929425630068808) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3514795) (lf 1130533264412213352) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1006739467) (lf 3260743) (lf 9076861011850404134926) (lf 1006739467)) (node (lf 6936768500368374268044) (lf 783712107270357020) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 126458200121478) (lf 7896026213243641315372) (lf 126458200121478) (lf 126458200121478)) (node (lf 68726792233005) (lf 85221547114508) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 46731190509587) (lf 3539325) (lf 828759094365454384) (lf 46731190509587)) (node (lf 1482805) (lf 1135007171857055798) (lf 1482805) (lf 1482805)) (node (lf 64327403610133) (lf 8265060175009817395246) (lf 64327403610133) (lf 64327403610133)) (node (lf 16980549861) (lf 792723704772952100) (lf 16980549861) (lf 16980549861))) (node (node (lf 237595) (lf 918823944785068062) (lf 8781713156148537688168) (lf 237595)) (node (lf 12416639157) (lf 9371729701549977747484) (lf 12416639157) (lf 12416639157)) (node (lf 1663131) (lf 123157516910646) (lf 1663131) (lf 1663131)) (node (lf 70927023792239) (lf 138001058037816) (lf 70927023792239) (lf 70927023792239))) (node (node (lf 10847144912192639614982) (lf 12214362166) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 9298023808193998979228) (lf 7822203200455068467230) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 1990887) (lf 9372081008709192351820) (lf 1990887) (lf 1990887)) (node (lf 3277079) (lf 1108015258960576620) (lf 3277079) (lf 3277079))))) (node (node (node (node (lf 1335431) (lf 3162407) (lf 936838887815544840) (lf 1335431)) (node (lf 1044936280432230564) (lf 1144019869408149568) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 17114325167) (lf 9298023791147809767454) (lf 17114325167) (lf 17114325167)) (node (lf 2007269) (lf 85222083428360) (lf 2007269) (lf 2007269))) (node (node (lf 10537246853) (lf 3277145) (lf 9445669796933746163734) (lf 10537246853)) (node (lf 91277957943850287122137102) (lf 954849992622374942) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 15772246155) (lf 8265060173910305767468) (lf 15772246155) (lf 15772246155)) (node (lf 139654017663206) (lf 1062934733740933134) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 6641530511650192507012) (lf 105564056256576) (lf 9003074054247129382960) (lf 6641530511650192507012)) (node (lf 134702591025301) (lf 1144026465739718732) (lf 134702591025301) (lf 134702591025301)) (node (lf 135804116164807) (lf 7527136372163099492404) (lf 135804116164807) (lf 135804116164807)) (node (lf 16577781943) (lf 792724804284579878) (lf 16577781943) (lf 16577781943))) (node (node (lf 2080563215) (lf 864785697394393132) (lf 2080563215) (lf 2080563215)) (node (lf 499739) (lf 7822284264148849655836) (lf 499739) (lf 499739)) (node (lf 16980353229) (lf 116561118134336) (lf 16980353229) (lf 16980353229)) (node (lf 8658083905) (lf 1130534361642156102) (lf 8658083905) (lf 8658083905)))) (node (node (node (lf 11074183301) (lf 3244337) (lf 114355115524104) (lf 11074183301)) (node (lf 15771984011) (lf 1144026463994478659) (lf 15771984011) (lf 15771984011)) (node (lf 1153027620231151792) (lf 9298113863140357341214) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 15638257863) (lf 10402594824) (lf 15638257863) (lf 15638257863))) (node (node (lf 1215997189164187654) (lf 3178857) (lf 9445525689442251440164) (lf 1215997189164187654)) (node (lf 8781505959233624260750) (lf 1144008873553674284) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 130305886871693) (lf 7379508373079091216430) (lf 130305886871693) (lf 130305886871693)) (node (lf 8657936433) (lf 1130531059751780372) (lf 8657936433) (lf 8657936433))) (node (node (lf 87421443301523) (lf 734173611149213724) (lf 9445669823322025230406) (lf 87421443301523)) (node (lf 65424767508503) (lf 7526983236581629083676) (lf 65424767508503) (lf 65424767508503)) (node (lf 12691792317210438565960) (lf 116560312827956) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 17248886969) (lf 1130537658029604902) (lf 17248886969) (lf 17248886969))) (node (node (lf 319523) (lf 900815593925050414) (lf 319523) (lf 319523)) (node (lf 1466539) (lf 9371864809538799108124) (lf 1466539) (lf 1466539)) (node (lf 17114587295) (lf 9298077857433082495048) (lf 17114587295) (lf 17114587295)) (node (lf 1157564759124213952) (lf 138004279394392) (lf 1157564759124213952) (lf 1157564759124213952)))) (node (node (node (lf 13355835527) (lf 3473723) (lf 7674584201973245181964) (lf 13355835527)) (node (lf 97318390292621) (lf 1144030864524427348) (lf 97318390292621) (lf 97318390292621)) (node (lf 125358554316932) (lf 9371729710346070769708) (lf 125358554316932) (lf 125358554316932)) (node (lf 16040960235) (lf 698139315498287116) (lf 16040960235) (lf 16040960235))) (node (node (lf 114361021612172) (lf 3277175) (lf 9076861023945032040484) (lf 114361021612172)) (node (lf 1581233) (lf 954862087250280500) (lf 1581233) (lf 1581233)) (node (lf 14027432137) (lf 8265006131814288850990) (lf 14027432137) (lf 14027432137)) (node (lf 16577880275) (lf 1044920335768289302) (lf 16577880275) (lf 16577880275))) (node (node (lf 7896026205551489900690) (lf 1144000075715338268) (lf 8781713142954398154832) (lf 7896026205551489900690)) (node (lf 7010591510958326464662) (lf 9297933718055750565916) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1810643) (lf 9298023804341949300790) (lf 1810643) (lf 1810643)) (node (lf 114852675792889672658419804) (lf 1062946276330831899) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 12148056197) (lf 963869282075697204) (lf 12148056197) (lf 12148056197)) (node (lf 8389107757) (lf 6715389548831227346974) (lf 8389107757) (lf 8389107757)) (node (lf 942181) (lf 117661435084876) (lf 942181) (lf 942181)) (node (lf 3227913) (lf 1130537662458789992) (lf 3227913) (lf 3227913)))) (node (node (node (lf 11476787339) (lf 3440973) (lf 9002758786880050085908) (lf 11476787339)) (node (lf 8707709974640019669132) (lf 900805697582202908) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 44535120453641) (lf 7379562415175108132908) (lf 44535120453641) (lf 44535120453641)) (node (lf 139104127590605) (lf 1130533258238197772) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 10182981059645083369476) (lf 3441023) (lf 9076626843361478115376) (lf 10182981059645083369476)) (node (lf 29140480991253) (lf 12886147136) (lf 29140480991253) (lf 29140480991253)) (node (lf 12544308438262509879316) (lf 123156980039726) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 16443547829) (lf 1130512369127571492) (lf 16443547829) (lf 16443547829))) (node (node (lf 1286299) (lf 954852741804097566) (lf 9445804950002544263272) (lf 1286299)) (node (lf 106115288719513) (lf 98966515908636) (lf 106115288719513) (lf 106115288719513)) (node (lf 6510321741) (lf 9298113876334496874550) (lf 6510321741) (lf 6510321741)) (node (lf 115457138711704186097745982) (lf 1062950675384467512) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 12282290311) (lf 1008906378532118582) (lf 12282290311) (lf 12282290311)) (node (lf 4362592287) (lf 9371729702649489375262) (lf 4362592287) (lf 4362592287)) (node (lf 1990819) (lf 123159664394326) (lf 1990819) (lf 1990819)) (node (lf 3440925) (lf 1153059509154873452) (lf 3440925) (lf 3440925)))))) (node (node (node (node (node (lf 155653) (lf 3473695) (lf 1130538762775740532) (lf 155653)) (node (lf 11879637157) (lf 900825483422752832) (lf 11879637157) (lf 11879637157)) (node (lf 4228243487) (lf 8264952079822667284510) (lf 4228243487) (lf 4228243487)) (node (lf 7047258149) (lf 139654889193596) (lf 7047258149) (lf 7047258149))) (node (node (lf 42334217674763) (lf 3375445) (lf 9445669795834234535956) (lf 42334217674763)) (node (lf 61026184060971) (lf 1008892088639291420) (lf 61026184060971) (lf 61026184060971)) (node (lf 48933703852041) (lf 8265006130714777223212) (lf 48933703852041) (lf 48933703852041)) (node (lf 1135037413930598572) (lf 1153006726154289164) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 99516339626131) (lf 89620667891740) (lf 9445624775231123537968) (lf 99516339626131)) (node (lf 64324987297813) (lf 1144019868669952064) (lf 64324987297813) (lf 64324987297813)) (node (lf 1098999269653364884) (lf 9298113871936450363438) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 69826975031351) (lf 1044925283906158628) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1946329101) (lf 1008893184392585246) (lf 9445831973799331790956) (lf 1946329101)) (node (lf 12953526453) (lf 7084369465202851627036) (lf 12953526453) (lf 12953526453)) (node (lf 6241820701) (lf 9372080996614564446262) (lf 6241820701) (lf 6241820701)) (node (lf 140204310388959) (lf 1153022670079524920) (lf 140204310388959) (lf 140204310388959)))) (node (node (node (lf 1089541) (lf 3326247) (lf 891809487940616200) (lf 1089541)) (node (lf 1400875) (lf 1144024264971190339) (lf 1400875) (lf 1400875)) (node (lf 35738222010417) (lf 7896125284738862252062) (lf 35738222010417) (lf 35738222010417)) (node (lf 7986815079) (lf 137999715434504) (lf 7986815079) (lf 7986815079))) (node (node (lf 13758734477) (lf 3440987) (lf 7674593222366639472676) (lf 13758734477)) (node (lf 96218744414351) (lf 783720903363379244) (lf 96218744414351) (lf 96218744414351)) (node (lf 51132727140365) (lf 123156845821996) (lf 51132727140365) (lf 51132727140365)) (node (lf 1144045712696983726) (lf 738675560972320788) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 7822230220957885309060) (lf 1335448) (lf 9445624779629170049080) (lf 7822230220957885309060)) (node (lf 9002857885867424759972) (lf 17046896766) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 135804116066455) (lf 9371810779537410097204) (lf 135804116066455) (lf 135804116066455)) (node (lf 140204310192311) (lf 936839992360697894) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 999903581552459926) (lf 11543273516) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 417835) (lf 7527172387765978988572) (lf 417835) (lf 417835)) (node (lf 6510338135) (lf 7896161332227578953792) (lf 6510338135) (lf 6510338135)) (node (lf 8657838145) (lf 1153059506604736582) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 1543577607) (lf 3522869) (lf 140746079010824) (lf 1543577607)) (node (lf 26941055082509) (lf 15033720928) (lf 26941055082509) (lf 26941055082509)) (node (lf 680003) (lf 9298167906335885885470) (lf 680003) (lf 680003)) (node (lf 16577781959) (lf 138004547862536) (lf 16577781959) (lf 16577781959))) (node (node (lf 11745353871) (lf 3359083) (lf 936838888352776228) (lf 11745353871)) (node (lf 4362477613) (lf 11678187566) (lf 4362477613) (lf 4362477613)) (node (lf 15906611405) (lf 7379517380278345973806) (lf 15906611405) (lf 15906611405)) (node (lf 13577380159482921549904) (lf 1153006726691160084) (lf 13577380159482921549904) (lf 13577380159482921549904))) (node (node (lf 118208171548823) (lf 819744752848519196) (lf 8781695123058330501190) (lf 118208171548823)) (node (lf 93696104730989123407855638) (lf 9297870667660967264284) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 778333) (lf 8265096207105371308084) (lf 778333) (lf 778333)) (node (lf 140753999036600) (lf 828759092217905179) (lf 140753999036600) (lf 140753999036600))) (node (node (lf 1400995) (lf 1135002774548742190) (lf 1400995) (lf 1400995)) (node (lf 2056347) (lf 139648446742556) (lf 2056347) (lf 2056347)) (node (lf 6510288977) (lf 138551887888456) (lf 6510288977) (lf 6510288977)) (node (lf 3285391) (lf 138004682096728) (lf 3285391) (lf 3285391)))) (node (node (node (lf 145136138895364) (lf 3408193) (lf 9445624755439914237964) (lf 145136138895364)) (node (lf 130304007577765) (lf 1135030259721961539) (lf 130304007577765) (lf 130304007577765)) (node (lf 98531217821732469624815622) (lf 7822230229749414133804) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 9224444023324234301610) (lf 747682759690207244) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 10134659219) (lf 3219847) (lf 9445624769733565399078) (lf 10134659219)) (node (lf 12282405043) (lf 864791194214334518) (lf 12282405043) (lf 12282405043)) (node (lf 14430150867) (lf 7822320302841473335342) (lf 14430150867) (lf 14430150867)) (node (lf 68727329300533) (lf 1130537656955863062) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 101165338640532) (lf 810737553727979550) (lf 1062977062656868440) (lf 101165338640532)) (node (lf 9076653868811560468630) (lf 7379481341585722294300) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1827019) (lf 112162400469046) (lf 1827019) (lf 1827019)) (node (lf 141304224719085) (lf 1098975076504469552) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 8412526040113556504708) (lf 1144013272338382900) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 16980123837) (lf 8264916051025648255006) (lf 16980123837) (lf 16980123837)) (node (lf 942187) (lf 8265096220299510841420) (lf 942187) (lf 942187)) (node (lf 3244301) (lf 1071986461069115419) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3277089) (lf 1152998479010824200) (lf 77978150488493595035746308)) (node (lf 15637815463) (lf 12885450816) (lf 15637815463) (lf 15637815463)) (node (lf 12953575599) (lf 100066161770526) (lf 12953575599) (lf 12953575599)) (node (lf 15906709733) (lf 9372081013107238862932) (lf 15906709733) (lf 15906709733))) (node (node (lf 9887797112474035109892) (lf 3490133) (lf 9445831925420820168724) (lf 9887797112474035109892)) (node (lf 25841409253391) (lf 783713206781984798) (lf 25841409253391) (lf 25841409253391)) (node (lf 15638012103) (lf 109962706092076) (lf 15638012103) (lf 15638012103)) (node (lf 1135037413527748780) (lf 747682759824424974) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 117108525703317) (lf 94568939978796) (lf 1044931877553242160) (lf 117108525703317)) (node (lf 93091568025196665124454420) (lf 1008916277895102536) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 65426915254295) (lf 9371909855430677545006) (lf 65426915254295) (lf 65426915254295)) (node (lf 17114783987) (lf 1130534359360454692) (lf 17114783987) (lf 17114783987))) (node (node (lf 121508719730829) (lf 1144001175226966046) (lf 121508719730829) (lf 121508719730829)) (node (lf 1515701) (lf 7896026204447548293148) (lf 1515701) (lf 1515701)) (node (lf 15101305045) (lf 8265042170506912530496) (lf 15101305045) (lf 15101305045)) (node (lf 9445881521099197104318) (lf 108862053744710) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 1409392645) (lf 3440941) (lf 1153018270220419080) (lf 1409392645)) (node (lf 7181033515) (lf 963882481382768716) (lf 7181033515) (lf 7181033515)) (node (lf 8657575993) (lf 116558836432926) (lf 8657575993) (lf 8657575993)) (node (lf 7449927751) (lf 138000520839176) (lf 7449927751) (lf 7449927751))) (node (node (lf 112711552966797) (lf 3318163) (lf 7674638258362913259556) (lf 112711552966797)) (node (lf 131404458746023) (lf 900814493675225132) (lf 131404458746023) (lf 131404458746023)) (node (lf 12249124497688531386380) (lf 8265096202707324796972) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 8657952873) (lf 1130500273425743892) (lf 8657952873) (lf 8657952873))) (node (node (lf 47832447049751) (lf 117658684162134) (lf 9076861034940148318264) (lf 47832447049751)) (node (lf 9002857885867424645268) (lf 1135024764043100246) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1108003719927611542) (lf 8265042163909842763828) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 16577896633) (lf 1044926383417786406) (lf 16577896633) (lf 16577896633))) (node (node (lf 6509813789) (lf 1008900880973979692) (lf 6509813789) (lf 6509813789)) (node (lf 1548459) (lf 9298059818845317169180) (lf 1548459) (lf 1548459)) (node (lf 6376054815) (lf 8265105220901695832128) (lf 6376054815) (lf 6376054815)) (node (lf 17249067233) (lf 1130533262801600592) (lf 17249067233) (lf 17249067233)))) (node (node (node (lf 2617368583) (lf 3178809) (lf 1099008059235991560) (lf 2617368583)) (node (lf 59926403915789) (lf 16912449603) (lf 59926403915789) (lf 59926403915789)) (node (lf 14295834757) (lf 7084333445201925619756) (lf 14295834757) (lf 14295834757)) (node (lf 1908841) (lf 138005084798984) (lf 1908841) (lf 1908841))) (node (node (lf 11879440525) (lf 3457393) (lf 9002947946860493013028) (lf 11879440525)) (node (lf 11879702701) (lf 1135002773810544686) (lf 11879702701) (lf 11879702701)) (node (lf 1712209) (lf 7896026214343152943150) (lf 1712209) (lf 1712209)) (node (lf 13577380158383141290032) (lf 747682760361295894) (lf 13577380158383141290032) (lf 13577380158383141290032))) (node (node (lf 100615985488019) (lf 918820090991370268) (lf 9445804931310846591046) (lf 100615985488019)) (node (lf 101717107859607) (lf 7084324429206577840156) (lf 101717107859607) (lf 101717107859607)) (node (lf 778323) (lf 9371954894725486215220) (lf 778323) (lf 778323)) (node (lf 1007723) (lf 1130512369932877872) (lf 1007723) (lf 1007723))) (node (node (lf 10773132750418740527108) (lf 864790088998453300) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 4362575917) (lf 8265105201110486532124) (lf 4362575917) (lf 4362575917)) (node (lf 1153045214564942032) (lf 9371900862525073948744) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3449251) (lf 140746079297624) (lf 3449251) (lf 3449251)))) (node (node (node (lf 145140366778374) (lf 3547567) (lf 7674584203072756809742) (lf 145140366778374)) (node (lf 130304812884133) (lf 1144052852273938499) (lf 130304812884133) (lf 130304812884133)) (node (lf 117661167575174) (lf 7084369473998944649260) (lf 117661167575174) (lf 117661167575174)) (node (lf 8389501005) (lf 1130504670935449612) (lf 8389501005) (lf 8389501005))) (node (node (lf 14161207443) (lf 3441021) (lf 9445795906519405789222) (lf 14161207443)) (node (lf 16308953267) (lf 954863186761908278) (lf 16308953267) (lf 16308953267)) (node (lf 14430134419) (lf 112161863598126) (lf 14430134419) (lf 14430134419)) (node (lf 16980549875) (lf 747687708499165220) (lf 16980549875) (lf 16980549875))) (node (node (lf 12349284502) (lf 864777994370547742) (lf 1153051255569743960) (lf 12349284502)) (node (lf 171528109367350) (lf 7895990175650529263644) (lf 171528109367350) (lf 171528109367350)) (node (lf 2056403) (lf 9371864823832450269238) (lf 2056403) (lf 2056403)) (node (lf 9445872513899808129212) (lf 1153018272033013808) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 10846928735012479320070) (lf 918834390481076278) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 12684992669) (lf 7084333437505344225310) (lf 12684992669) (lf 12684992669)) (node (lf 1990885) (lf 9371909871923351961676) (lf 1990885) (lf 1990885)) (node (lf 3195157) (lf 1130537662727225452) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 1335429) (lf 3260709) (lf 891795194289242120) (lf 1335429)) (node (lf 15637880997) (lf 1008911876090257472) (lf 15637880997) (lf 15637880997)) (node (lf 12819292319) (lf 7527136360068471586846) (lf 12819292319) (lf 12819292319)) (node (lf 16443613413) (lf 129752774959212) (lf 16443613413) (lf 16443613413))) (node (node (lf 13758472331) (lf 3424599) (lf 9445525681745670045718) (lf 13758472331)) (node (lf 91277957943850287122169894) (lf 900806797093830686) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 7181279307) (lf 9371846803936382615596) (lf 7181279307) (lf 7181279307)) (node (lf 8523735087) (lf 137998239465486) (lf 8523735087) (lf 8523735087))) (node (node (lf 99516339626117) (lf 98966247596084) (lf 8707908134668730171440) (lf 99516339626117)) (node (lf 134702322573461) (lf 954875281389813836) (lf 134702322573461) (lf 134702322573461)) (node (lf 103367511432038939215151126) (lf 7379517383576880857140) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 17114783959) (lf 1153011674963247140) (lf 17114783959) (lf 17114783959))) (node (node (lf 990895282651873420) (lf 810742495423397932) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 12953526425) (lf 7379562406379015110684) (lf 12953526425) (lf 12953526425)) (node (lf 14832804045) (lf 8265060184905422045248) (lf 14832804045) (lf 14832804045)) (node (lf 70927023841377) (lf 1062958374113345606) (lf 70927023841377) (lf 70927023841377)))) (node (node (node (lf 10000375941) (lf 3408175) (lf 1044943972181000200) (lf 10000375941)) (node (lf 15772000427) (lf 1135019267223158860) (lf 15772000427) (lf 15772000427)) (node (lf 141300197695665) (lf 139648580960286) (lf 141300197695665) (lf 141300197695665)) (node (lf 6912794663) (lf 138001997414408) (lf 6912794663) (lf 6912794663))) (node (node (lf 25840603750407) (lf 3514795) (lf 8781442902787499622436) (lf 25840603750407)) (node (lf 8781442908838841073806) (lf 963864888458526764) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14027432139) (lf 9298167914032467279916) (lf 14027432139) (lf 14027432139)) (node (lf 7449747505) (lf 1130517865612050452) (lf 7449747505) (lf 7449747505))) (node (node (lf 10256777044239291965458) (lf 138548666662979) (lf 9445831945212029468728) (lf 10256777044239291965458)) (node (lf 65424767508531) (lf 1144052854018785404) (lf 65424767508531) (lf 65424767508531)) (node (lf 48934106603593) (lf 7822338320538517733428) (lf 48934106603593) (lf 48934106603593)) (node (lf 17248985321) (lf 1071947981182058534) (lf 17248985321) (lf 17248985321))) (node (node (lf 158336117096476) (lf 810743601377476654) (lf 158336117096476) (lf 158336117096476)) (node (lf 1564843) (lf 7896125283639350624284) (lf 1564843) (lf 1564843)) (node (lf 15101321375) (lf 9372081002112122585152) (lf 15101321375) (lf 15101321375)) (node (lf 17249050817) (lf 1153035864219058256) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 4765048839) (lf 3309881) (lf 1153055653616320520) (lf 4765048839)) (node (lf 90673421238059478307651596) (lf 1008922875703066708) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 116561924391044) (lf 7895990184446622285868) (lf 116561924391044) (lf 116561924391044)) (node (lf 1908965) (lf 140747891277832) (lf 1908965) (lf 1908965))) (node (node (lf 11812323468) (lf 3342709) (lf 8707908128071660404772) (lf 11812323468)) (node (lf 12953460909) (lf 900818891721736244) (lf 12953460909) (lf 12953460909)) (node (lf 6510223433) (lf 7527136368864564609070) (lf 6510223433) (lf 6510223433)) (node (lf 16577896691) (lf 891797948437413910) (lf 16577896691) (lf 16577896691))) (node (node (lf 118209782210711) (lf 1134996726765027356) (lf 8707908152260916215888) (lf 118209782210711)) (node (lf 135801968418967) (lf 7822194192156302082076) (lf 135801968418967) (lf 135801968418967)) (node (lf 1007691) (lf 7822284278442500816950) (lf 1007691) (lf 1007691)) (node (lf 2056427) (lf 138000521166896) (lf 2056427) (lf 2056427))) (node (node (lf 12148121765) (lf 12080144436) (lf 12148121765) (lf 12148121765)) (node (lf 4094074909) (lf 9371954881531346681884) (lf 4094074909) (lf 4094074909)) (node (lf 140752589668560) (lf 9371954905720602493000) (lf 140752589668560) (lf 140752589668560)) (node (lf 3547567) (lf 1071984265065775208) (lf 3547567) (lf 3547567)))) (node (node (node (lf 9597722763) (lf 3293511) (lf 9445804900524521013262) (lf 9597722763)) (node (lf 8707709976289488486564) (lf 810733705034629148) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1646665) (lf 8264961094718503436332) (lf 1646665) (lf 1646665)) (node (lf 139104127639757) (lf 1044920335097200652) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 46732801187861) (lf 3359103) (lf 8707691961886615994416) (lf 46732801187861)) (node (lf 31339638579237) (lf 1144014371111813174) (lf 31339638579237) (lf 31339638579237)) (node (lf 12544308438262711230546) (lf 9298077843139431333934) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 16980549845) (lf 1130500274499485732) (lf 16980549845) (lf 16980549845))) (node (node (lf 253979) (lf 918821190502998046) (lf 9003074085033454960744) (lf 253979)) (node (lf 101717107974297) (lf 7084360458003596869660) (lf 101717107974297) (lf 101717107974297)) (node (lf 9224371956932425629850) (lf 138550679928886) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 115457138711704186634747998) (lf 1130531062167699512) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 12282355879) (lf 954863187500105782) (lf 12282355879) (lf 12282355879)) (node (lf 1564735) (lf 7895990176750040891422) (lf 1564735) (lf 1564735)) (node (lf 1892515) (lf 117661971955796) (lf 1892515) (lf 1892515)) (node (lf 3326231) (lf 1130538762238869612) (lf 3326231) (lf 3326231))))) (node (node (node (node (lf 1204363) (lf 3211559) (lf 1153011673150554120) (lf 1204363)) (node (lf 127555161342116) (lf 1144019866924638272) (lf 127555161342116) (lf 127555161342116)) (node (lf 17114325151) (lf 9371810767442782191646) (lf 17114325151) (lf 17114325151)) (node (lf 16443547813) (lf 137998641561608) (lf 16443547813) (lf 16443547813))) (node (node (lf 11610988677) (lf 3293529) (lf 1153003976569585686) (lf 11610988677)) (node (lf 97318524510375) (lf 963857191877132318) (lf 97318524510375) (lf 97318524510375)) (node (lf 128656552321162) (lf 9298077842039919706156) (lf 128656552321162) (lf 128656552321162)) (node (lf 1144045712696983726) (lf 1071941932995690510) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 7822122132367603810436) (lf 105563317362752) (lf 9076861030542101807152) (lf 7822122132367603810436)) (node (lf 103915996881045) (lf 14228324436) (lf 103915996881045) (lf 103915996881045)) (node (lf 118211661586583) (lf 105565196386356) (lf 118211661586583) (lf 118211661586583)) (node (lf 16577650871) (lf 1130500274633703462) (lf 16577650871) (lf 16577650871))) (node (node (lf 86441664369572064459407374) (lf 864785690951942188) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1007677) (lf 7896071240443822080028) (lf 1007677) (lf 1007677)) (node (lf 14832738461) (lf 117660629778496) (lf 14832738461) (lf 14832738461)) (node (lf 70927023611969) (lf 1098987171132375110) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 1220741) (lf 3309873) (lf 1044949469739221000) (lf 1220741)) (node (lf 8633859947400709554314) (lf 14228414548) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1153027620231119024) (lf 9371900839435329765406) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 15638257831) (lf 16845045768) (lf 15638257831) (lf 15638257831))) (node (node (lf 10671480971) (lf 3211625) (lf 7674674287159932289060) (lf 10671480971)) (node (lf 1450033) (lf 819750799894036526) (lf 1450033) (lf 1450033)) (node (lf 14832771277) (lf 98967723868206) (lf 14832771277) (lf 14832771277)) (node (lf 7315529777) (lf 1062934734143586324) (lf 7315529777) (lf 7315529777))) (node (node (lf 100615582834835) (lf 711654507528044572) (lf 1044943972181147718) (lf 100615582834835)) (node (lf 30239992635415) (lf 86871887822876) (lf 30239992635415) (lf 30239992635415)) (node (lf 1549291054346977364) (lf 117659824472116) (lf 1549291054346977364) (lf 1549291054346977364)) (node (lf 140753999134952) (lf 1107976778201088038) (lf 140753999134952) (lf 140753999134952))) (node (node (lf 352291) (lf 11678277678) (lf 352291) (lf 352291)) (node (lf 1466523) (lf 116558702215196) (lf 1466523) (lf 1466523)) (node (lf 1144037465621446814) (lf 9371864833728054919240) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 3162371) (lf 129752774836312) (lf 3162371) (lf 3162371)))) (node (node (node (lf 11208417415) (lf 3506491) (lf 9445471633052583362572) (lf 11208417415)) (node (lf 130303739125925) (lf 1144030862041055299) (lf 130303739125925) (lf 130303739125925)) (node (lf 1630279) (lf 7084360466799689891884) (lf 1630279) (lf 1630279)) (node (lf 15906726091) (lf 666609718919331852) (lf 15906726091) (lf 15906726091))) (node (node (lf 13960085646) (lf 3309943) (lf 6789194543922755797030) (lf 13960085646)) (node (lf 1466419) (lf 963869286505037876) (lf 1466419) (lf 1466419)) (node (lf 15101206733) (lf 9298023799943902789678) (lf 15101206733) (lf 15101206733)) (node (lf 16577880243) (lf 1130531059885998102) (lf 16577880243) (lf 16577880243))) (node (node (lf 7896026202252887867526) (lf 774708756708950046) (lf 9076861048134287851600) (lf 7896026202252887867526)) (node (lf 9076653869361651925158) (lf 9371720694350722990108) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1810635) (lf 9371810780636921724982) (lf 1810635) (lf 1810635)) (node (lf 114852675792889672658419772) (lf 1062946279485440048) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 15369412773) (lf 1008905283517022260) (lf 15369412773) (lf 15369412773)) (node (lf 8389107741) (lf 7084324430306089467934) (lf 8389107741) (lf 8389107741)) (node (lf 827459) (lf 123158993305676) (lf 827459) (lf 827459)) (node (lf 3260681) (lf 1108013062084804712) (lf 3260681) (lf 3260681)))) (node (node (node (lf 13624270987) (lf 3457357) (lf 6789194534027151147028) (lf 13624270987)) (node (lf 8707709976289488437388) (lf 918820096091717660) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 57730333745223) (lf 7527136367765052981292) (lf 57730333745223) (lf 57730333745223)) (node (lf 139104127590573) (lf 1071941932861472780) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 10182981059645553156100) (lf 3473791) (lf 9445561724836340236336) (lf 10182981059645553156100)) (node (lf 64324987412517) (lf 954868684320047168) (lf 64324987412517) (lf 64324987412517)) (node (lf 12544308438262711230484) (lf 138550143057966) (lf 12544308438262711230484) (lf 12544308438262711230484)) (node (lf 16443416757) (lf 936838892849070116) (lf 16443416757) (lf 16443416757))) (node (node (lf 1302683) (lf 954849988058832926) (lf 9003083094431732973676) (lf 1302683)) (node (lf 12953526455) (lf 7896017197248293535772) (lf 12953526455) (lf 12953526455)) (node (lf 8389402717) (lf 9298122883533751631926) (lf 8389402717) (lf 8389402717)) (node (lf 115457101795695841518534718) (lf 1130533261190987832) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 15503646887) (lf 1135007172595253302) (lf 15503646887) (lf 15503646887)) (node (lf 8523358271) (lf 7527082316872943042590) (lf 8523358271) (lf 8523358271)) (node (lf 1089999768121016482) (lf 138552827412566) (lf 1089999768121016482) (lf 1089999768121016482)) (node (lf 3473693) (lf 1130537662861443182) (lf 3473693) (lf 3473693)))))) (node (node (node (node (node (lf 90119) (lf 3490079) (lf 1153055655428358260) (lf 90119)) (node (lf 12416508069) (lf 918839888039215168) (lf 12416508069) (lf 12416508069)) (node (lf 8523341871) (lf 9297969747952281223198) (lf 8523341871) (lf 8523341871)) (node (lf 7852630117) (lf 9298122900026426048596) (lf 7852630117) (lf 7852630117))) (node (node (lf 42334217674757) (lf 3391829) (lf 1153002877057957908) (lf 42334217674757)) (node (lf 26941189316623) (lf 1134992878205894684) (lf 26941189316623) (lf 26941189316623)) (node (lf 57729796874249) (lf 9298023798844391161900) (lf 57729796874249) (lf 57729796874249)) (node (lf 1067481769849749676) (lf 1153059502712422412) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 117108525670547) (lf 85772108062748) (lf 8560226095687728234544) (lf 117108525670547)) (node (lf 93089501971846011145191444) (lf 13423018056) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1761367) (lf 9371900848231422787630) (lf 1761367) (lf 1761367)) (node (lf 13798732086116386390102) (lf 1130531060825522212) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 33537050976269) (lf 1134996726899245086) (lf 9445840980998586548332) (lf 33537050976269)) (node (lf 106115288703129) (lf 7527091322972686172188) (lf 106115288703129) (lf 106115288703129)) (node (lf 8389369933) (lf 109964048269376) (lf 8389369933) (lf 8389369933)) (node (lf 9445881521099734106334) (lf 1153059505665212472) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 872488965) (lf 3162411) (lf 96762929217544) (lf 872488965)) (node (lf 3154485291) (lf 13691543628) (lf 3154485291) (lf 3154485291)) (node (lf 4362575929) (lf 8265060166213724373022) (lf 4362575929) (lf 4362575929)) (node (lf 7047274567) (lf 91269867290632) (lf 7047274567) (lf 7047274567))) (node (node (lf 95118293049477) (lf 3473755) (lf 9445480653445977653284) (lf 95118293049477)) (node (lf 131403384971431) (lf 810742501127651372) (lf 131403384971431) (lf 131403384971431)) (node (lf 59928820162573) (lf 138550008840236) (lf 59928820162573) (lf 59928820162573)) (node (lf 7449976937) (lf 1130493676355878932) (lf 7449976937) (lf 7449976937))) (node (node (lf 1237015) (lf 1245251) (lf 9445669815625443835960) (lf 1237015)) (node (lf 9002857885867424759956) (lf 1008922874964869204) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1108007568553951430) (lf 7527172400960118521908) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 9372058511608756486326) (lf 1130517866820010022) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 999903581552459918) (lf 954857684640227372) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 94905178124558540946620442) (lf 109961632350236) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 8523620447) (lf 8265096213702441074752) (lf 8523620447) (lf 8523620447)) (node (lf 17249067261) (lf 114359611883600) (lf 17249067261) (lf 17249067261)))) (node (node (node (lf 2617319431) (lf 3359031) (lf 1062977062656868360) (lf 2617319431)) (node (lf 59926672416805) (lf 15033172035) (lf 59926672416805) (lf 59926672416805)) (node (lf 14295867593) (lf 9371954882630858309662) (lf 14295867593) (lf 14295867593)) (node (lf 16577781927) (lf 130852286480392) (lf 16577781927) (lf 16577781927))) (node (node (lf 96217938911371) (lf 3285391) (lf 8560226089090658467876) (lf 96217938911371)) (node (lf 1369129474381430828) (lf 954858788715397166) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 14832738445) (lf 7527091332868290822190) (lf 14832738445) (lf 14832738445)) (node (lf 13577380159482921549872) (lf 1153059503249293332) (lf 13577380159482921549872) (lf 13577380159482921549872))) (node (node (lf 100615582834823) (lf 864780749122306076) (lf 8781713137456840015942) (lf 100615582834823)) (node (lf 93696104730988573316399126) (lf 9371657643955939688476) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 761931) (lf 9371900851529957670964) (lf 761931) (lf 761931)) (node (lf 140753864818872) (lf 828759098861748272) (lf 140753864818872) (lf 140753864818872))) (node (node (lf 1466531) (lf 1144009973803499566) (lf 1466531) (lf 1466531)) (node (lf 9224227824150015983770) (lf 8265096193911231774748) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 8657838169) (lf 139651399532616) (lf 8657838169) (lf 8657838169)) (node (lf 3293443) (lf 138005084799064) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1188989884648439812) (lf 3473729) (lf 1152998479011446796) (lf 1188989884648439812)) (node (lf 103915728511117) (lf 1144037461594194016) (lf 103915728511117) (lf 103915728511117)) (node (lf 127008023060679) (lf 8264952087519248678956) (lf 127008023060679) (lf 127008023060679)) (node (lf 1941613) (lf 1130494775330652172) (lf 1941613) (lf 1941613))) (node (node (lf 12013707411) (lf 3375485) (lf 9445669805729839185958) (lf 12013707411)) (node (lf 12148170899) (lf 900819991233364022) (lf 12148170899) (lf 12148170899)) (node (lf 16309199059) (lf 7896107279136445759534) (lf 16309199059) (lf 16309199059)) (node (lf 68727329169461) (lf 1130538756467507222) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 10268885140) (lf 810734798842003486) (lf 1071984262045827160) (lf 10268885140)) (node (lf 1515577) (lf 7527055294175667142684) (lf 1515577) (lf 1515577)) (node (lf 2056415) (lf 7822338321638029361206) (lf 2056415) (lf 2056415)) (node (lf 9445872513900345131228) (lf 1130537658700693552) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1368103) (lf 1144013269854871604) (lf 1368103) (lf 1368103)) (node (lf 12685058221) (lf 9297933719155262193694) (lf 12685058221) (lf 12685058221)) (node (lf 106994141370981130044981282) (lf 9298113888429124780108) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3260685) (lf 1071986464089030764) (lf 3260685) (lf 3260685))))) (node (node (node (node (lf 1106053) (lf 3178789) (lf 1152999578522468360) (lf 1106053)) (node (lf 15637880999) (lf 954868679756505152) (lf 15637880999) (lf 15637880999)) (node (lf 12953575583) (lf 7822239229252087496734) (lf 12953575583) (lf 12953575583)) (node (lf 16443580645) (lf 9298167937122211463254) (lf 16443580645) (lf 16443580645))) (node (node (lf 9887797121270128132100) (lf 3539285) (lf 6493992586751244533782) (lf 9887797121270128132100)) (node (lf 34637770711055) (lf 810734804546256926) (lf 34637770711055) (lf 34637770711055)) (node (lf 128107132035271) (lf 7822320301741961707564) (lf 128107132035271) (lf 128107132035271)) (node (lf 1957999) (lf 792718756098211854) (lf 1957999) (lf 1957999))) (node (node (lf 99516071190661) (lf 94568201084972) (lf 1062946276331159600) (lf 99516071190661)) (node (lf 93091568025198314593222676) (lf 1135017067461705800) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 65426780905495) (lf 9298167915131978907694) (lf 65426780905495) (lf 65426780905495)) (node (lf 16577880279) (lf 1098968479434702884) (lf 16577880279) (lf 16577880279))) (node (node (lf 846763051944411276) (lf 783720904101576748) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 12416622745) (lf 8264961085922410414108) (lf 12416622745) (lf 12416622745)) (node (lf 15101305037) (lf 112163071557696) (lf 15101305037) (lf 15101305037)) (node (lf 9408965512754617893054) (lf 138001997561926) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 2483134469) (lf 3457325) (lf 1153022668266995720) (lf 2483134469)) (node (lf 90068884478223274941366282) (lf 963882476215304259) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8657575985) (lf 117658348077086) (lf 8657575985) (lf 8657575985)) (node (lf 7449927719) (lf 101165472088072) (lf 7449927719) (lf 7449927719))) (node (node (lf 7527046286980775231620) (lf 3375457) (lf 792723700276658212) (lf 7527046286980775231620)) (node (lf 131403384938639) (lf 918828892184739884) (lf 131403384938639) (lf 131403384938639)) (node (lf 100344827939109294114947084) (lf 8265105209906579554348) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7449944145) (lf 1130504671472320532) (lf 7449944145) (lf 7449944145))) (node (node (lf 47832446984199) (lf 117657945423939) (lf 9445795916415010439224) (lf 47832446984199)) (node (lf 1499191) (lf 1144031963297857622) (lf 1499191) (lf 1499191)) (node (lf 1108007568553853078) (lf 9298059832039456702516) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 17249001705) (lf 1130531060959739942) (lf 17249001705) (lf 17249001705))) (node (node (lf 6510092319) (lf 1135001675037114412) (lf 6510092319) (lf 6510092319)) (node (lf 1548443) (lf 9371846795140289593372) (lf 1548443) (lf 1548443)) (node (lf 8523603999) (lf 9371909865326282195008) (lf 8523603999) (lf 8523603999)) (node (lf 17249067201) (lf 1071971070926241872) (lf 17249067201) (lf 17249067201)))) (node (node (node (lf 4764852231) (lf 3211577) (lf 1108015258624950280) (lf 4764852231)) (node (lf 90671650296583557193433100) (lf 17046986878) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 15369576581) (lf 7527055302971760164908) (lf 15369576581) (lf 15369576581)) (node (lf 1621353597059760200) (lf 135250333057032) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 14026924173) (lf 3482023) (lf 9076734923155465437220) (lf 14026924173)) (node (lf 12953460911) (lf 1144009973065302062) (lf 12953460911) (lf 12953460911)) (node (lf 53331750395977) (lf 8264961095818015064110) (lf 53331750395977) (lf 53331750395977)) (node (lf 7986913395) (lf 1130494776001740822) (lf 7986913395) (lf 7986913395))) (node (node (lf 118208171532435) (lf 10940022812) (lf 9445831952908610863174) (lf 118208171532435)) (node (lf 135802102669479) (lf 7379472334386467536924) (lf 135802102669479) (lf 135802102669479)) (node (lf 778315) (lf 9372080995515052818484) (lf 778315) (lf 778315)) (node (lf 2072827) (lf 936845489918836784) (lf 2072827) (lf 2072827))) (node (node (lf 10773348927599370608674) (lf 900818892459933748) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 4362575901) (lf 9298122869240100470812) (lf 4362575901) (lf 4362575901)) (node (lf 123709958095056) (lf 8265105225299742343240) (lf 123709958095056) (lf 123709958095056)) (node (lf 3457285) (lf 140754333728856) (lf 3457285) (lf 3457285)))) (node (node (node (lf 145140366778372) (lf 3162439) (lf 9445561706144642564110) (lf 145140366778372)) (node (lf 130303739076749) (lf 711654513232298012) (lf 130303739076749) (lf 130303739076749)) (node (lf 126457260597382) (lf 7527091331768779194412) (lf 126457260597382) (lf 126457260597382)) (node (lf 8389500973) (lf 891797947766325260) (lf 8389500973) (lf 8389500973))) (node (node (lf 7748434236364146507923) (lf 3473789) (lf 9445804913718660546598) (lf 7748434236364146507923)) (node (lf 16308920467) (lf 963870386016665654) (lf 16308920467) (lf 16308920467)) (node (lf 1089988771796639890) (lf 7822338317239982850094) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 16443662549) (lf 1130494776941264932) (lf 16443662549) (lf 16443662549))) (node (node (lf 12349284500) (lf 900809546275553310) (lf 1153052355081388120) (lf 12349284500)) (node (lf 171528109367348) (lf 8264925057125391384604) (lf 171528109367348) (lf 171528109367348)) (node (lf 1728667) (lf 116560447045686) (lf 1728667) (lf 1728667)) (node (lf 9335178535360133824700) (lf 1153059505128341552) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 10847144912193109418018) (lf 918834384642531382) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 16980091053) (lf 7527055295275178770462) (lf 16980091053) (lf 16980091053)) (node (lf 1876131) (lf 9298167931624653324364) (lf 1876131) (lf 1876131)) (node (lf 3277077) (lf 1108015258624950299) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 1138823) (lf 3309861) (lf 1153003976569045000) (lf 1138823)) (node (lf 15637881009) (lf 1135012670153392192) (lf 15637881009) (lf 15637881009)) (node (lf 17114325175) (lf 105563719991326) (lf 17114325175) (lf 17114325175)) (node (lf 1941733) (lf 85221546491912) (lf 1941733) (lf 1941733))) (node (node (lf 95118293049483) (lf 3490135) (lf 9445561710542689075222) (lf 95118293049483)) (node (lf 91277957880799342247591950) (lf 918821195603345438) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 15772262603) (lf 112161729380396) (lf 15772262603) (lf 15772262603)) (node (lf 140203773485231) (lf 1044920335231418382) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 117108525670533) (lf 100066498117686) (lf 8781695110963702595632) (lf 117108525670533)) (node (lf 101716973625493) (lf 963882480644571212) (lf 101716973625493) (lf 101716973625493)) (node (lf 103367511405016791359471638) (lf 100067638165556) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 17114783927) (lf 1153059504323035172) (lf 17114783927) (lf 17114783927))) (node (node (lf 8117414155484147122316) (lf 819749701120606252) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1515673) (lf 7527136358968959959068) (lf 1515673) (lf 1515673)) (node (lf 16980353237) (lf 9298077853035035983936) (lf 16980353237) (lf 16980353237)) (node (lf 70927023841345) (lf 1130533262130511942) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 11074117765) (lf 3457327) (lf 1062958370958917640) (lf 11074117765)) (node (lf 11745452171) (lf 1135019264605519939) (lf 11745452171) (lf 11745452171)) (node (lf 869299194305118384) (lf 7896161313535881281566) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 16040927463) (lf 114359611817992) (lf 16040927463) (lf 16040927463))) (node (node (lf 9961448981879698046982) (lf 3539297) (lf 9002803831672416895012) (lf 9961448981879698046982)) (node (lf 8781505959783715651726) (lf 1008900884732313644) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 15906480331) (lf 9371954890327439704108) (lf 15906480331) (lf 15906480331)) (node (lf 7315726417) (lf 137998642118676) (lf 7315726417) (lf 7315726417))) (node (node (lf 10256777044238822162438) (lf 139648916717694) (lf 936857580050448454) (lf 10256777044238822162438)) (node (lf 31339772698647) (lf 6346391615862070296604) (lf 31339772698647) (lf 31339772698647)) (node (lf 53332287348809) (lf 9298077846437966217268) (lf 53332287348809) (lf 53332287348809)) (node (lf 17248985273) (lf 1130534359494672422) (lf 17248985273) (lf 17248985273))) (node (node (lf 1335331) (lf 819750800632234030) (lf 1335331) (lf 1335331)) (node (lf 1564827) (lf 8265060165114212745244) (lf 1564827) (lf 1564827)) (node (lf 17114587351) (lf 112163608428616) (lf 17114587351) (lf 17114587351)) (node (lf 141304224555201) (lf 1153059507275825232) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 10134610055) (lf 3359035) (lf 9445408582657800060940) (lf 10134610055)) (node (lf 90673421238057828838834188) (lf 1008922871206674499) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 125358017413252) (lf 8264925065921484406828) (lf 125358017413252) (lf 125358017413252)) (node (lf 1908937) (lf 140746079297544) (lf 1908937) (lf 1908937))) (node (node (lf 13959807116) (lf 3162487) (lf 8781695104366632828964) (lf 13959807116)) (node (lf 1450157) (lf 918833290231250996) (lf 1450157) (lf 1450157)) (node (lf 1513262256791060552) (lf 105564793733166) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 16443662547) (lf 1130512368188047382) (lf 16443662547) (lf 16443662547))) (node (node (lf 6715326495144419672198) (lf 1134992876326379548) (lf 8781695128555888640080) (lf 6715326495144419672198)) (node (lf 105015642742935) (lf 7895981168451274506268) (lf 105015642742935) (lf 105015642742935)) (node (lf 104576584825608356753915930) (lf 7896071254737473241142) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 2072701) (lf 1044931880975925296) (lf 2072701) (lf 2072701))) (node (node (lf 11611185285) (lf 954862082686738484) (lf 11611185285) (lf 11611185285)) (node (lf 8389107765) (lf 9372080982320913285148) (lf 8389107765) (lf 8389107765)) (node (lf 140752589652176) (lf 9372081006510169096264) (lf 140752589652176) (lf 140752589652176)) (node (lf 3178761) (lf 1130534363923857512) (lf 3178761) (lf 3178761)))) (node (node (node (lf 11476770955) (lf 3342663) (lf 6493992585651732906004) (lf 11476770955)) (node (lf 8707655931444491223180) (lf 819740904289386524) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 48933703852103) (lf 9297978762848117375020) (lf 48933703852103) (lf 48933703852103)) (node (lf 139104127639725) (lf 1130531059214909452) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 46732801122309) (lf 3383707) (lf 8781478938181588418608) (lf 46732801122309)) (node (lf 31339638579221) (lf 900825488791502912) (lf 31339638579221) (lf 31339638579221)) (node (lf 12544200349672429731860) (lf 116559910174766) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 16980549813) (lf 1130504672546062372) (lf 16980549813) (lf 16980549813))) (node (node (lf 221203) (lf 10940039198) (lf 9076861061328427384936) (lf 221203)) (node (lf 12416639157) (lf 7379508363183486566428) (lf 12416639157) (lf 12416639157)) (node (lf 1810525) (lf 139650191573046) (lf 1810525) (lf 1810525)) (node (lf 115457138711704186634747966) (lf 1062950674377408539) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 11745419399) (lf 954863182198366262) (lf 11745419399) (lf 11745419399)) (node (lf 4362592311) (lf 8264925058224903012382) (lf 4362592311) (lf 4362592311)) (node (lf 1990891) (lf 123159530176596) (lf 1990891) (lf 1990891)) (node (lf 3375389) (lf 1153051255569743899) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 1335435) (lf 3227943) (lf 891803990382395400) (lf 1335435)) (node (lf 127555698213028) (lf 918844280247222339) (lf 127555698213028) (lf 127555698213028)) (node (lf 9371810785588483047582) (lf 109961766567966) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 1876133) (lf 85222217662472) (lf 1876133) (lf 1876133))) (node (node (lf 13758472325) (lf 3342681) (lf 9076861016248450646038) (lf 13758472325)) (node (lf 97318524477583) (lf 1008893188150919198) (lf 97318524477583) (lf 97318524477583)) (node (lf 1679437) (lf 9371864818334892130348) (lf 1679437) (lf 1679437)) (node (lf 131407344877742) (lf 1130534357884059662) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 7822230220957885309074) (lf 109961363914819) (lf 9445795912016963928112) (lf 7822230220957885309074)) (node (lf 134702859460773) (lf 14362542166) (lf 134702859460773) (lf 134702859460773)) (node (lf 135804653068487) (lf 7822284277342989189172) (lf 135804653068487) (lf 135804653068487)) (node (lf 140204310421719) (lf 1130504672680280102) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 122606218043535) (lf 918828892922937388) (lf 122606218043535) (lf 122606218043535)) (node (lf 516147) (lf 8265006121918684200988) (lf 516147) (lf 516147)) (node (lf 16980353181) (lf 123158187999296) (lf 16980353181) (lf 16980353181)) (node (lf 8658067553) (lf 1130537660177088582) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 1351813) (lf 3391797) (lf 1153035862406725640) (lf 1351813)) (node (lf 1417261) (lf 14227767363) (lf 1417261) (lf 1417261)) (node (lf 1153027620096901296) (lf 8265105202209998159902) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 16577847527) (lf 127553751547912) (lf 16577847527) (lf 16577847527))) (node (node (lf 11745222795) (lf 3260777) (lf 9445561718239270469668) (lf 11745222795)) (node (lf 35737416622125) (lf 864786796167823406) (lf 35737416622125) (lf 35737416622125)) (node (lf 15906513101) (lf 8264952088618760306734) (lf 15906513101) (lf 15906513101)) (node (lf 8657903697) (lf 1130534358286712852) (lf 8657903697) (lf 8657903697))) (node (node (lf 118207768879251) (lf 774708756574732316) (lf 1062958370959065158) (lf 118207768879251)) (node (lf 65424633258023) (lf 7822131141761518780444) (lf 65424633258023) (lf 65424633258023)) (node (lf 1549287205854937160) (lf 123157382692916) (lf 1549287205854937160) (lf 1549287205854937160)) (node (lf 1153056760913526968) (lf 1130538757541249062) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 417827) (lf 11677491246) (lf 417827) (lf 417827)) (node (lf 2056371) (lf 117658213859356) (lf 2056371) (lf 2056371)) (node (lf 1843297) (lf 116561655005256) (lf 1843297) (lf 1843297)) (node (lf 3187075) (lf 138004547862616) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13355901063) (lf 3522875) (lf 9445480640251838119948) (lf 13355901063)) (node (lf 130303739125901) (lf 1135024764781297750) (lf 130303739125901) (lf 130303739125901)) (node (lf 12027736550504451858498) (lf 7379508371979579588652) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 15906726059) (lf 1130484879725854732) (lf 15906726059) (lf 15906726059))) (node (node (lf 13960085644) (lf 3342711) (lf 8707655927592038826022) (lf 13960085644)) (node (lf 3691421747) (lf 1008905282778824756) (lf 3691421747) (lf 3691421747)) (node (lf 15101206729) (lf 9371810776238875213870) (lf 15101206729) (lf 15101206729)) (node (lf 9224480056519836713138) (lf 1062934734277804054) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 7896026205551489900678) (lf 774706001822973982) (lf 9445795929609149972560) (lf 7896026205551489900678)) (node (lf 9076653869361651925142) (lf 6641611578635998052380) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 2056413) (lf 109963377180726) (lf 2056413) (lf 2056413)) (node (lf 114852675792889672658288700) (lf 1130533260654116912) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 15369281669) (lf 1008905279020490804) (lf 15369281669) (lf 15369281669)) (node (lf 12953559221) (lf 7527046288075924013086) (lf 12953559221) (lf 12953559221)) (node (lf 827427) (lf 138552156323916) (lf 827427) (lf 827427)) (node (lf 3293449) (lf 1130538761970434152) (lf 3293449) (lf 3293449)))) (node (node (node (lf 13624500363) (lf 3490125) (lf 8707655917696434176020) (lf 13624500363)) (node (lf 1433647) (lf 10470227996) (lf 1433647) (lf 1433647)) (node (lf 48933166964745) (lf 105564659515436) (lf 48933166964745) (lf 48933166964745)) (node (lf 130307497500845) (lf 1130534357749841932) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 86321931657363) (lf 3506559) (lf 891809489148756016) (lf 86321931657363)) (node (lf 31339638464533) (lf 963875883574804544) (lf 31339638464533) (lf 31339638464533)) (node (lf 14295916693) (lf 139649654702126) (lf 14295916693) (lf 14295916693)) (node (lf 139104664330421) (lf 1130517866685792292) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 1269907) (lf 963859941058854942) (lf 9076870070726705397868) (lf 1269907)) (node (lf 12416639129) (lf 8264952078723155656732) (lf 12416639129) (lf 12416639129)) (node (lf 6510321693) (lf 9371909859828724056118) (lf 6510321693) (lf 6510321693)) (node (lf 141304358953199) (lf 1130534360702631992) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 15503515783) (lf 1135007169977540662) (lf 15503515783) (lf 15503515783)) (node (lf 4228309039) (lf 98966650126366) (lf 4228309039) (lf 4228309039)) (node (lf 1876069) (lf 139652339056726) (lf 1876069) (lf 1876069)) (node (lf 3490077) (lf 1108016360619688046) (lf 3490077) (lf 3490077)))))) (node (node (node (node (node (lf 155655) (lf 3211553) (lf 1153059509691744372) (lf 155655)) (node (lf 15637733541) (lf 918839882200670272) (lf 15637733541) (lf 15637733541)) (node (lf 8523341855) (lf 9371756724247253647390) (lf 8523341855) (lf 8523341855)) (node (lf 7315693605) (lf 9298167936022699835476) (lf 7315693605) (lf 7315693605))) (node (node (lf 42334217805837) (lf 3424597) (lf 9076861015148939018260) (lf 42334217805837)) (node (lf 61026184060967) (lf 1144000077460652060) (lf 61026184060967) (lf 61026184060967)) (node (lf 57730333745161) (lf 9371810775139363586092) (lf 57730333745161) (lf 57730333745161)) (node (lf 1135037413930401964) (lf 738675560569667598) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 86321931657349) (lf 89620802109470) (lf 8707800048277673082928) (lf 86321931657349)) (node (lf 93091568025198314593337380) (lf 954873082366558280) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 65426915254343) (lf 8265105211006091182126) (lf 65426915254343) (lf 65426915254343)) (node (lf 13798732086116386390070) (lf 1062939682415673380) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 85837127663780156267462668) (lf 1134993975838007326) (lf 9445840982098098176110) (lf 85837127663780156267462668)) (node (lf 12953526453) (lf 100066027552796) (lf 12953526453) (lf 12953526453)) (node (lf 6241755165) (lf 7822320312737077985344) (lf 6241755165) (lf 6241755165)) (node (lf 9445881521099734106302) (lf 936857584546742342) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 1409359877) (lf 3375405) (lf 1044931877552914440) (lf 1409359877)) (node (lf 3020251147) (lf 13690830915) (lf 3020251147) (lf 3020251147)) (node (lf 4362543153) (lf 9298077834343338311710) (lf 4362543153) (lf 4362543153)) (node (lf 7047274535) (lf 137999849668616) (lf 7047274535) (lf 7047274535))) (node (node (lf 112710479093893) (lf 3490139) (lf 6789194542823244169252) (lf 112710479093893)) (node (lf 131403384971407) (lf 819749700382408748) (lf 131403384971407) (lf 131403384971407)) (node (lf 12249124504285802504266) (lf 139649520484396) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 7449976913) (lf 1130494775867523092) (lf 7449976913) (lf 7449976913))) (node (node (lf 30238650327059) (lf 116559172534356) (lf 1153022668267257912) (lf 30238650327059)) (node (lf 9002839869819446395028) (lf 1135023664531472468) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 999917328870719638) (lf 109963242962996) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 17249001717) (lf 91269867700262) (lf 17249001717) (lf 17249001717))) (node (node (lf 8191210140077751713934) (lf 963864889196724268) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1564861) (lf 7896107269240841109532) (lf 1564861) (lf 1564861)) (node (lf 6510338079) (lf 9298113881832055013440) (lf 6510338079) (lf 6510338079)) (node (lf 141304359002337) (lf 1130531063778312272) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 4764803079) (lf 3408183) (lf 1071984262045827080) (lf 4764803079)) (node (lf 59926672416781) (lf 16912449571) (lf 59926672416781) (lf 59926672416781)) (node (lf 15369609417) (lf 9372080983420424912926) (lf 15369609417) (lf 15369609417)) (node (lf 15503777959) (lf 138004682096648) (lf 15503777959) (lf 15503777959))) (node (node (lf 96217938911367) (lf 3375473) (lf 8707800041680603316260) (lf 96217938911367)) (node (lf 11879702701) (lf 963865987970154542) (lf 11879702701) (lf 11879702701)) (node (lf 15906480269) (lf 100067235512366) (lf 15906480269) (lf 15906480269)) (node (lf 13577380159482921353264) (lf 738675561106538518) (lf 13577380159482921353264) (lf 13577380159482921353264))) (node (node (lf 118207768879239) (lf 864776894858919964) (lf 9076861042636729712710) (lf 118207768879239)) (node (lf 101717107957911) (lf 6420241642551826022428) (lf 101717107957911) (lf 101717107957911)) (node (lf 1007709) (lf 9298122882434240004148) (lf 1007709) (lf 1007709)) (node (lf 1024123) (lf 828759096714264624) (lf 1024123) (lf 1024123))) (node (node (lf 1351717) (lf 1144009971319988270) (lf 1351717) (lf 1351717)) (node (lf 1548349) (lf 9298113862040845713436) (lf 1548349) (lf 1548349)) (node (lf 106390194929471084095537232) (lf 8265096218100487585864) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 3350935) (lf 138005219033176) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1188989884648439812) (lf 3506497) (lf 9076861010750892507148) (lf 1188989884648439812)) (node (lf 130304007577741) (lf 1144037459110920259) (lf 130304007577741) (lf 130304007577741)) (node (lf 118210990497927) (lf 9297969755648862617644) (lf 118210990497927) (lf 118210990497927)) (node (lf 7315742797) (lf 792718755963994124) (lf 7315742797) (lf 7315742797))) (node (node (lf 14161191059) (lf 3391869) (lf 1153012772662607910) (lf 14161191059)) (node (lf 16308936883) (lf 918834389742878774) (lf 16308936883) (lf 16308936883)) (node (lf 14295916691) (lf 8265042160611307880494) (lf 14295916691) (lf 14295916691)) (node (lf 13724936101522781798484) (lf 1153006726825377814) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 101165338640532) (lf 819744752982736926) (lf 1071986461069115480) (lf 101165338640532)) (node (lf 35737953558581) (lf 95667980976156) (lf 35737953558581) (lf 35737953558581)) (node (lf 1826971) (lf 7896125297933001785398) (lf 1826971) (lf 1826971)) (node (lf 9445872513900345131196) (lf 1107982275759226928) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 30239724199943) (lf 900819991971561526) (lf 30239724199943) (lf 30239724199943)) (node (lf 12685058205) (lf 9371720695450234617886) (lf 12685058205) (lf 12685058205)) (node (lf 1892581) (lf 9371900864724097204300) (lf 1892581) (lf 1892581)) (node (lf 3162383) (lf 1130534364192292972) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 1138821) (lf 3195173) (lf 1153002877057400840) (lf 1138821)) (node (lf 12416589989) (lf 963875879145463872) (lf 12416589989) (lf 12416589989)) (node (lf 17114341567) (lf 8264961087021922041886) (lf 17114341567) (lf 17114341567)) (node (lf 1908965) (lf 9372081014206750490710) (lf 1908965) (lf 1908965))) (node (node (lf 10537246859) (lf 3359063) (lf 7674584207470803320854) (lf 10537246859)) (node (lf 61026049777679) (lf 819742003801014302) (lf 61026049777679) (lf 61026049777679)) (node (lf 15638077641) (lf 8265042159511796252716) (lf 15638077641) (lf 15638077641)) (node (lf 7449960495) (lf 891797947900542990) (lf 7449960495) (lf 7449960495))) (node (node (lf 117108257235077) (lf 95668451606574) (lf 1071953475720118320) (lf 117108257235077)) (node (lf 99517816152213) (lf 1144024266716463176) (lf 99517816152213) (lf 99517816152213)) (node (lf 103367511432038939215151174) (lf 9371954891426951331886) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16577880247) (lf 1130537657895387172) (lf 16577880247) (lf 16577880247))) (node (node (lf 990878240020267148) (lf 783720897659125804) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12953526425) (lf 9297978754052024352796) (lf 12953526425) (lf 12953526425)) (node (lf 16980386013) (lf 7822338327135587500096) (lf 16980386013) (lf 16980386013)) (node (lf 2105473) (lf 1044943975603830854) (lf 2105473) (lf 2105473)))) (node (node (node (lf 2483200005) (lf 3506477) (lf 936857579513495560) (lf 2483200005)) (node (lf 11745468587) (lf 1008918477656555596) (lf 11745468587) (lf 11745468587)) (node (lf 96718788228421268288241712) (lf 123155906297886) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 7986798663) (lf 138001057775624) (lf 7986798663) (lf 7986798663))) (node (node (lf 1171471) (lf 3408225) (lf 8560081973902582349860) (lf 1171471)) (node (lf 7010555477762724118670) (lf 11543969836) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 12249124504285601153036) (lf 9298122878036193493036) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 7449944113) (lf 891797948303196180) (lf 7449944113) (lf 7449944113))) (node (node (lf 10256632915856606773254) (lf 123156242301024) (lf 9076870042139403075640) (lf 10256632915856606773254)) (node (lf 31339772796967) (lf 1135030261601239136) (lf 31339772796967) (lf 31339772796967)) (node (lf 9076798001593970114710) (lf 9371846808334429126708) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 17249001657) (lf 1062940781927301158) (lf 17249001657) (lf 17249001657))) (node (node (lf 6510092317) (lf 1144008874291871788) (lf 6510092317) (lf 6510092317)) (node (lf 2056381) (lf 112160655638556) (lf 2056381) (lf 2056381)) (node (lf 15101321431) (lf 9298167925027583557696) (lf 15101321431) (lf 15101321431)) (node (lf 141304358772929) (lf 1130534362313244752) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 2617434119) (lf 3227961) (lf 1153051255569743880) (lf 2617434119)) (node (lf 90673421238059478307651620) (lf 17046683715) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 14295867525) (lf 95669054717996) (lf 14295867525) (lf 14295867525)) (node (lf 1908967) (lf 138005219033096) (lf 1908967) (lf 1908967))) (node (node (lf 14027202703) (lf 3195253) (lf 9445669804630327558180) (lf 14027202703)) (node (lf 1450159) (lf 819754098428919860) (lf 1450159) (lf 1450159)) (node (lf 5436448841) (lf 9297978763947629002798) (lf 5436448841) (lf 5436448841)) (node (lf 7852679219) (lf 792718756635082774) (lf 7852679219) (lf 7852679219))) (node (node (lf 100615985488007) (lf 10469531676) (lf 1044949469739286608) (lf 100615985488007)) (node (lf 135802102669463) (lf 7527046286976412385308) (lf 135802102669463) (lf 135802102669463)) (node (lf 778267) (lf 7527136373262611120182) (lf 778267) (lf 778267)) (node (lf 2089211) (lf 1130517867491098672) (lf 2089211) (lf 2089211))) (node (node (lf 10773348923200854310916) (lf 918833285130903604) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 8389140541) (lf 9371909845535072895004) (lf 8389140541) (lf 8389140541)) (node (lf 140752589668572) (lf 9298122893429356281928) (lf 140752589668572) (lf 140752589668572)) (node (lf 3482023) (lf 1062977065811017832) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1138699) (lf 3227975) (lf 1152999578523074574) (lf 1138699)) (node (lf 130304812884109) (lf 774704908015599644) (lf 130304812884109) (lf 130304812884109)) (node (lf 1035945575462789254) (lf 100067101294636) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 7315497005) (lf 936833944040112140) (lf 7315497005) (lf 7315497005))) (node (node (lf 1220629) (lf 3506557) (lf 7305739412282139934768) (lf 1220629)) (node (lf 8929043885775664726162) (lf 1008906382290452534) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1744981) (lf 7896125293534955274286) (lf 1744981) (lf 1744981)) (node (lf 16443662517) (lf 792723697592205339) (lf 16443662517) (lf 16443662517))) (node (node (lf 1269787) (lf 900806791725080606) (lf 1153055653616320600) (lf 1269787)) (node (lf 106115288719541) (lf 9297942725255005323292) (lf 106115288719541) (lf 106115288719541)) (node (lf 2056395) (lf 117659958689846) (lf 2056395) (lf 2056395)) (node (lf 2089087) (lf 1130512370469748792) (lf 2089087) (lf 2089087))) (node (node (lf 10847144907794593103878) (lf 12215148598) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 16980091037) (lf 95668115193886) (lf 16980091037) (lf 16980091037)) (node (lf 1925351) (lf 9371954907919625748556) (lf 1925351) (lf 1925351)) (node (lf 3162391) (lf 1108015261108060268) (lf 3162391) (lf 3162391))))) (node (node (node (node (lf 1204359) (lf 3326245) (lf 792723697592205320) (lf 1204359)) (node (lf 101166882275492) (lf 1135012667535679552) (lf 101166882275492) (lf 101166882275492)) (node (lf 12819226783) (lf 8265006123018195828766) (lf 12819226783) (lf 12819226783)) (node (lf 15906676901) (lf 85221680726024) (lf 15906676901) (lf 15906676901))) (node (node (lf 112710479093899) (lf 3178841) (lf 9445624760937472376854) (lf 112710479093899)) (node (lf 91277957943850287122169870) (lf 10604445726) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 13758980235) (lf 7896125292435443646508) (lf 13758980235) (lf 13758980235)) (node (lf 140203773452463) (lf 1130531059349127182) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 117110136348821) (lf 100065759223862) (lf 8781713125362212110384) (lf 117110136348821)) (node (lf 134702591025317) (lf 1135019266484961356) (lf 134702591025317) (lf 134702591025317)) (node (lf 103367511432038389123694614) (lf 8264961099116549947444) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16577781975) (lf 792724797103849499) (lf 16577781975) (lf 16577781975))) (node (node (lf 1302559) (lf 819749694678155308) (lf 1302559) (lf 1302559)) (node (lf 499755) (lf 105563585773596) (lf 499755) (lf 499755)) (node (lf 14832803997) (lf 9371864829330008408128) (lf 14832803997) (lf 14832803997)) (node (lf 8658083937) (lf 1071965573368102982) (lf 8658083937) (lf 8658083937)))) (node (node (node (lf 1155205) (lf 3506479) (lf 1153030364848504840) (lf 1155205)) (node (lf 15772016811) (lf 1144026466477916236) (lf 15772016811) (lf 15772016811)) (node (lf 1153027620231151800) (lf 8265096195010743402526) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16577798375) (lf 138002668584968) (lf 16577798375) (lf 16577798375))) (node (node (lf 1215988393071165446) (lf 3309923) (lf 9076590807967389319204) (lf 1215988393071165446)) (node (lf 8781505959783715618958) (lf 1135001674298916908) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 13758980237) (lf 9372080991117006307372) (lf 13758980237) (lf 13758980237)) (node (lf 7315726385) (lf 1044920335634071572) (lf 7315726385) (lf 7315726385))) (node (node (lf 10256777044239291965446) (lf 139648178307139) (lf 8560226107782356140102) (lf 10256777044239291965446)) (node (lf 65424767508519) (lf 6641539521041959993372) (lf 65424767508519) (lf 65424767508519)) (node (lf 53332287332425) (lf 9371864822732938641460) (lf 53332287332425) (lf 53332287332425)) (node (lf 16443580601) (lf 1098969578946330662) (lf 16443580601) (lf 16443580601))) (node (node (lf 303139) (lf 864786796906020910) (lf 303139) (lf 303139)) (node (lf 2056383) (lf 9298077833243826683932) (lf 2056383) (lf 2056383)) (node (lf 14967038111) (lf 8265060189303468556360) (lf 14967038111) (lf 14967038111)) (node (lf 17248821441) (lf 127553751547992) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 11208351879) (lf 3391803) (lf 6493992581253686394892) (lf 11208351879)) (node (lf 90673421238059478307602444) (lf 1135023662652096579) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 125358554284164) (lf 9297942734051098345516) (lf 125358554284164) (lf 125358554284164)) (node (lf 109412288176133265261412394) (lf 140754333728776) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 114361021612172) (lf 3252619) (lf 8781713118765142343716) (lf 114361021612172)) (node (lf 12953460909) (lf 12080840756) (lf 12953460909) (lf 12953460909)) (node (lf 123709085556937) (lf 7896071250339426730030) (lf 123709085556937) (lf 123709085556937)) (node (lf 16443662515) (lf 936833944711200790) (lf 16443662515) (lf 16443662515))) (node (node (lf 7895918115861830975622) (lf 1144003926019784732) (lf 9445777915210640457808) (lf 7895918115861830975622)) (node (lf 135801968320663) (lf 8264916049926136627228) (lf 135801968320663) (lf 135801968320663)) (node (lf 1827037) (lf 8265006136212335362102) (lf 1827037) (lf 1827037)) (node (lf 70926889558125) (lf 1130531061630828592) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 15369347237) (lf 963869287243235380) (lf 15369347237) (lf 15369347237)) (node (lf 4094009373) (lf 6420241643651337650206) (lf 4094009373) (lf 4094009373)) (node (lf 843877) (lf 116561923440716) (lf 843877) (lf 843877)) (node (lf 3211529) (lf 1099005862830047336) (lf 3211529) (lf 3211529)))) (node (node (node (lf 13624254603) (lf 3375437) (lf 7674584206371291693076) (lf 13624254603)) (node (lf 8707709976289488486540) (lf 864776900563173404) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 57729796874311) (lf 9371765739143089799212) (lf 57729796874311) (lf 57729796874311)) (node (lf 130307900154029) (lf 1062934733606715404) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 10182981059645553156114) (lf 3408255) (lf 9002839867066505691184) (lf 10182981059645553156114)) (node (lf 64325255864371) (lf 918839887301017664) (lf 64325255864371) (lf 64325255864371)) (node (lf 102762974726248130400632852) (lf 117659421818926) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16443547861) (lf 891802896575283236) (lf 16443547861) (lf 16443547861))) (node (node (lf 221195) (lf 10603749406) (lf 9445795942803289505896) (lf 221195)) (node (lf 12953526455) (lf 7527082315773431414812) (lf 12953526455) (lf 12953526455)) (node (lf 6510321749) (lf 7896161326730020814902) (lf 6510321749) (lf 6510321749)) (node (lf 115457138711704186634616894) (lf 1062950677531951160) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 15503581351) (lf 1008906383028650038) (lf 15503581351) (lf 15503581351)) (node (lf 4362592303) (lf 9297942726354516951070) (lf 4362592303) (lf 4362592303)) (node (lf 1925283) (lf 139652204838996) (lf 1925283) (lf 1925283)) (node (lf 3391773) (lf 1153051255569866860) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 1335443) (lf 3260711) (lf 1153012772662198280) (lf 1335443)) (node (lf 127555698294950) (lf 13422362691) (lf 127555698294950) (lf 127555698294950)) (node (lf 1581121) (lf 112160789856286) (lf 1581121) (lf 1581121)) (node (lf 1892455) (lf 137998775795720) (lf 1892455) (lf 1892455))) (node (node (lf 11611119757) (lf 3359067) (lf 9445795897723312766998) (lf 11611119757)) (node (lf 131403519221927) (lf 1134993977717522462) (lf 131403519221927) (lf 131403519221927)) (node (lf 44535388921869) (lf 116559775957036) (lf 44535388921869) (lf 44535388921869)) (node (lf 139654017663150) (lf 1153006726288506894) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 7822230218758660702340) (lf 112161126023244) (lf 9003083061446384140336) (lf 7822230218758660702340)) (node (lf 134702322458773) (lf 15033630816) (lf 134702322458773) (lf 134702322458773)) (node (lf 122609976533143) (lf 7896071253637961613364) (lf 122609976533143) (lf 122609976533143)) (node (lf 140204310421687) (lf 891803996086911014) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 855771350710796430) (lf 918828887084392492) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 516139) (lf 9298023790048298139676) (lf 516139) (lf 516139)) (node (lf 9298167940976408625308) (lf 138551351017536) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 8658067521) (lf 1107994370387132486) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 1105927) (lf 3424565) (lf 127550328864776) (lf 1105927)) (node (lf 24741897609229) (lf 14362632278) (lf 24741897609229) (lf 24741897609229)) (node (lf 581699) (lf 9298122870339612098590) (lf 581699) (lf 581699)) (node (lf 16040911047) (lf 138004279394312) (lf 16040911047) (lf 16040911047))) (node (node (lf 10671480967) (lf 3309929) (lf 7674737337554715590692) (lf 10671480967)) (node (lf 3288719405) (lf 900815593186852910) (lf 3288719405) (lf 3288719405)) (node (lf 14027432077) (lf 9371756733043346669614) (lf 14027432077) (lf 14027432077)) (node (lf 8657903665) (lf 1130537656821645332) (lf 8657903665) (lf 8657903665))) (node (node (lf 87421443301511) (lf 783715955829489692) (lf 1153030364848652358) (lf 87421443301511)) (node (lf 65424633159703) (lf 7895918118056491204636) (lf 65424633159703) (lf 65424633159703)) (node (lf 1549291054346977352) (lf 138550545711156) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 140753999134904) (lf 1153012774474874918) (lf 140753999134904) (lf 140753999134904))) (node (node (lf 1351843) (lf 1008901984982138926) (lf 1351843) (lf 1351843)) (node (lf 1400987) (lf 123155772080156) (lf 1400987) (lf 1400987)) (node (lf 6510338137) (lf 117661166649416) (lf 6510338137) (lf 6510338137)) (node (lf 3195139) (lf 130849266401307) (lf 3195139) (lf 3195139)))) (node (node (node (lf 13356032135) (lf 3350935) (lf 9445525676248111906828) (lf 13356032135)) (node (lf 103915728511141) (lf 1144031961552699459) (lf 103915728511141) (lf 103915728511141)) (node (lf 12027664485213765386246) (lf 7527082324569524437036) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 16040943819) (lf 698140415009931276) (lf 16040943819) (lf 16040943819))) (node (node (lf 1543675923) (lf 3449251) (lf 9445525690541763067942) (lf 1543675923)) (node (lf 3691405331) (lf 1135006072345428020) (lf 3691405331) (lf 3691405331)) (node (lf 123159329734856) (lf 7527172397661583638574) (lf 123159329734856) (lf 123159329734856)) (node (lf 2007157) (lf 1130533258909286422) (lf 2007157) (lf 2007157))) (node (node (lf 7896026205551422750854) (lf 783715955963707422) (lf 9445804936808404729936) (lf 7896026205551422750854)) (node (lf 9076626847213796245654) (lf 6715398554930970476572) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1810587) (lf 8265042165009354391606) (lf 1810587) (lf 1810587)) (node (lf 114852675792889672121417788) (lf 1071953478740197424) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 99517413499013) (lf 1135006073083625524) (lf 99517413499013) (lf 99517413499013)) (node (lf 12953559213) (lf 94568603549726) (lf 12953559213) (lf 12953559213)) (node (lf 942183) (lf 139651667968076) (lf 942183) (lf 942183)) (node (lf 3326217) (lf 1153049058358591592) (lf 3326217) (lf 3326217)))) (node (node (node (lf 7453250302387237781643) (lf 3178833) (lf 9445561709443177447444) (lf 7453250302387237781643)) (node (lf 26941189349415) (lf 954848893110747164) (lf 26941189349415) (lf 26941189349415)) (node (lf 57729259986953) (lf 7822284272944942678060) (lf 57729259986953) (lf 57729259986953)) (node (lf 139104127393965) (lf 1130537656284774412) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 99516071190675) (lf 3539327) (lf 8560181059691454447664) (lf 99516071190675)) (node (lf 64325255864357) (lf 1008911879848591424) (lf 64325255864357) (lf 64325255864357)) (node (lf 14832803989) (lf 7896161322331974303790) (lf 14832803989) (lf 14832803989)) (node (lf 9298262528114529304756) (lf 90170356072484) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 1269899) (lf 963857187447791646) (lf 9445804952201567518828) (lf 1269899)) (node (lf 1515703) (lf 9297969746852769595420) (lf 1515703) (lf 1515703)) (node (lf 6241820749) (lf 9298167919530025418806) (lf 6241820749) (lf 6241820749)) (node (lf 141304358887647) (lf 1130537659237564472) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 100617059360903) (lf 1144014371850010678) (lf 100617059360903) (lf 100617059360903)) (node (lf 4228309023) (lf 7822230222052832739358) (lf 4228309023) (lf 4228309023)) (node (lf 7315726437) (lf 138553498501216) (lf 7315726437) (lf 7315726437)) (node (lf 3522845) (lf 1130538762373087342) (lf 3522845) (lf 3522845)))))))
set_option maxRecDepth 524288 in
private def p35234 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4bd619f92f4a0b300a40129058a60718bc2868462a6034b7c02388bf00d20d8645587dc86bf0d7c1d88360a5ff01240cc8130a4d706dc93552f583724bd297ec81d0fd3235c3f452fb802200340aa52f9837207bc97bd29100d14bd6313804f03e14bce0dc80df066a07c409a881f25e323143f852ef80b211b2195c7130e2a0562193c32b07520c9a976c58b25d716bc2e652e9828616dc29452e78216165c28152e5879e0f241e58c6682bb15742ab84150f1105660ae801702b1490638a92408233038c08c51b58b161732345c01b012e46d2343c68b0bd21a1a971c25325c323b4416c8cd10594b7e312864ca5bb1c9c86752db844a0a5a96cc61d03c54b5e27e8572a5ab196434d52d38826105c10052d188220d62967c0e302ad4b3630a84c70d15468614b874923414b1e42f88c090534b1c41452cb8c4e014c3269109917223844368460839f06dc016824b039d441e071811ea20b441c88486a522094b2616e927d874a49f447252c791d223da8e5c17b239615ca95bc105256d4b160e092c38c8a0802960c7b70ba512c620584b0a57f0e4421d45d585a610e22e9c5d50aae174a95ec8ff10bb0e94435885ca5770d0c95cc8f91093237c42452b78b2e46220c9c17903254ad61c88434a5671e04205869aa56316cc2e644e589ca1b72957c8e3119d4ab63be8698a557070c1188020a5531184953d28700d54a96023928aa5470cdc0f852a1881610d294fc0190bf54a763198461887e118294dc43f00a6118a94cc81311a323144685297875a0efc1385295838219042fd529383e24a4635087d48eff1dfc34f528f80ce203e40788e30fad20e646b8838a51b1a8445c487fa4e621fa945c43f08c24a26033928790da23843ea5285845e0aba75fcf7f05fa3afa941c4f3250323ac443c8df110d466e3a3919a8db317ec3a886d90ae549fe01d8456a4fb23d442a527b87ee10ba93cc3cf0eb549de2bd8758a4eb10fc22e527391c221b2938c1b7039d1d6e3a3875aa4df0abc34e47598e8e1d6236ac7510da949b634e822f07891b5636a8572a4d70bf4301802f03a149a61b492679032238442552658b72106c3c551a9882646a2931c74f0b6a1c8c3c45261881e1d3c38587ad0f11497e1ec86710ebd068e0bd81a2896308bc16482b4895712ac2a284b0a4bb15dc29b85c6a4b71d342ca86f30ed949662c2866b2335495e207878a8ed71dac6d887911b5d1dae3cc879f1c2110f62cc876a82471d343b4876b0da6184c2fd411d823a0044091443b887a0e9c21d52558076114a929c4eb002e14a429387c18c8611b23dfc00b0f821efa928c65f0935492e02e924aa49f1d3c38587890ac21b72926d1931159476616491d8a497148c3218470a49310643c652478c1e1142922c06d0a7a487c3ed52438c06073a920c4150f0d48fe38485d90c9948f617583c4a477123431c846ea4730b8c1ad431d8076140408f425f8c3200f412f831d03c548de913884c9133238445c47c38f86226429e523581c6056a3c6c74f0f1921464628850a46706fc01e8020a463138c2b9522f89de14f2916c48b244148ae30a84c308b11fae47187ea9d373a7474d8572a453187401e8454a44f238c40752258a0a14f2911c48d244318e4236481781ca0f123e3c7c7102d01fe0bf807ea43f231444c521d8c8e0ac290dc3110c361b5c37f521983aa008290bc3ab0569485600d8154a427196434c52118e9e080432086450f19483e323846ca41b0704100520b81d20552904c0e302a9135e26b85cca40f0fac0c84115822a041401052058202043c01041918b2e0642901c107004148061ef82d3086947fe3238470a3df05e48f751fd8382191c10051fb8f561eb43d28dae8fc7235c3f151ed87c610e2421c17923d91fb646287ec8fa71f4c42151f98e9a1daa447c8f5111d47de3fb88aea3eb23a441451f3a32e22ba8f8c88f11ea239244ac8b311291f2e3e58892a3d305e48f451ef8b3647b61f081928157166c05551eb828605aa8f4c59d23d11e1e3a78786a3d30fbc0c951e78cb21a0a8f2c2cd23ad478e46586c6a3c320fc46f88eaa3bf18f434c51dd845e0ac2479c5f10bea1a62473c5e70bd21a623e4c8e70cda1f2446486ca919723cc47a88c68f9f1f3c46551bf87ae46fa8edd19311c947661ef8434a3af0e3c21a518f870a463a8eac0a70325474e0e181c5078947461178276a3631d341f6867f0ed946b63a391ac904b0fd48d847f791d21fda3ded1b9085d08b63de88250459473e0e983e504e147361e783cb1921472e07581a2a393218c41ec8e91079471e2708512a333466436551c58c7e470e02e846ca38319b412951bf8b1219b43af51bd879e0f345d551bb845e0f941e251b9a32e218a8dbc3e7021246228dac193031e0f9c08f51b3852e0e8c1a151b185ba0d0a8d7c37d02d546b62c4875ca35704440b651a982f605040d151a78c32115a350c8e110311a7e34f85ef0d41469647f842f10d31f4c43451a1a3421de28d1c37d028a05aa8d0c8fb106b233441a483191ea20c28cfc0e3004106960bd81a4a33b138c281519b8d8e1d7c8ccc8c9232f23a4473480191ea20028cac8fd100b22cc402519391ea23ca8c8c383231f0f7421a518d87ca09ca8c5c8f311ea2182055c17901560fac0c947d18fa21ff20c8c179021606428c4c1790321) (ReplayFast.packedGroup 6 0x228a9b9c62726514dc603b8572a6cf0164238535f8c024b7a979c645258f01ac35b86bf0d5e431c86790c9255b196495651c38c2619643b18680a18b4b1c3ef48d980d611fc99e406ba6be01ac23990c50c72470c97990c50e6e432c39890cd0d9a4d9c31890c30372013c285833f0e122364462881f03e14dbe94880628ee314743b8536b88e611b28e1d1c3211d4da602e852308dd4d9e862935f0c7201ac239936521454cd62c98502a4cf499c1b552f3a6ce428c85d935f00d611cc8629019008a4da4006805d211e0cd49b590cd0c62430c285933525e6432c83b860f26db140422b536ba6d2006400690c526be18e403584731dfa3bec307845708aa164c9b585190a3a1c342b984950bf54dae9af90c500d611cc9ae5335808a18c499a5369a6be01ac239922121894d9e862935f0c7201ac239936580be11b29b1c42906d54d861809304a6bf42fc03590c308fa4062982c33724d24c4242ac0b90fcf23843f3483b803603223f8c8f510aa0e92302c7f1118a1f6a035d0c500d600fc302805f00ba428c847901910761cc439b90c3219a432c19f86310a161b3438488d911ba231442f87db0fe64c1241dc05f214606e480c805d211e00fc85d83351076017402f90a3203242ec01f908f265618c4866862d219209f434f87130caa4d7631c8468a6b7194c2fd483b80da4a440f54605a18a01ac41d90bf20321ce439890c3219e433499b850710da238444b8604a6a313c429e534d8cc21a72994c1b9265120ee41d90a3217e430c80c803f26294bfe284934c907742ec01f805b00ae423c83590bf2186142480c883b219a1cb4867935b00064bfc2e287f326a214fa9adc50900ca1f7c42f889d0c094d66305927e88bf10fc22f53578bea1a729a6c43f269920ee19c883aa69b18cc9a69355866a4cb2035c06b20314cd698886cd0e124cd441153538e360d7a99dc05326754d4642f889ca69f1c6c295534da5aa118a437c4610fd302e43f4886ea697165c0c753498bd21a729a3c5690ac614929a2c8e10fdd17762ee85d726870cd40f85293806e4a4a99dd31f25aa4c42992c047248b4914034531183724c4209ac0df02694c6621f833f26064cb496ad31910e54a9e305803709164a4e2638454898b131425b85728ee314642b946e78c561182035d0c500d61b9a302c5c50a7d01ae2ee85d90bae1814863933b219a4a9c8518045252642ec39c9325219e18e403587df0fba217c455848b11ba208423781ef0a0a09f4382876f0ee24b548645293808a0cdc9495331903223843ea806ca54f4cec95390bf218601b43ef885f113a23749985341829205aa998d0cd0c7617f42ec85d70caa11bc9988505219614fc38287330f2e433a99fc4b50ae54a9e99d92a6a67b4a1c036533b8bfa18dc39490c3219601b43ef885f113a4cec85f848b26614cee03685d70bfa1814863933b21460114989533b8e5a433c31b81c1041642ac35890c90cb24ce634c92a38e1617ea302c5dd0bae181486587290e6e1ccc86690bb219e01b43ee88ab10424ce4851804525454ce610586b921554cde023931e907718bc41d533590be237246ac8e111a920ee023843f0a12118c436887111c223143ea87f126091b9e86286e7266a20ea998c46f2662489299ad0c300da1f7c42f889d0c72182c32a846f0a0a14f429f933121961ccc2e290cea66313bc99a532383720114988c631254549fe32c868480db01ac000806c907742fc023883b214601ac922c7df10be21d494e52358cb21a72467c161246920ee37390c5266e18ec0e090bf008e182c77e90c300d61f7c3ee885f115621d441d931f219a1cb439490cf119e0804105865504fa42ac21482c5047a1ac486486590d0a1a0c2cc876907c64c8a467d31f219a10fc1ab908f0a12117a429c08101b91d5e213836a8dcf4314863931121864914851804510a642ec03587d711c6233c39c87310e6e433c86690cb0d9a1d5c37384ef09e249fc83b4853808a18e403587d70fba238c45588cf1042214c99c8335066e423c866852326614ce60dc81f106d2177c31890cd0e5a1ca486790cb0eae0c04373907709de49fe245860f24fd4cde10690baa48b431c8618639041642ac329865508de14149228001004601ac3ef845710be13bc44e853ca48b491427786b9219e1ccc865933589e249fc83b5333846e0f120c4c18902414cc6245846ea65f06648355311a6224312996c1b90c6607c2995c1b9066a4a4e949806aa6530a140f75311a6221cc4992532784fa0322992d0bf254f430c02390cd254e4c7a990c873263207ba988d0bf218e4c8485186330372430c023843f00d61f7c3ee885f115621d4410931f08c607c40f790cd0a0a0cb413e932521560a1c86493110efa1ae48675325a1760b6439686552647433c86185d30b8a10ac6c553218c76070486190bf008e01ac3ef885f10ea227498f90cd2642423c1ab8201041642ac06d86a9055a4322990d0bf21864c7c86685090a7e171439690cea63f10fc317850708c54c7620d931b8b72068a132c8bf0c990966132825907894c664558820a62f17fc32653158c6611f495453138fbe217c43a8460a62318f439285f50d454c3e326930da4e622e2296c28703dd14ae29585610a594c2e02f920ea613138c29446d38da618642fd530780864c1609a800300d1)) (q (ReplayFast.packedGroup 6 0x11499445dd809e1772458c053263122ae21f93029153014c9aa48a7836e490a452c74724bd228e2cd91d48ec31d1c3b041cd836e07320e5c1b7039507460db81d0830f05c40c3482586ce20920cdc173033507ae0dc81ea88c710fc23141ef837207ba0f6c1b903d91dd63a487748ef71d243bd47778e921dda3b9c7490ee521ae3a391be8ebb1d1c3ae475f8e8e1d7a3bcc7490ef11ffe43587fe90af22cc42b488b916622c243ec8b31115217e459887c8fbf217c3ef47c591561f1244dc8ab113521ce455887280632334018487b919a21ea41fc8df107d1f3647487cc8f7723a43dd465791ea195a42cc8f510b1211647a884490172314405488191ae2202404c8d710111f8647187e08017238400546579186195a2f2c8b70bc9155645485549143228c2aa489f914a155242cc89f0aa9215e45385548f9b22842aa43a590b20e923ddc857074900c63e6803080171eec00547c58f8a002a861c5f50d0542ee0bc934a8dcf013437350ab8b224ac2851c0532659423e23e9336a0ef0704969506b837e4b62272c75109c9073e30381cea0b3014c94e443d8e9a10f280cc40b23b13bf63a7925684bf06fc12f40ed82fa03b236ec7510db908ee0e1823a8f0b1d3c3c247898e9e1e223c5c74f0f1506360bc818c831f05e40c7419582f206520f1c1bf03c5198e3a986628ed31d343b447678e9a1d9a3b2c74d0ec90bbe0e282ee834305ec0d041a782f6069a0cfc17b033d1db63a6876c9df70f6c8d648dd8c864da246cc41524c523063a792649133017c8fe48858b3246c2436c4bf08a9216e1dc83b306b51176312843f261e1172411c139004109ee05d802084cf1bcc3dc41f18c4e06e413381f084eb09d41d5827a9033141423547fd80e202e23f9c63f08d91f7632c86808673189419c889925bd1c1630a92928d171ff41d288b310b5176642f88228a4715642924339837210fc40c886d03e2118c196850502b50c762da924886334c44133d28d0c9904c62cd868a80d740640358131090e430a100c8e9110904c680c82012146011403582012146189c3f983192032148c83b8131211e146c28f88d8826340640988201214601ac313831d21564b0c32693170bfa180486390cb04ce416419c80688a474064861831902621fcc10090a300d6189c282937f0fbe217c44e88c111ba4d4429f864d219617643ee908f0a464334382879726f51f7680c90c3063204c410090a300d64dfc3ef885f0a0a22749a890cb06731f74455882125ea1cac8664201a70204c618c8505063a42ac80c806b0fe604c401f804500860104851908f20d607043238523053a4334100832d258e48fa098c7f3203201ac18c81310672146c291851f219a188c46cd0cf007601ac77e8efb0c9a4c5c2fe8601218e432c280845924564cfa19cc7f300d6192c19c805f04390ce618c806b218642ec3f99019211e0ce486688d90c860c7485592c325ba188431390c921460a7c10087230d3d4b0e80c90cf917e42fe45587dd00d92366035864b0fdf070410e4131a1761fcc861901900d60c64282831d215641dc9bf87df0fba217c455889d1182237441093510a7e432c2de81310a46147c02e90cd0c464c4491f864d262e428c19685d9218e070432382010e0a4e2416692490f2e433c3b187b882630c6428290c3203242ec035907726fe1f5447087ef0fba22ac41087f3063a42ac84783392686236406f90cd21460cb409881c100be4b0c14e932e86330c74855901900d64e149c19315219a188c9c5816101c642fc02e8209119e428c19681b9008a07c4411885f11820c6285fd38b00d64c54866862327064e1486190190c9642fc2488047263e21cc455837f117e233c326935f001a17f49b690caa7174e1418e90ab203208248518045270640648619315219a41dc9c590bf00ba01ac311938526fe1f7c42f88c10c9a180486584710c7e4324355937a84cf01ac13384c7259a1a143b18659219e1aac864538b808e4c7c943937ea62b4e0c9c290c320320d3c9c59077119e00fc02e805b217e4c54851538ba70a0c74855901900d61cac10490cb2146180431380450c9a43149bf5383a11e40649c29383214601b403586270fbe1f7442f88ab1182208432692f50c02433439590caa6ef10fc9bb538983820a7c32c82010d360cb43b78706a70f1b542b980eb09d94b3613392cca70b01ac325938304390ce62858338a70747fc3f9537581ce15ca96bc4ff25ad4b76035864d262e180486390cb0da6196486486ab25b91fce80c90bf008e4dd40364339867248fc42f87f2a47f188c91f5381863a0824855537d837207c29a1c1b90c4e4d0a990c1b90dce0a3c990537580d64c4e3129312a60f18f491a52f380b607041ab92c2a47f230446e923e8fe71f7c3f99306863b4dd480c90c325e601ac15d864b063a086a963c85f0fbe01b218ec06b090e01b403584870fbe217c460831d219a188c32686010d7e4df218ec505063a42fc32392c691b3010c9bf860502690c760358487087e189402388d908c50c66326860121960c6418e52f3a5e601ac15d864b043647fe02f91fea6ff009c034537da1964dee39a90cea6f3192c11052f380d6406486182bb0c9642fc10d804700d6121c46c931f25e643329bbc50908c54dd6035864b05760882296c1b90a59224e2aa889311be) (q (ReplayFast.packedGroup 6 0x11fc98993e0a7c7147c23853db8c064e9a9ecc61d007a11629c4c07724a108ee330823a91b34e24310864120e2413446c93d926cb11cc23f9365228d4f668268041040643648bec02900cd236646c820321b1236631086410c0620648a3805f26d6188414f904d0c82180c01487d7244e0744178820922564eec8c08819228e226402f87db10ab487c31084710d3a1a7c28285f50bd223648b4853d09de1e9437f481986c222fc826847f25bd188631093d9219e4132310d17d27b221548ba881921b2180c310864c84cb09949dcc0250082019a40cd16927b64274826917d27d243a402293d92772419c97c907100aa4f8c3ea885522ea49cc31086ad22b6118440c9146a7d321548ba917d0d5e080c88d53e3a7b24f86036904ca7b74f6482693b920ce0094021806922fa21548ba93db0faa49cc35093e321b2413402193d922fa21548ba862122d24ddc8a393e1103312243ed921f0c3a00f422b84ef27b2206429e53e7807a115a9f2c7d524e64ddc8b453e390aa45d4301904d00864f649dc9067004a45f431093e4a7b3413442a93d922e94f8642a917522fa017c02c90e927ba41c29dcc85522ea41349dc93d9890e45a29dcd17d10aa45d482693d9008a43a49dc820927c54ee642a93e1044241349ec804127714f6642a917527c2436430193d922fa188482693e580d209961b08264a7c34f6482693e520e2010403393e520e245f442a917527c24f8a9f2d17d10aa45d406593e38d5e446a9f0d04d008221548ba917d0faa1a8410190e927bb0a3c92b53d9a7b2451c826802921b218749ef93dd22b54f7e24493d2a7bb21548ba86ad22f94f668be885522ea1884826804708c24a944398023117e4f649edc6ad22b54f6642a9175209a00a401390d9210e187425f845927af14048b488c5230146c6307848f27a521568268855228e4ef48be8855228e46c488d93d7219643a29ebd17d10aa451c315904d040e436401492a4a7ab00ec94953d3806e21b29e8c87b113d4f1e9e3904ca78b081c86c53b78c1e4eb2296c62d0a5921568d8911b22fa21549d793b690ab46c488d917d209a41c442a912b27a21a849e2820d21d14f4642a912b2792413402087d500c54f369e4860f0076084c22a90d9093a090c04653c9a09a00a410990d890ab41348d8911b22fa215483393cd004600a486c861122d24f243ea806d08e6120c436915aa79341343509273278a4f248749147279f017c91653cda09a46c488d917d00824ecc3eb87d5244e1a849e290e90d62081c8c290d90e664eec8c053c9a72a1b9a9e2c62d11654eee17f93c4a76f1acc8ad4855a09a46c488d917d05120104012807110aa4ece031904ca36345f49dd93b720ce082c874862d27664f24838807123614f2e02e9220a79341349e19147275e456c9e3c48322d14f0e82693bd88fa45a2945d28b20994ebe31c93aea5f318b401292f8a76745f410590e90c5a41349db9067004a4f0c9d993a927794f1630481d0a78711cc82693b720ce45f424593ab228d4f0624a8662a77f0b8c1ae53bda28e41c431c92eea46f48dc1b453bba09a011410590e8a76f45f410590e90c5a4134022821121b24edc0f7828f2773032c83853b7a09a00a49b75395806e4e529dac60927614ece316804525f30a3c97c53b18e6e46029d7c48d25dd215642a87d4a75b122c22a53ab8c564ea6023802525154e56826847308f24e528d6c04b23594e9e016824324e14e96027833526f946b603891aca747221c45053a1884e0db29cfc5570a514e7609e80eca73715842e6539990a20db29c5c6af27154e5e8ed8778a72b456c307886ca727142423a8462a7230f7c21a938f876609da9c6d2bd0ee91f0e3e18870a7171fcc8be5389841645d29c2c10907ce166c8c453838fae1f5491386a103a249c40f7937d07a20be411283fd0f76211c1a15381808a4dfa865c63300a60a1c86552cf855a1904906427b81c609ec96751098c4a4422097c0df025d4cde99b9274a6ef01449bb537b8dd617ea9a1c3790869097612e865d26854dce41683a48fd3013437382890fd142ce36086ad21654db61718320a6d30bac2725361846e17ea9aac50108b14d462f78680a69719849a1c07504754cfe206843890ff416443f84d4a66f487c43852d9a63e141c96c532f91e61c92996c3ab03250d1e1a3815aa643013c9a153198c7e11c298ad27320b14c3e20d93058b720692981d21f0a814c0632c86d2a5ff1804326450ba15a142c85b51ad850a46b297ec3e123114b76206819ea5b321c490f853ea4930cd492452d585ca03b2969c5630b994b0e0d48d84a53b16cc0d052938a02469a0d3c5b9034d499624b807ea4c73bdc77c8572a4bf01dc25b9250a4b3012c9b952578c4e07ba86ac6c10d664352924d05925aa428a866c04d2199432e8659058a487185422a50d38d821aec869522b88220d6a908c08f004147f647b919710d547662d981a4a3ab1edc21d480b8c6a484a3f2c80b0fc947063d585d2a37f16440c751b1851e46b605c92fd03dd433682c8633050a432e43a85d903dd432657f8a9d03522a0a863c733087511be323846e816302c43df48f588fe4c02474c74724b10c66313831891c718ac99048e1808a4c1246fc05325fd235e0e09210919b0f648e048c588f64d7a461c04126e522de02293609167) (ReplayFast.packedGroup 6 0x18fc9b5806d0fb6487c152848922b611c48b485050519155612490d922ea413422d85550046009c012908720ce18743c093d708ae4f6425f84908f0345d482685f188fe433a2edc057259d15568ba8625209a11fc945453980aa20ec0af44ff80ce41321d2c60300521f5c3ea92270d42229c0e8925707a208941d24249a2ea09248a3904d08fe01b43018818869300a494793da8493071c04486210c7e0164238824920ce01cc065822104364b3c15684ff069203242db81a289ff4b3c1568153019109268ba86210c7e022402c936b209a00a40e3824905764f6c110821b102a4b3c1b0834b00ce010c84e42498c4218fc044805926d6413412484a3a17e2052150c04500cd09263108089223645d431f805926d6180c826802903a20bc412490e9041244ac9dd918105421f6c03642a18112188402c92cf054218fc9b58854849345d48268029114e08fc124860303a2188404480af0d1a3fb47f8804525ee0e96313804524ae4df416e83fd06ab0a5c41a83a4862316c43c442a580b21fca146c5c30a7d09969f2806884bf4c543ea41898c4e19320c2c27d0d3d03c601981890242474c9084089811245a2070c6030052189c02087d70faa489c35088a703a2230c92b937d05ba0f44145828d01631fc44138252811302c483380e122ea46c48ad93c701110386826848701134f8415290e9209a41c402087d506c21a8445f808922ea189c24388c301c24df488d934d01e244aa044c7db243e1f5493980b120ce022401d82a521d2188431a860f2362456c9e39059228e122c22b84ef244a11a2070c361117e0a94874904d0c4e121c32640b1811200ec15290e920e2413405891750c4e038494991810c0245a4243826481c30a94874904d016245d4313907108e64ee43ea86a100824df41b088bf01e20384895412f8be24d5a078c2a521d2189c044803b066a427432680e30bfa180c30090d923020c7c28081e327b202ac09040e1854a43a48269071016245d431393b90faa1a844599363223502c68268025054a43a48b480b1228e18cc23e92a48163183c04486210c6a00ec245845709fa02c42b1922108d2017429440b18112183c01d848b08ae13fc9d686210c6a41c48268071004a02040208ff31fde132496b84690b6a1a7c13e82cf00c6446c3eb87d50fc21a849e688d92255022615290e9209a41c40209087004e0d5489580630162427404486330c4e451c8ba805d2459022615290e9209a0d548959087004e41c402080630faa1a84994911b011245d43eb9227042243649dd9181030a02de399842b2309022615290e906aa44ac82690710082421c01380630faa1a849be832f03de0a34145932922360d8445f87db10a21f5c913926b21b200f430e808922b61214070836d0c9a0bc42ed80b703c503868269071210e0d5489582a521d2010401380630faa1a849be932922361f5c913926b21b202248ad84850c3a00f419781ef051a0a2c13e8361117e18843468fed1fe63fbc7f8864d0d7a176c3009185016e46040f1825f06220384040934b078a10943c083a50fe21eec41688e511ee09343ad87750dea32da070d071210e0d5489582a521d24134020802700c61f54350937d2652446c3eb922724d6436406a80898c3a00f482680270082018c3ed88510fae1fac3f080d120ce060c0388089011608f424e80e108b20d9c07840b18faa4d1435087d703724e9419a80df0bc207ac058812e81c300f4070906a830b1f6c42882fd06d903c627780fa81c30bc41b640b7a09a421c01382a521d241c402080630fb6487c3ea87e70fae1f840dc8fed1fe208f4130906700e2023404487bf093a127c251818501c203c442e92290aaa11cc05b85ab0b4e14e48b441cb85fa072a46cc2a521d24134838804103de07ac3198335228e427424693ca86ab4134843835522ea236488d82a521d245a424393810c4e4d8e1b088bf0c9a4d36301820f21b14c4e30e93e691b30a94874904d004e41c4020936f24b1117e1b0806286ab413410990d9004e41c402093b106a3182418180630557203c0e842a5a62645d41aa931322ea41c446c911b269a4364152845f21390a969a690d920e2188432088d922364c4c8ba835105fa421c071805b209a00a402093b30fae489c9dd91810fb621441528733230a4d8c196920d2412056c15593c58b6e06929a6d313040e45d2152d31322ea41c446c911b054a4274106912b278a117e826860f008200a41a882fd27660bfc84387d52302140401d927322d2115c239848b228e142422f4355841a44aa152d31322ea413483888d92236188432081c10082016c106912b054a4834103827d21b200a403187d70fb2489c41c93bb230218341a882f105fa421c0718427058a090c1aa90668daf1b5c1774355806614040108459012e04821a8d04d0052010403187d7244e4eec8c087db10a21ccc8c2842906d90a969899175041a44ac838832d054a4f1482680410052018c3ed885106d10a961a883550c4219047f98fef27d60f14152934ca7d704ec1d582f1262645d4106912b00b60704307820721b20bfc17e9181210e00ec28081890042499422c47578fb621443ab4189806606229b2c6210c824d94826538b9122143a989d313228e23649c5911aa7d300dc229538b80be4e2c360848922b54c4e82690710082)))) (q (q (ReplayFast.packedGroup 6 0xe4c8ea53e587aa1b943ae41f983f230729ebc69311d14f460e982e506412dd63d9843a83f32dd40fc8d84a59f01740b54dc789b616342e64d2b813634aa6afc6930ef134ae048802097530b540e9821683f306a40fc8b7527ca2ea2673c4c91527185422b430d90ae23ba0fcca9319c607e2185c7bd0eb907e61f581ad07f206a40b993d71616064c8f4818d240e15742ba8dd101de042408380fd1b8e1d1c1e78d2b0dca4f443ae88e511d620048c98831107e0c3421383671abe0b5406980af03f21fc41858223259d07e61f5817907460b6c0fc83c5082210546738dd3052216b43bb81e503361c04092835e861b0f3c3ae88f110d223ac41f8db7061a10bc16d82dd038e0aec6af827103f30ecc955814503f20d629e8c79f1ba12a4e9e881ad15260e545854a9396ea0e546718a92a7e719ac9f5c42f23721d7a9f2cce317494f465ba8d84a79b0fb43d8858f0ed1478680884a6a3334ae43bb4dcf814603726e5c1110a0537262d887a70b9d36de1ea91e10eb9338e1f58ce29b1716c42e64d2589ce03b2674c0c1055d338e2c88ff29753362c5c981ad17512dd61ef8b0505ae2dd420791d696eb2dd45828ce3279a374a671cce31baa0b5c1ef81ab0af62eb40c8809f1b96063407781091a5e0f5437293b30f1e1d74475883f19d210d41d9840904e235840e382dd061533a61b2837906120b746b04ce385ae338c6e981ab27ce2eb2671c7b52765337e20785b1086e1cac3c44cb9871e05aa5d1d1990eb12dd658293d127d60b5c80c83df087610d43c787b3076610245ba8cc319ce33a40d5857b16c60644055809f19c6337c0c682710cd603bc08481c719720b741ea86e527ca1d7a5bac43b0f1e1ecc1ef8435076216b420386930ef223dc47d88fd232e1f3c4458db703564fcc5ba8ba30cca027c9c84ba387be064421d87b31b6e10d420483b30f1e40645d18db91b92027c2688579272209c436185c70c2e192c29886811b9e17bc0b5821f028e48325d1c3df086a0ec421d878f203215ec93b875f0dbe0f549f88d2509a21b0c325874102d64bcc10f4b758d261de447b919717562e8c2bd866b0ebe49dc1ea86df27da2dd29f9c1ab07be10d41d9843b0f1e02ac5d580a30af64e44332875f07aa473c5ba4db787be10d41d8843b0f1e37449f98db70156028c5d4939107b616249fac6650ebd4fce2c2866b0ebe1d641ed83d50dbe2ea469593f182120c929f7c76304e54fb60e98322a7d70e4c58253e7813e47a29f2c8eb107e0c2a9f0c09f03194f5e04f8ba8a7a32c149e6c7b727930e4c9e3c2d308754f0e2c7912aa5a74b4c26453bd8d26478a9dac69319c14ece1c9843aa76323bc9d6c88b0b8d4e560518276a707103c3d68438a3c7478c3bc532f8c7a4cba57ac40906f610d2549ca7915ea06a4549536b8b6646a26c5c1ab0352362a9b2c7910cda21ac9b1d2e1049d4d5e41a8292a3031d2438182dd23014d36204837b086d4d2e1f19174a17f105c85f52f78c8611a2967c1c704e147868f08308a5270ee4139528b8102061a943d1db1df5497e08b9188a46f476c3ae522d8dea1da2912c85711f9467e44384f2a03b021c80e51858de61da28c0d2bd0ef545d6168840b087145a63818776a2b71edc84e514785ba1fc2895c5af0b9d4076874901d0955446e9e884a6a1d30f442bf808721b303cc0c350bf8186476284ec58b0b9d42461c782d90875421e16c87b7257d419e8ed8776a09b030c15a501d90f61fea809c89511f9404642f88ee9fe7027c0c94ff18c2a3fb613888df84661a0246cc503118700ec921483b83e60aba40cc59110851d5e2c881928c43017423544ff88120de421b404f89fe013c02980512021013e27f901d009e404a27fc043008a011c8484265808a11f43198069250e118a124d3bb05fe48da05bc04100c502263108089049220ec152914709fe18cc874820b041a446c05b826489ff42fc46f8621011220ec15291470eae4a2a132c089209a1d5c85f88df1fda13fc84e826522361e048338073038e188410b805710310996310808910760a948a382490416085413290e922561f5435088a8816f1884044883b054a451c13287d50d42230c05b908700aa3fb485f84ff11be1d5c124904d1fe63fbc3c0906700e603240ce80330c1e497c46c4fed816e421c27f883b0c124f548c04265a17e4f8205bc4ff11be1884044883b054a451c3ab8249209a3fb47f890bf016e44ac10690e90c66099486c938300d1436605b912b09fe4ed412442658c42022441d82a5228e092405b912b041a43a431990bf11be1d5c132904c816f42fc27f88df0eae092482682fd00d21f5c3ed922710a24eec8c080b706d942fe310808910760a949e1914689ff1884044883b054a451c82693bd04924364310808910760a948a3820721d2237c3ab825f09fd237e310808910760a948a38249209a008c0148027004a4f2486c908720ce44ac0df820700e64e54874916911be4274838c055233d236696b845691871d5c044862104fa0ab487488558c6607ba41dc6550491206615685db0d3e032420a931a8f034a3c9d347578c420924044904d008e451c146c48b054909260448621209a45d412490d9051a011402390e9228e0814156820326ca2264895911b065a1d5c036455581ca0bba146c555228e4134310808900b2) (ReplayFast.packedGroup 6 0x1ae4011800508e6035c1528c62800b181c9d3881506c220443f182470f024ee4002808d094a3a441468f869f373f04a4992230d72181c9d3881506c2008c6318eaf808e018a631c3ad048e0efc13b8f9b038e0eb42af83bb0ada3e2c01d83291d5e140c18184f118c51ae630393a7102a0d8440887e3048e008c35c949b811a00140314ec39d863e1c2418f8a9d8711e423e8fa48d73181c01183ad077e09dc252803b0d7211cc247848b0f02011c7c346b9848e127492383ad0e661cdc37d925b293a3b0c35c8f829d871ae417e8ec29f8305f40bf8fc12466526aa4ec66b18cd526e10b87390d723c4a7e0cfad01a605fc0bd82ad01913eb67d686a91c893eb61df83b529360ad4a498023293e527430386b70d521aec7e98e7b1f5a4ebc7cb80470f0211f47e0549f877e0ed4a4d82b10d52081c35b8fd2a93b1aa4784549b82fe05eca4cc0c901a504d60218134a90f5264a438e76a933090c1238f069d373a6c14482851e653a6e2b885670abe15b474582871d3552560bf817b0191524e1d683bf04ee05f40bf94931eb6399ca4b8ef104965252a4bc17d02fe48caa49d49302fa05fca4b8245048e39840df8020a92f0eb41df827702fa05fca4ac9a10041524e1d683bf04ee05f40bf8e77004206fc7838243134152463998788a91f122c10d548d808e019aa45c6b71ce5522673d86af1ccd521e1228e608f87141c3e1931ea90b1d4c32f8572a907070c0e082aea90347a40199446a8ff05340a88020a8fb16943a481710afa1f32a3dc31f0c3551e611a82b4a8ef104c2db8153034551d62d185a51b5951ce2098141033d51c62db8143034151be2db814303450e5e209814f033d095e30c93d508ae029c0ca425184ae0e5c128546d8b2e1ec43799462a8d70f9c040875683f307e45824ce78e8e1e7c67354698cb6126aa33c2cf01b5518e1f78768983b0afc429c693222d07e64298c1d03f2518aa09c59d2825511e2ce9446a8c7518c6c25465872a0b3ca2c5463835a37028e6c3cb057a4732674c3ab074e07d467454618c261a0ca2fc5f50dfd186e30d81e2a8971674a25545983ea085a2a8c55109e950f620c82b78e2616d43c442b3856e0ecc15953b5821642ea961c3e7287922962bc93b1114907e64298c1d258607e28e6c22504a5349e0c3808101a907e64298d8503f22e92673c30d0ebd07e60fc859128223712645c0af033507e60fc8c1d072a16b41fc85911a4e51642e685d30ac61e3c3d891cd19ce322c6da8dc30cde16143af88e523261ddc64987010e061a349da8d5d28bb1044167945b83e6216c1584ce78b22028467391bea8b3136c0b6945782164952693c5911a4e1ec48958dbe9a4f36fc8e68591289e44ac3c7816d0216322c6de8dc307f2160469393e5058623c4434842f06ce4d046ae5455828e05aa673c1070216339aa29c5b10f56514620c878aa89f16448db544d91f21ddaa25c109288d512605091e8a88f0fbc8c4544587de47a4260843ca88702840c75441859e033415a543f881e1ebc6ea54378b1e50daa1dc40b056150ae084816ca84713ac07653fb87261ecc21b51e58816479266fc7af07c6163c66f8768a7e30f8c3da84fea5930e4ca114abf8b5a101c3818abe9bab0f741c284369ba70afc112866f010e094a6ddd3fb11d536e63498c93880e16b43bc4c918b62173a644c2f30fe129e620787a9086d214e53c8c1d03f250ec4298c89174a06ac6e04c8987260f846708bab88160b4421a4853a85e1eb43d9878f07262eaca0f83e10322100c16c9343086a0ec44298c8f192632446468c890b4e15ec349866b0ef223dc8cb875927ca1b7c9f88c5c90a7507c34384032856107c0b982bf044a214c6e98dd51b7635842bd90f3205201b43ed885106da0f64964875e90a7089415f84030b5a1a4c6dc87790cda23dc95c91f50996214c4664bab880650bc3d687b30f1e0e4ca1f94410b5a1a4c15f82250ef223dc47d91f5106a0a4c14b81e5015e2eac16c821701a6071c040824c97570f641eb8baaa87b04240c64dd189a2478a6dccdd11b721e5c337943ca883323c0d58b4ca87f2eb40d58dd2a87b134495c543b94f250e616c91d4a833102ca0c47ff87ae43a437287ff11e25052a1bc7b523f150d62048434a77b16143af40b1844a02c26ddcc93283e19bc6dd52b9857e4ef28cac6db0aa92c3695c877a957f04ac3bd9195033529e660e81f914f250bc3c787b30f6e1eb455f4b0b8fe2209c1274abf87c22aac5868b0b161e0f642bd866d0b4e101c1c8875f11ca0b648c984350ef2102c3498abea8670e1c21b543189be457253ccc1d210e29e2a17c2d9257d29e653c81ab161550b638a8788a8571d243a38dd485f30be40c354298b1644aa2a6c4ad0a9a171aa13c0ef031950960f982b0a8470f8421b54218c36185c3b6541f814247baa0ec69f22f1506e26885c6a8330b448c75417844a0afc12954158ce216143b0541387de47e2a08c5b10f56173aa07c585114950361f78190a8030f2ca008863085e0e7c1ce8253061220ae41f882aa80347d441e9400a8171b946db540983c6186c3a05203872a05ac069816d01c6015405e9202a80f10bc1ce8308a80b03bc27a5403871205b2a00c25307460c229ffc7b124594ff6309927ea7f7221c27b53f98f8a17929fbc3fb0eed4d0e2049342a3ab)) (q (ReplayFast.packedGroup 6 0xd242f08e99099615c42af8081099205f40bf864b246648a402c84908693390401285e11c2605bc78394b51f9e12147108f2f008a1ab40338349074938862f08e9901020a7602b8005053a3882a5ac5e11d320204a5a8f2f0416015c0f654b5a96a52dea588e40a96b390402280250bc23a640bd80670faa1a8493981f9296705ec2458f931f7618cc851939308c607bc1968edd0a0a09f429c54b189063eea2f0c0af03730204093c4cb01a902d60dc87e70d4207bc0f580b50bc2049c00554af95f206a454b549580b25252a54c00d0191304e0d58c129c4305fc0bd8e1580ae0322635c58907b61d7a624cf5508fe3d22432c975141206b4521452f905a2192214c4291d0514367978edd1f263ddc7d4863308f24caa1b1c1ed2952385c02b8e2500aa3874286852f042638b419a8e151c520d8c7208247075a0efc13b83bb076a0d640608c49058210d4635452f83da52a470b80570a1a0d8c7208e1500b238c471280551c3a388410b81cf101a1a84851833f0e6239321b1c50d03da52a470b805900ae389402a8e29077e0ed42978e4505620a1c35883630e5a394a297c50d03da52a42978e16a95b4ab4091452f8c6a1964060869c8a1b07b4a548e1700ae3894714852f050e391413e8e3d00aa387402c850d0d6e3902286ce310a1a1964458869d0c7a3932297ce1700ae389471e80591c6218cc02a8e1d007e07bc41088730a1a4ddc71c450d9c6211ec71c43639c3a38947188567076a0eec2b68e4d06c614bc286833f199552ae91484bd04ed52a605780d2a94f142413254a58f6610e2a51c38102921c6c1ae54a18ae2159c2af856d1cda090c931549f9dd64964781549d8f4a1da2a49c389042d4c9e1d6855f264e085a0f6c1ed01b9487601280669fbf1bac3b44fa58dd61b7275dc067252214b275bc04526de14b2146c47300d907b60f68fa50912487406941ed851a3aec71e81ed1ce600947d28fd3077e05f41da817f1f1e524c15881c12466008401d8eb71f6e11f49078fdb0e4e1ac47ef5493851a3aec71e8fa51fa607b4739817f02f63edc23e84a301923a5275bceb71e06011c01283511fad3a2e7318f331e3e128c7454ebb81a60eb41df8ebb04e23e940bf83bf076a05ec064820705613aee75d8004a90f320c5a581ab17b551ee31592a49d77182c2af856d097a123c4618ebb08a14c9e39c87370ed1398601480251cc13e960028fa51ff94a2601c947aa41f011c944908e9f4b0eb41df949704e10a3600283bf02fa0eb40bf920f051a48cc1388ffc851b0a347d28e35090238e27d2c28d090e12147d2520f851a11cc0f69497264e11fc9ed864b241d4f6e3578f96a64f07b493fc6af1c8948761df83b502fe05ec064921d25dd48fe3eb80629ffb18547fe520fa41e086a437c0250fd3189495244a380e21fa2026c04d10dd0a360f6817d02fe128c70a92331c424f6c35792271c8a22ec0bf817d2466388430192df0d8238c41468e34894707b400283bf02fa0eb40bf923304e2128c867923e823300ec08c523f82fe05f49198e610c061abc96f86c11cf639b41468e6e8947128c0bf817d2466185435786c11e1201ac7fec4bd24fd128e25193da9e8b3d14320863d1e753d167fe86451e653b3e02384629d530c7c09046b98cb24a520f6c6b91eaa3d440f68f451c52121c03687d706c2489c45f817d02fe48cca438ef10042180c0e0864d0c4e3c6210cc1bf038208620f6c3951ea21ae47aa800502fa05ec754815702aa0cb41a5834f1e3207b4767948f03e2011471441ed9ece189c282817d02fe05eca498021037e3bc430181f1247e012c2ec8e8d264e07b2754c17d02fe3aa4a4e802103823c62a4ec6b903ca05f40bf92330435524e239848129233d349d3c615274d3aa67a886b91d513b3e2438e289d533d547678e290086121ca478023007a00ec7788ea926fe1f5c1b09227117e07441818f6329161cac7b3548f8c0600f4778548b8c461932a43c03d00763bc49358ea8a74f12f422a46b982fe05f435c80211ea2399c0df8ef1005a070435c8005290e11cca478f491c52011c9d387d500cd521e0e08f19037e3bc41d683bf04e217dc30583b50abe0eec34184570de63d8c3b487390e5a3d141ad83231ece0bfc19b89c8a74f070478c80530c6605f40bd86a124e64ddc2318ecf0a0a057c19690a29f831c2ca4886dc9f3717bc34446b9800a399c1df83ad007a09c47cd86b89f5b141c1324f9b9c52182c239844909163d249d5927f1ebd1ae6714803b0abe15b435c84bd248e3aee34386f30a051ae67a88f4d0906072a002d493000a3d6c7338e291ea23aec239847d090e1ae275dce29007a3bc425181ce8d733d549108f48839705ec0fc4005800a524c011803d0076521c7838e411d76072c35c8fba9c33010c03146b980da02dc23e8483090e3a647c98fa9275e3f3a0e5ce770fae489c93893db039618247e78f770e6e3fa2002c00529260eb41df82770d723852631c07101191ae601d8e19048e05e40c18b50800b0014a4580050d7239b491186bb1cdd1ae600294930d7211f473846b98046011c03387d7244e525c7308607290e49c473040059f5a524c00280dd0d72011c01186b7007a3c0c0e7845f88be205235cc28d0d6e3e3a146c63f091211b2002cfad2926008c7e08607274e20541b08f9b1d5e) (q (ReplayFast.packedGroup 6 0xdc2638705015a08f41368f0300521fa479581c11c4200847c7803f00ae016c0338e951db21f5c3ea922724e649c437388ab0c123f4c7ed8f451e451fa6014804500ce1f5c3ea92270d4249c42eb88b303de3a5413e80cd292a12423f3c3bf076a3a6406682ae8947128c01b80608947018400284c709463884030800502f205fc056826d0435128e03080050fce1fa40118029004e15c425184cb10dd128e002817902fe131c25180ad04da3a8c30a84590a023bfc4388f0d293e4a3446247e9989200dc3f4800502f205fc7c384c1019a02b4747823d04da010477b8067101e229a624c4cb000a21be24887048fcf00140bc817f1e92011c07080670fae0d8491388bf0fce131c056948f25bd1f9e002823d04da229c77840e182f205fc07044a3898e05e40bf84a3015a0334136806a8ae315c40bc85670abe15b40bf80b924c5128e0bc817f01723a1a070c02300523bc405cc4c704da02b2030c00503da00fc745806100ae015405c80e109461f9c7318f1f1d96009431280670faa49cc9bb8f268fcf07b403080570172001474580e109461f9c01294888fcf189c0f6803f00ce1f5435092570fce0a1c9528f488fcf189c9528f96894707b401f8f551ce63cac7e980251d7502e67458005017203866248f0709463e3a05cc061000a19640f6805500ae3a2c01f80e1017239b478f8ed3004a019c3ea86a124ae4bd413e81cb1f3d02e60f6803f1d16018402b8055000a1964070886f017203040e540e19f1e39cc7958ed9004a18cc45880671fb61f5407081ca817339cc72f8e631d0211fc45840619d1607b401f80051e5e01847c78f491d1e39b403884a327721f5435087e724b23c7c05c827d051214347cb47fd8ace0ed41dd856d0dba1d8c3c444a3890a3e1c2398e4080c307b401f80610c4a11fc954406183da00fc7aa8e731d2a009478380670faa1a840308ed900b63cac31988b280c300147aa8e951ce607b478384a31fa6196401f802500ce1f549398f2f0c2e3a2c09288ab00c23f6c32092950ffa09f438586a28efb19643be869a8ffb3c1c01f802500ce1f543f387fc9e5f3a2c0f6803f000a398462480670fae489c7978f5a9eef07d41574f5b9f1e3d24a5088a71ded3cbe73080051d1631243f481ed043607f402d803f1cc200147458c4900ce1f5493980191eaa3c0c7398e951db21e0425188ab0c123f4c7ed8f23a6023f5a624d29718923c1c7c784851f0e3ff49ed4f0788fe11f47db4edd9d0e1b9c7844e8b83da017c745821a9daf12249d34ec78c5a14b40f7828f1d193a2e0028e8b1d5312247204e998cb23a4631f869c9d1707b473bc05901ad0a767488ed71cde3c8c036802500e20a1414e4e41897a48a2709ce8b1e3121c630a8eff090e07042b8817d0ace157c2b6817f00763884010926300b61894763850926ee21c490f922f15261164436c4bd092114363209234869305f40bf85f70041072e31e869c82df11cc03340e184fa0d22002c0e108e600147d483bf02fa0eb40bc817f091e12247e78f931f763904312816f1cee12fc01b80ad019a034474c8f5b04e648cc03687d50d4249cc92c93771e5e016c76e416f800a3ea40708e411f76072c0b78f0702fe05f4919802509123e4c023848f1f9e1894239817b00d21f5435092731d9e4ddc2828edd00aa016c74c8f2f24b2428c7ad832d041e05b40ac41cb82de3c1c01e80051f520384720802509123e4c0238fbb091e3f3c239817d02f201a41b088bf118a3fa42808ea882df00147d480e11c8200942478fcf0c06122447a8f9281c303840e5850d1d3201640b7450d839603842868edd00ba05ba286c0e1001a00147d4850d1c8200a40128f071cee1874436450d8a1a038400680051f52384c8d8886d01a2187410d4e1381c200fc72080630faa4d140cc850d024a02bc0308f2f039639dc0698071016a0a3c7f2863f08d2141409b83351eee08547dd84871f9d14360e580e100be05be7c9816f1c810d2635081ee853b02d43ea40b7850a0cd405b929103d503860708fcf02f639040fc84871f7503860028fa924463e4c72080e1041608447978f070c6600a4952816f88fa3eea070c0051f5246c40f64005800a39dc01b83491d320a747838e1302de3904014804126563884797850d1eee52dc03387d70faa038491386a11f9e4eec9888fe90e523fba286ce412962001473b8037265638847978e4120b20d2474c8041053a3c1c0148e1302de019c070850ca65739047c9847920b20a747838029254a18943198fcf04163cba82cc3490996036a710c17d02fe070402f80208a1b08547e743a5a51e49c21a4c0051cee0e94720850d296205ec0fc848b069114360028e7702fa05fc7c9850d1e5e070402b80370041143614e8e4108f205ec0fc8f070052014c03387d50d4249cca5983498d823f3a14ec17d02fe48cca5b829d1e5e0d247c98e41267a41621d2c0cb1eb50d2602e80591c8200fc76e94b7053a3cbc1a48fcf0c4e4cac7bb820f0d823d6a1a4cedd1d323cbc1df83b50776122c10882131eb60abc7bb8359050a0cd4661429d9c820a740be817f08f23e4c02f9232853b525c01f805f1c823e4c1038fcf0c4a4aa2002c0810bc23a64002829d1e5d00161a48e410bc23a642658081074a3f3c28682110009143602281e500b20154109850c874b) (ReplayFast.packedGroup 6 0x195a116c1bb045907de16381f69c6b16b471a4e2d880238b2437c3e910dd2156029885499d30b3c6744e698b024f9253cc3e314f1399e31f93e29cc70f64a0a4e6187d63fca6e4c59724bd22ae2c78dc880a301444554e5f881a4762451c179114515c61f081908853185c2b84313862610a21b6c61906d939661f194369c9b1674a31446f80be11ba724c03d20d53916206946e83ef106434b81f723b938f62d985ce9c7346240c98073022938d620387769c6307cc9684e2d8b5245a2714c5b1082a1e2212bc4510b36095a712c09f2585387605093b49c2f1c541ae454fa3261de43ba854f067b0cf43f84e1387660e9c16a82729b9b14c48e3483b882220ea6e5c3fb0d260b048f14c498b72106c3c448e38aae158444fc6fb1b9521ce0a0841306b121be37a876690730f8c20693fa8ffb06940fc47e787ca1f9a3f4c3e50716074c3f3d29327d91df6389873e8ec7015c962462b8b36064a2ecc67f0879172e38892a28b83074c1c58220834f106c0d34571806a09b40f1450d896a130c2b944a38c261ae21cdd07703450e661cd8399113d1236014860311e910b6278830301f110a607286d68777011492b436d80764d521b1c63f0d310d2618181d0858b0034236429d897a1a1a144c6990e264bda0ccc4bd0d01035e02a80c880c306a46c9403f81ae036c03080d7076a0664a41803f06c600dc0be817f00410666030828900c238a471e927f033214340024199807e018406b8e171c7238a40028e25050a012c0cc8e3110aa2084439829d1c7a11ec471931f1c8a4c1c726429d80c20a268d8836283330d8c2608e290fce39143578e3d02fa05fc30584a30692008434081bf264d00fe0308363000a1fa40308363000a00340bf84c102f202b4136817b03f200fc7188e21091a086a01fc0d7077e0ed47bb800500c238a406b8e17051200fc71c819900b6389447188551c8a208432c887303964c7c726419988b638e42b3856d02f63874293850903322fca144c27d05120a14722850d1c49035e0308363019a018406b80591c6238e402a8e1d0a12015c71286330ace15b4293803f1c5200142af8e3508ea432c9c988b11c8a21d44398e4d0bb222fc31e8855115209f4716877d0e56172c7298e490b8223146e686551c79035e0308e3906c6159c2af80cd1c6a17342e180d681c30e3c10b40d782fa05e40bf817b006e48cc01081c106d902e6051868080cf014c4714061800a0184731806701723a1c76140b9817207b402c8e8b01ad02e603384730e0a0012033c00500c2398c74380b901c210a47c382c5000a018414e80670c7607043058659098e17ec315868080cf02e4214829d1cc6001403381c70ae1019e21480b91e3e0114070829d000a01843058ef70052019c3ea86a10a5a3e5c32c8635098e1a0431585fb1f0e398c00280610c1605e42b3817b098e11648da83bb1f1510a614e8061254e00121ddc5c306db24bc4a88981042e06a41c78a10853b398c07080b903da0db401f8f871c42017402c829c86db07b473b81ed0172038403080051cce0b163598f96817303847318061000a05f40bc8047058a00940138e870172398472c8e6f042639c4734806d0faa1f6c9398851263e3a0431b83bb02420bc43598e7b255a10a41b643bb80c202e416280251ce2011c03687d524e64c7c74086370fb6487c35080051cc63a1c73781ed01c213bc29e85410a12170472f8e8300aa016c9568e12817300140308e63058a3a1c014860b017201ac2638eff08b213bc2e1806d26061f6a05cc0051cc605e40bf80b8858b0b141dd8e6300c221bc103804700ce00140bc817f189208f43fe42c587760014030860b0cb20b142638680858b018431a80050cb20eec023860b077e0ed431580670fae1f543ec92270d4220e434e827d10aa0b1494a82ae858b09f40028e6301c20ab4736823d04da0b14775842d24e23cfc30487631e6d39b60bc817f0ffb131c056462b8c6a19642fc87fc877707b400280610c560eec02a80570032182c31a86590bf6011c03387d524e61a8434e869904fa215476588ab0e163cea1ddc6350cb20efc1da926f03da006430586350cb217ec1dd856d1cda1b743758207252e1a0a736c0190c163a32315c04700ce1f5493986a101c201847368e13254a175c3158e7b0f02081c76e4e6d83da015c4374e1388b6384c74d885490df4c944374e678032182c32c86350bf61a642b383b5077615b47e040e1800a398c7368f491ce601843058f5101c207b47338019004a4eac9078f5f1ece3a3632c8635267103860028e631cda3d24739804700c205e40bf80e1098e02b411e826d1de2019c90787d71ece489c93886090e523d8a745c0051cc60184743c48f274d39ce2398479292139b673180051cda3d442418ed71e9939b673680591d1a0ed47318e21077e0abc78c804500c218e40028e871cce4be47394e879cda0ed47318e21077e01641578f19008a018431c800501c201a43ea86a11d8e39ce91a8f5e9cdb018400292a703d9398e006803703d931263eb87d5244e49cc23085d70c5649c478448b3835e06b45364871835629da437d47b1e651ff61d6855f0d3252b43fe44a3801a07b401a817d0ace15b40bd923b042e0e54398837f02aa14a2030c00500c2128c3f4c4730e09128e03084a31eaa00140be817902fe))))) (q (q (q (ReplayFast.packedGroup 6 0x106c7f482b702b50d4e1a994ce84b331241f0923b083616e40d1834f23c64c3c46081790e9e533c1e2823b04b2063415b88ce8873103c21c467b8cf61d9e3788766a9a718440f1803902d953462da9450a99f03a436dc6db05dd43661e990d8a99b0e540b550d98b064362a65c17102e62d02a64c18d0dca03bc6db40a78b36041c0534e31827638c28d2d1a51c59531e1e783671cd253168dc927aa9874b8412854c1844a4ef29d3d1c710d53d6e09592ba8ff716dc7ad424d82e21fec12681868ef710043bd423f87a208fc17f82f3274d52fe04091e8a97b0f8c8c2430987920c22a5dc03904e152e6a488d3c814f029c0c754b7997a0d9c66654b5879e1d7a274c70d09d21492812d025204e11ec81146d98c861b626c0c3ff080e3602a59c22507a21eea99fc3e1267d1d861ea8760a963185c11045bb8b7615caa56d4472902047aa50d1970eb60bee8fa87bb05f6093a6f6c5490ebd10de1c88436993332646f6866f196532663358c988bb30fb42ec4fdf87da3f7aa4fc1d704e152761f683c490e70df443954978e264c22a4ac7150f19451e1fe91468e471c8c984549186ce35c2a47c2eb06b50c1e16e8306a91b0b1c0f9841123b92c362008b0d0689522628186f78dee1152176c75105da0f12a1ac39116e91dee2d4877a826f0dfc1ef82d3286904ce09b800702654e3677d8701271952161ea8e9aa90707541105307a60e29828c2c59523094f6e1d182db27b551eea3d8e00815307540548274a8f71a4c67c54638bce1a6a8ebc40d23ad50de1ef92b4a85b0ba41ae443987be10e2a0ac3f507f636029fdc37f06b519e62cc8678a6f71bcc39f46798cf21bc43b24fd3882a3f4a21ec599087a1da4339867926f54fe631c85faa7eb1bcc3b253738d1a1e9446042f58f4a3fa2126c2fd05ea4dcc12647fb87a21fea9f6c3910f660f8c91d53e58caa087a9f1c7ad0f114f761b38d809c630ba471842a7878a08ee153823aa77b0ff434985a923011fee3fa87fb0fe220b49de53db86b6079414953bd87460bcc12653b9838e088295dc4010e064aec71653ab859a10ea9d3c85d11e21d6a9c9c2e907891396175829b8dda139214cc29b10b50a5614c839f05294e3636f873ea7031bdc3768ec6a6cb183437f53618b1203cca0553558dee17ea916c3e924594d261e5824e9d8f1a5476353458c821a6299cc3cb04a54046192803906451bf61f486fd0b2a1db2255c4ab2022503a999c3dd17554cae4728efa88cb1194248532984821d6a993c05b05654c1e508879514c94c163e786c4a6074b843ad5301a5c2095297cc6170d051dee381877aa5731d4c99952ad8bde1a0a954d1931925053e0a7814b00413bfe3a88efea54f1664952c3e90dea5272918c593246108ee03c823a9e1b1bd43d28e4c914713ac2b941319b920f9c0bc859b270a228c0988f0d1d1d054e2098152822f1bec2cb8116a5471054a16529988260d6a94bc5a91bf1045e08b919ca52716143358760a52316a42658e8a895b217c256454f8c2e479a0f4c4051062153a0f3c1e903ce4fe2946c7ad1fd149fe31d920c852f10143498296a4df10340d2525f881a463a92bc1710d1545a631a91689e3f08bc78f523b881a10da917c6410d350b9e274870d0dde0b9a907c8c10e5e3b4a8f1c1a300aa06928e3c8e52367464c71651698c6e1e3283bc32f20ed443e1dc8270a21b23dc71650cb89da15ca187c30f078941de1fe833705164e32835c65504394166276948483c307843f34ffd85a646427f9d10f22161a948864fef88e619327f4c71518913f962d48d5e8e37029413841538e36054c1ae44a58b0a12943af4fdba5321ba27a6c5b908363d327ebc5b9118231240d181a50d1a1c0409280af23653f4e391878c9f9f0f341e58b5682231bec088832688cf1e9438a815d0ed103ee332825281ef051c233852a800703ec00180f69f83071478c4fbba32e4fd27dbc75304660f1237cc3e503c21be41914fa990be12aa2a7c54f0525208e09f88229f3f19b4112824e9f2f04e46924f9389c64b9a063d1970ebd031606380c49f1f1e3ca074f8b838e0c827c3c82d0ff53dde2dc91a89ecf167c2b94f638206044c0104f5f87ee0fe45fa4f5ba8fe068a7aac21d1ea34bcc0b54f4d91ae015c9824f498bce4d227a2c2330d393cee1dc83ab077e3c2279bc3b907560c8a062c0c500413cce07f80209e5f068c8e5815a8dbb0b8c79542e785ce1b72795c1f306b53c9e32a8740993319b464c4f2383a60c9a18ec71306393c7e16382729e330b940104f0d82060082784d1d326c20f12783c3f907ea303a781c3f707ea333277fc2e707893bde01b84589dd7006c0ad4edd9892072c4604ed983be09d2769c5b908361e32765c5810cda1d7a763c6970bf538e62cb8e389d8708cc9e04ebb8d2a4f02751c82d239937261f38dc89d3719ac9de41db83b6088274cc2e31cdd1c6638787190bf53a5642f882e9d1f0f9c8c44e8d83a60882745c4052571372e1ed936486a300bc1a845518f32372a216c02f085902de02280b68a8b15142a84e8188fa523273dc47d241d04c6007813084af186412b4d5f880a357a73bc40d0ba937362d18dcc9ce71804a4543498c120d22738c3e327f538660138e189cdf0f949f64e6d890e4e023a5c04527b90d1e07483468097012c99446578e96) (ReplayFast.packedGroup 6 0x402c80f90370056084403882ff0c1200b409981d1065a0cd440688111026405435087e30fda2154024924708aa13bc01d8003201d0126016849d097a413c1258c63096609f47298e57201a0124807803b08ae4b5c290819d0a71012627880038306000a015d01f0c66402c8218473042e40ac72093132452413c277849d097612cc12380df202a01248079335233a00ac18084e702660cb4025900d00aa05b40ad404b8096318c3f1881c801300ac12387e10fd603e4004808c826749a485140499ca6395c02492d681bf14244548335103e4bc4428921f02660dac0d6853a809340ac0718521084e012402a819d02be0cb493390a28093402c8158633235a4032003d1b108e6081c105807109fa001c01d84551d0e127402480292776204440a87e306c23abc014910320c6090ca4d4049a056402c82781cf048600b440882490fc60cb4631900d0bb61aa48284007809208b4003900f201600ac1a482491026037c9cc40078052001c9dd422da08644fc842804706a1037e1fa881311a21fb4406860903ca1c040038e511caa40ac807900b084613c421682430dd2002406f82df0bc640541a292f3108e09f411687ba800f20541b088130fda3a04840842d000e0d4227ed16f20a611f48a644b7a206438c75b914a850b0a1425b913f08f2454225bc47d090644e2142d043207a11d481b4071a036434423e90c080930bf417f908a808312dc23987310e521cb489991270ca6010401d803d20fe42f4816834908fa2054891836111ba386484a404188e640b4241847d224a448c9ef8ed7275e23749e79061225a41b484a90e1004a010403880630fae1f549138049039e0a1427e44b78e621cb4816872d0e62449c3c09095096e448c39491330ca6195443f93a5258e227225bc72d0e621ca43c0909509162b4c9db849d0086194c25b912527be3b5c9d79061225a41b4012807100ca1f5c3f0808d0496091c27ed0bd042243ea25bc72d0c6e1ca439886530f02122c56993b70996553c22b8f831f0a13f425b955125ad13f6329848b0e5a1ca4398878115a6115c31b93b72a9e13f42c98f831f0a488428695518a3a11a2910c6530c6e132497b9221092a1c3494f554f95a6115c2c99315a33a11a2569d133007600f4193816920fe42f41818ad290ff13bc2788457007641fa3c0c7310e5a1e04891848b11b91e0639887290e5a44cc8938653008e1e04870931509de13c483f803b08b2115c24e848f224a449c2e1887ea62b1cb439880470f024384aa79315112d553e3968731008e1e04aa790e08f031cc4394872d22661954105820721f642f430480290f0241848d88705224a1aec896554f8e621cb4893825f008e15042e191252362487483053a58a1214f2449c8930a2d4a6e319929a8bbf1ba42ef93a4aa9b1e446d0554b8836068aaa4d0bf0d39536e1f094daaa8f15842e747fb881a1feaaa2c7b11c99550e3da8768aa83162c8ce55218dea5482a9fc2c3085d54f61b3842ea97b1ecca5e535588321e1a95ec749044a4af46af4dbb9cd21b946dd5297880e066a740c0291d0119ee1f6867aa4770ffc9aa4e3186fa38c27cbc5a5252d3aee1f0923a9cef04047cb4e67846e3aea1dfc58b1c790d260178348875b0f7c73b433980ba399a01fc3bf007e19941d68276816b014c19c4049809202d2673c3cf19cd4606200918084f7015413d553b88023302176c17d05d9078630681e0aa730fec1fb83f519a154de9ea8320aa6b0f643ae5533835a24629a7c149269d54c69798740818f0f3c0634111871a0442a97c015001a02b29cec0ff273954b62d285a70b4631026c3cd872a5714c46c455298c8e17eaa93cd030a62342277bcc3f0a6230e2331c4c71ded08e611c8662aa4b218c21755238ad2156c281552187d21db2a8fc5351b4554761d883a70645545e0df9516aa3716743b652a187ba4a82a8ccf632311545e0e18272aa2b15e42bb8d8eaa27199401f539d89d64e72a84d50908a554463078456aa1f15ec2bb8da6a33310048cc8344aa1b2bec2988afc964f2c9c2988b2aaa1715f42bc8577176154261f38113006e0632a83c3e71f820c9419181bf1ec51fbe0df87eea26b06fc89a550588aa004c2fd5503813a0082a80c5ed0bee1a229cec2e527393e6e2f38f9aa9ff15ec2be8579176d453e2bd857d0aee2f1a799c0331e6544d60e08216a07302b406e4c13a26a453c23f9038916722cc6098b94916706b40d78b3890e322cc43888b3152153f630a84509def185477b54fb882a1c7ca4754f9879a0f2c1e78b58a9ef15ec2bc8c269e330f9c0bc91d31e320f12a49c1d3292518ae050862aa9eb15ec2bc85771bc953ce2d1850e9dd7005477554f18b2e3982a6ec3810c9e537200bc017001a04829aac5ab0256066a376c6ed26a920a6a0b88291abd4fd62ca93f4a9df0fdc2d687990e920b0c1e482251abe23dc47f91f5296621a49a482f3085d53b61d387888bab103c1ef85d4a7fb39349fe9412a9d7184c34254e9a40a05b299fc66f010e094212cc259267d539e6af91db1d3553968ed875ea8bf517c34054e385ba52caa70c14503fe0d7aa6fc60b0c261cf2a6ec1fb043d479e30591e6a9b7165c0c9485b86fe07cc42d883aa9b3016c906538387c24e0aa6bc3950e8510de1f0840f086d1c6e0ea871aa9ab0294083818ca99f)) (q (ReplayFast.packedGroup 6 0x3cc42ff88f4885b11fc992439b804a009c72e435986a2192c10f80511c4e07ac71d847b2676393c31e835886a307ac325821f06a238cc31f8359885a391a1a8c64b043e01440f5833506a23c847ca80450bfe1a947cc863d06b23e821a8c1eb0c3a1d4c2b783c30aca15740df86d90c7e0d447ff86a501110d460f5863f06a23f9c79a85ff008a0d6618c848709f90d4630e86a50d5a14747d5932327be208473c8361004a3ef40c2c487054101460f581851ede18e431f821f00a23dca0c2c1eb030a193c7b9418583d638bc78e80450c9611fc10f861f0e9e0cd47bd86a51efa4c5c45c86a1030a07ba028cf7d0d4a0cd47bd404f8736013c78e8ed100a23e0471782111ee60d4402287530ade0f0c2b2855d037e187436c8f6f221215940df855d0ea615bc1e1861d0db23dbc71782111ee60d4431384b71efe0d6413193171ef512de4628f7086b315940df855d0ea615bc1e1861d0db23dbc9448ead004e529c7b8435188fe0d647b74051809e38bc78e80451da20e6c1088f7325ea20843508361117201441a884871ee10d467398f7f25124dfc7564051873608440278f731c5e098c7bd835108fe01447b743518e020d44028c3630d4a3df2027c39b009e12dc02882111e5a0b5429040518736013c02883350bba1a9479845dd896e0114991882106c21a9447082f1066a39241308e790a73009403145219c920bc4470451d9e4a3c847548f3080a3013c1cd84b70c460cd428e8f311d9a3cd42ff85390c9a22e493980510a4114e623f852186c63c8219ac7530e9a0cd228ec045262220841b0806d090e11fc27e43638ea61d3c1b144fd9f1a3f0c273c63f03d512de1088e3f1c4e387c0f5842d1c8e18fc71988b108d311ec71d442d8ea61d343528e43066b098c97c404f87360844027833506b2393a19ac3351e7a0d6632181ea866b07ac3218fdd1dca4c84410836100da121c7e3404f83d60e6c108861f009e3cb47138ecd1e4211fc1ac83350fa90d6623f806c866b49cc9bb8f28809f0e6c108804f0c7a3f747278ee51f4211fc9989320809f187c027839b04220ef41db83590c9210b419a8e1f1db63b5423f910908d110b62b2856b0a4e187c9be86a11172207c428821109ce10b416384b689cf187c7c88f9909ce1aac97f8fa30e4e3e72273ce33090e3e32216c61f26fa1a8445c8211085a11a225bc36905e23922234ce1f1db63b8423f86ab25fe3ba43938ee2885b10b42399248885b15941db8469085a391c7ea847f00dd10b63a786931afa10b46b044699986332c216c50908473ee423f8e3a8737087c1b5c64f03d50d4678e8ed11ede22c47c042c590e24322144c7170a4909e635f86af2001091e36f86650eb1090e7b086ad1e9d08b63568f4b0c7e3d820f5c7530ea206fc30e85fa833b06743578e9c833b49cc35092591e6a1b9c790418387c6550a099d5470a0503e600a849a81bf0d2c1cd40b78f364fda046c3e1031901c631a8641043501be0d181f880970fa42c793fe8093103c9f140238b6610340d1400987ca46ec7db869c80071cb400180090092008c873404980920a1424193cf203d01268728023a79e0a12004c0030e5a0a14001872d00123ecc7e484831ca50026396872900060024038802308e6237402580410ca618dc04690d1037e4c4c91484ef00de0c040249084811b1cb43948003001201c4011847311ba012c02086530c6e0234241806b037e4c4c91484ef00de0c040249082811b00243968729000601c4011847311ba012c02086530c6e406c0df9313245213bc0378301201e0126234870d0a3a01242fd406f866a0da4425806f0d421772038d16f22c2120c829402380821cb4001847311ba012c19a865305fe1824011845709de0da4037c84d10964abc35085de8097426484d84832029012624a92d68047008c124400980061cb47e68fb50906395a001c4730ca618dc39691b100064ebc0248009076e0ebc3a883c10ea63a8414485fb2a0a40040df81c1097a09e478a8f4105723fe4125828f131900260248003275e11cc46e80410e521cb400490051dce3a7c9e78f3f1ca60cd401280b704923dac1088f12801311cc0018009000611cc31b82c48093000c8d8872d00924f3c82e4049a3621cb402084730006237482a8e830e5241a474283350012008c01e824920b5002600386530e5218dc22b8455097612cc96b9314800f147497b40038e5a1ca43298041000e46c40018049008a037c012936f00061cb48d880df0e52194c0208007009201140258009065a1c54851937d03d618b413e869f2295012e0128049008a13f4239931300e200ae22f93ba8013000c39691b101be009439486530082001c024802b097a12cc24e804509fa18dc227800900c61f5c3ed87e1244e21449dd80710422012c9d082f103c608f401f8c63011a01bc07c847d10aa22a47e6909b20de09f496b8055033a032207cc0451f4612dc96b878311e61c9434f852104fa425c19a81ea801313bc396872909fa010407c8025008a04cc23e8009229104ce012916b0013018c18080250fae489c9dd80710012084402540f9a10a11f484040dfa0ca11f4831404ba22211f4881402b89fa11cc22a9229004601c49dd881506c200aa024d0e708fa438a015c023008a018a001c72d0e5213f43298041000e46c423987312086) (q (ReplayFast.packedGroup 6 0x22c63c9940e86df0dbc9df42cd859a1fa2454c387266521fe20292bc90e30e3c5ba48558cda3a2a428c66f1d15211e7fc82451ed92086027806b048a3d3a3f5c3c10fd514b62968680903f14c42e3481d8f1e50ba40ac1e304410eee06183ba9027539464947ed8f5247b23f5c04f04e5140616485008fd30f8421a47e381864c3a3f0c7ad285d17762ee88c08f07103c3c147c38f5a42423c1c7ad25911e06a67954a8eb3106c15b470d87c6529236cc6f50f66393235fc701082605049df46b18c564f9c35842a785de0a9a358c685282506561f781948c5b0f7431646ab883651ba351c59b28851a2617184151c2d19261c9816c86170f3c185463387aa1ef4734462d85c60dbc19245f1881a50ca2f1c38b1e4502de2d280b68bbf49342e345dd8e5a3b4a29cce3d03f114b605586828a4310349e2451d870a4a82280c40b250913f62c885ce89cf042c37f44c7882e51ba25bc55723110f0e16a87e88777105c0d243a58b124784635436b8f9e1b0a1abc2d503a609d218bc5e70bde1a1218ac04700520e9214fc3d90cda15ec3af4279a3ee171a131c65928c61a020c1c58f03050986322874084bf17343dc422d9f323ffc2838fc2841f1a947cc41eb8ea61d3c14f922e80cf1a4c6e2404f80ce013c10182070ea61d440df861d252a06747cc8f910d5e3d2a0cec7530ea254a2033c067009e081c71f82031c561d4c3a786af268a391a033c04f040e019c1cd933d03d6187c023846080cf013c10187530ea2189423f861d252a17c43a9874d262e019c0ce86af1f5e06647f3419d8ea61d347ae81991e9d019e36086ad1ec101463a8874f0c8a0d5c392404f80ce013c1078f1b00a2067479081eb0c7e08b20cec067009e083c78d8051033a1b04792419d80ce013c028820f1e36389c794847f08b607ac30f803d037e097c01280271cca3a9c25f836d1e72231445c92731d9e423c9bb85051e7a3b3431e816104f6067212fc067009e01441078f1b1c4e3ca40f58e7b1e7a18f4116c6af1e69019e028806704be38cc2348067045a22e4350804f041e38ac12f8e3300a614b4723885504fa098431e8e4f24e64c7c71d42618ea61d3c351425f89ce019c723804f041e38ac3578050845b019c30e804f041e38ac02886270ea61d3411693171c861b0434084bd1c6d08b6033804f041e38ac02884730d821adc71b8e411c85019e028806708fe097c35088b910420d84027820f045a09849af8f6484c3013c107805104be20841b086a11172019c23f822d008a487435b8261118a39fc18a84291fd5098602892df0c023f12116c61d0ea21d3418b86ff04c6140439a86bf04c23f32033c25f0d4222e4410836100a2013c10780670459098673686bf1d8908b611681ea80cf132c033826106d5019e033826184c61cd413c40678c4e0eec033826109123d2a1ddcfef1c81098603384890d6e3e52033c61d07820ebc2ae856b26264f4c281827700cd08b613086c1045909867a78f890c7e1abc7d7425f808a0144027820f04be121c23f826084f31afc13c83631f450dae2ff86011fd63ec47548f9c84c33d4c29684fc84bf01440278213041e1d4c2b783c30aca15740df861d03d60984867825f0c7e1b647b08f691ce63d9439a86ab1ed9097e86781eb077609f47a5935f1eca1cac12f42638c3a1d443a683170dfe14047558e6d1ea5098602280510a5a098413186c11f5d0d4686282a0862b18743a9874d062e074c7f58e7f098e1a22131c31500a109860289259008a14b413088bf06c248741318315877609f43a7869e84c73a740668e7c84c3011429681eb0c3a014402782130ea615bc1e185650aba06fc130863d0db23e647e188c50e563fea130c6b7008a14b40f582630c7e0982131c1eb0c923aa47f3426183d60eec13e825f8e9e1a7c3244067862a3922028c04f04263cb471f820f0716019c76d825f1c9201441cd8f9084bf0e2c109820f1eae07ac72480511f2222c412f8fdc80cf013c1c582131c7e083c7ab81eb1c92019c12fc72f0c7a3f843588fd480cf3cb40288f911fba097c73a802500cd097e0288f910c3a00f402281bf04be4f4c25f8fb908e64f6427787c284bf3d5c7d38479219a3a5c02a80730042038c75c802700cf39ec7dc405183d63d5c31f8fd500a239d413686a91fa101460f5863f1faa3d5c1e083af010209dc75486b31f4d013e027805104c60d441b5821f1e5a019c7ee803d04c210b412f8eb884c33f74991882106c2011413085391ce910b6944874084bf22dc4708fd905e2186a033c5650c3a06fc2ae87530ade0f0c36c8f91073607ac31e8fd50aca18740df855d0ea615bc1e186d91f22097c0338e9700aa07ac30f80e3246601cc9d48e7484bf011475c825f26fd0e6e23e8fb886b34c8c410836105410d46131836b1c7d0cd63a9875127f1098e028864b043e0d441ac839b04c610b42ff8601066a3faa216c02511e90e6e1cd85010a39098e325821f04c607ac3a685ff0c0239fc7f58261098e3e6a131c0510c96087c1a883590736098c23f92ca84c711fc7948263004a399413092891e72433c4624263896e23d4131860125123ce21cdc39b1d4e009c19a84b6873711fc02381eb0736491423f80271d6a3acc99d8ec10c7a1ab475e439b885a03441cd451d88b6187401e864b08b24c4c26c8490896f) (ReplayFast.packedGroup 6 0x15bc2b2855d0ad6183c034926326761cb47884069809e3bb477a83b7077a1cb419a835b1e220cdc4f340458056090c0c48063041600a412f829d0e5a06740228f8105423cf2022c02904ca1cb40ce8639009e0ef41d78323008a01a417f88e0833b3dfc79c8359200501a679c82ff139a183c19a404580523dfc78e8045033a1f5c034419d8c121d4c3a8874d244e49c411e860f033a17ec7bd866d1441099601482651ee23f147c693bb008e4a3a132c029054a3dbc78e82650a0e1cb47c042a580520a947ce8f2105434eec40782a0854b00a40238e810fae1f54913927327764c7c3969002853b00ac399818884bf00ac121818900c6082c12f873300520a747b88fc51f1a4eec023845e853b00a423e8f9d1ede3c849dd804508bd097e01586530ea218e43a98e84848700ac3a880630ea644d40cc41ef809e07bc77a8f0f06023a920f7cebf05fe0c0c756419d8c161a0a0ccc64f26b501be0278f1105fa3b02015c04f00c6062410e8565076e07bc0378e3f03de06640e0819d1ee63b6c021804f1e0a00a430c802b1fb107be0e081ef11ba067430c874083df013c7828e3f00523dcc7c88047033201a43eb87d5244e49cc9dd8fd91f721c9c98f8fdc83333e441cd8e3e816b008403987fc80c706241a78243016a38fc0278f050e9a1d3c01481991eae10cc3dc8fb90e5e16f47ee822d1f220d8c7ea862904123cb402280630faa1a840f7828f019e3a5a116c04708fa4b620ccc60d0e5e3f749858f911f72013c78280291cf502d605a8199069e18320ccc189009e1cbc98581991c46393c71986030c46097c96f8e3b1172141c939927483334c2c0cc81890e5e08b42b2856b072a1494584422d876e1594037834b0ffa176c05a81890e5e1abc116425f88d238ca0ccc48708fe3e3205ac34f031202d40cc8f1b1c561cbc12f8f691ea6121ca4588b924e6423c9858f4a8333013c0f2821a816b062412182a504be1cd41a880b50332121c23f80291f1a0d8c7e1829d0e96033c749429d8e9a206c91392710d4a08f414e8fbc83331d4c3a68e3b08f638cc1b18e470d4a390c30a8198816b189c2b283b70e9e193445d88bf244e0d8424687fd00de07e402a8e4b0692386c0718161016a38cc1b192ef1c8e17cc033803b01891236022917c86a30624219874d0e9e090c3dc85bd0e5e0a9412f8351091a0824794448d890e082471343518aca0edc3fe806f041201547948f3d1c4e1234a458f21117a487c23585050a7d0a960278ef31e020a9402784871c450a962b283b7019e1ff212fc735054908a611486691bda1fc2121c189069e090c12f4315a966218a12fc25f06a10a9602786030c023c3a121c315069e090c0f58565076e3d5c7a782a50ffa121471542a58aca0edc15285db0c0e0d2c0374243862a0d3c32082431ead19060c4825f8aca15743a6874f0866097a303cf571e9e11dc7a54315869e013c37387c10c820c54869806a862b0c5436086b71f550c567d38fd11c7e3e4430384790629190615d86410ea61d3441047c1857619043a9874d0f82208630a86828f830aec3e086bb0d823f42373c34f0dcd1f064108faa8dcf4c2c3064641809e0f041d782710e0a1faa306c2bb06a3013c10d434f8e7206221a6cdfd0d2633da033c06719c106261a88fa303123f3423e8e56831306247f083511f4618341a687312012141c7e6434d83123f841a88fa30c1a013c78a820d1e82395c94d802910ea1f7c150418986a23e8c0278f150c063f3423d8189201207c6283845c8313062480083511f463f34306847b0c4a013c78a86030e56193480388bb1172489c939834926ee1b9c7628ee91d420584071834f00aa056c2828ecf1cad06261a88fa31f9a11ec312860d0ea21d3c0c48f410c8207c41a6872b0e4a395c80385051d9e4c3446241f18ea21d4c1a88fa31f9a06247a092950c96186439d418988f6013c78a860300a60624804948b261a4c7a0c4c053009e3c5423d86250c0606240f888b9065a49cc74143519f9a211c31c8fe11d3e1f0442386470c723d041a88e56908f1f048048e9d1fc2013c78a86031d4e522c45d92270c1a395c01488a706a23d040e0819d041218544234351809e3c548048fe10c06522c01483509d4f3a747f08e9f890e395a74ec7530ea2183c742d29f08d91f067428fe10c861f043a987510c1e4a7a742ce571f9a2374774804f1e2a00a4243804300d20d8445f860303124c2c7a0460d809e3c543068fe11cae3a14985848d1f453a163068637809e0872306c6370e7e18dc8048e571f9a013c78a80290ea61d443068e850bf60cd431d8fa31f5a3d02742c6372012395c7c2804f1e2a07047a088e105fa4f5476246379f0a013c78a87530ea20ebc1de86370ca61ca400185fb200e0c8c17f89cc9d0718f43a8874f0e4a1414231847b00063f8273fc0e723960e9c8c44e7d84ee09cc03992189cf30ee41d583209ca33944a438b571ceb06a45f14e738126540a732c09924213976a868afe9cab185c35c4061916630940308bb49ca719bc5ab4e519ca206ac0d68b4a9ca32cd40d78bda9c6f2a240d58a6e9ac308bc6b04e1f818651ca70bc22f05960ad26b0c4172099330e26985df1abd318e2db83ba96eb16c43c24ad387b6061a169c2d323ad0dbe204836e91eb16946af48d187be479245bc09f04e1)))) (q (q (ReplayFast.packedGroup 6 0x1ebc4d48a6513ee26fc4ed89512996294c517874905ba08941e8868b8d1643a23d7c6df0f663934009801d08620e9c3b48599015a007ca5e812108161024207840d07e61ebc3e089e313fe26244e28a3712ae29641e882dd02e60894874808701e61fd472d87f08f831f044b181ab12811f063a483d10f8225c44bc896712be24e487482dd044a495a3e0c1ab2766240a3d7c431081a256c0d5893c8f030e0c10c4757935a1e744d4474b8cda19bc51947218cda27ea218d2bf256a10c489a471d81860aba070c1c1037e038237dc4dd25811b9e0e08019003e07140ab929902b50e7e47688f1105a21a499c839f085d1a868c5927a8cd31eac334416782ce248a33ac90b126224442f68013003e17e437f811f124e1a8c372891f2a0219c48c144c18bee17cc26046698032007c2d9878089831e2426087848c9b19343cf8a488c9b28543c88a188c83163496946398bee17b405583eb0d02545a31bc6930cda445a314c1c1038a48aa2b7c9530cda24f20b3c39502ce44d416c8a0882cf15bc0b3460d872a05b20b3c167149115be306879f12ea42fc9b581670c521eaca9c85b302f60f3c2fb801d0c3e15bc2c591b509b6137424d80010ae6138c4e88637085e21844319193232e3a6c4f58a371c5a28aa31bc36713dd15be85f85f70be61a6c9b59539079e107c2f685f90dfe18dc21783650c720d9c2b789b513e644d434986e505aa1a0c4ca866d22f518e61b290bf0026007c4f189b3226a05ac0b682d5028604844c889d7215619b4948463790c6465c51d8e6913a118a62f680130ba60e6c26e84548c471f8c34e88c08c1b18344e881a90c4629340d486230c520d946719135059e26840b9866d29de26ea314c36502e625044ab9135059e0b5449f893d0cda53ba311c7ab03de09844a08367128518363cf81a907f2187c1e7842f10c6465c74d89d10c66183230fc2bb0c330e5489a460d929a28ec70e8a248c0f162ca0845fd8f561d622e8c37f1e4d130620c869c82cf1ec42c7816707de504c2e9819309821ec4a0985f70bda4f9c3424167924617440b393f10bf9059e3d8858f225638f4a08839502cd17f650481a9129917463d8858f1c7a25d22b7ca1906ce27fa0b3c5f30026006400f85f902be1c940b3937b024115ae0a493528a7b1ec49e145078b6a525a281c91106ce2462246c013003e07140df832306421bec08d446982f21d341f791d288bf19b44ef445d8cda24c2219c1d5042d108e2688b10877b48a4088434f802a00341a7439b8b6606621b1c4170186067a1acc7110d2e4d521a8c2bd24f50d3e2d98823017e06821a4c0bb20e10c061f085910eae0c048c442cd87220b3219ac7210e3a17ea180c0230486397a150c22f05410a961178e1705960a8615791d11caa09c214ec5b10f5e103c3c441198232140a132c59d282639340fd94ea83e316c42c7878903e21e2a130c5911921097e2d8869e848701cc0199070847b0694107c3a70325082e2c785b307de46243ab948123b2068c039907083f70fb47ef867b23f219d42fd41f18c7a47e432c812283df1c5471441eb80b211aa0e7c74f0836472a0cec4e10b4614420ccc58d09b6174205ac13b028a39ca03bc0370cc6116430c876c80df196c03b849a80d311b42f7849a80c716d4389878480a31384017c5811b7500ae31582c480030664985820b033a06640e0802b0c96018c02787530ade1d442b2855d0ad600049318625005e014417880690c8a17ec2fe92df117249cc7678e2280d315ac2b7804f0aca1574931802f0ea21d343a086190dfe13bc99b853c80a3066410580010ad615bc02785650aba498c01780630056067432583af077a014438085251a5254dc3a040518332082c000856b0ade013c2b2855d24c600bc015819d03821d4c3a88f110c8a17ec2fe845c805f013c28285070a123c440288ec88003018c0158199033a070402787530ea20ebc2b2874f077a15ac30180010c324f542fd83210c3e191432685251176489c0348d2f1a5207440fd802f1a261c0c76040698056180c0318199033a1d443a981c1000218642fd93d50c8a082c03481f11ede0bf4758406980de3e02000c02b00c606640e0864b0ea61d44000861504c217ea000c0630056180c0cc820b033a192c0348f7b1f2a3fac31292df05fe22ec45c922724e61d040e8937700023b7c231850500a101a6031802b0c060664105819d038215941db81eb00d207bc31292df007622ec45c88bf244e49cc1b081cf26ee083c7358ed100b6038c05a420f85fe3a0472541eb809e0ef41d78063064600ac3018199033a08f40e68c5d244e1fac45d81eb25be083a11ec19d0e9a19b4696420b833a00ac031804f1e023dc4301820b1f1a4b7c45d922724d63ad49ea8fc5277600a471d420ba61606620cec02b03320674985864b08463e320cec48708f64c2c71941998056192c0318636831312f446140699f3a0bfc7b74045808a19b43358c5e808b34d43378c66805700ac0c4824300c6011410580690e66392a034ce27009e388c71787530ea20ebc1db83bd0dbe0bfc19180690e5a393a034c701066e0d6c4e48198808b00ac121818900c6082c02780451e0201a40278eed1dea0f041db83bd090611f40358ef9275e0d8c307872d066a3a2415c8f0b06b63c441478337136901a60278eed1dea) (ReplayFast.packedGroup 6 0x1042d8894d0032007c3d592a3050e057c08d821900821eac2d88167037e04442f680130332116208dc167003e00643d585b12546057c08d8303871a05aa08dc3a702ce1eac2d88013003e07140df848d06061cac194909d02350c0e3d585b109810a1e02085f30f5623042fb95488483544ca8b422986e21b72020c229126209043ca83fb02ce01041b28229091a0f941d3894d0432242c22e892b0dce31ac2d4870120cd090649a8229949a25340208a4906ca059c1e683fb0f2a06a41208229050e23da120c94d00820d9452481a904821e540b383cd217e0a1c47b8a3f1fca26ea143c589038a06fc3fb91970eba31ac36f8665064e0c8c07783e5030e0204141874b1d362672141c4db0c8109063ca836502ce07040e281bf12fa16a4120835b0c5254744af86df250e18da120c3650032007c0af816a845317cc2fc87010e4a1ddc9b585a912f901060b3894d0bee17cc2fc8923071a06a40208a5d14d226149b590bf0e4a27ec4e1869b0e061a4c8974041929a248c0d48167071a0f3411483fb0f2a0904020936b12b6187c3de886a808325340b38923071a06a411483fb0f2a0104120c589079a070c0e281bf07ca0c8c19086df01de1d7418588ef05761f44945827080831e541fd83cd0082187c217404190c2218c8c9919718d60104716886b134d08a62c48167071a0f340e281bf13124dac85f9539138a1e7c160927b0616218c36f9197064621ac1f289ae843306a448385b30345079e2d98dc680831c844ca401d8c320074020816702e907363998735043105d648181af125d010600e838b043201042fb85ed091a0fa434183c7074e0bc40e08013003e06fc11487330e5a0c9c91c811b03ce13bc0ba90f721e610bc7a190a721b63d1c87c860910c21b3437488d30f8e07343908241067905d62fb85ed0d0607040ba808921ba0cdc48a42298bee17b424683e90d0644740bac45d121501062fb848d074e03842f981c103860a0c38e82b10d320b1421387ab0b6201043c4401d8026006400e817507160f9c10c95070c561ccc37a82872a02109c114912c850f540488e82298e96242a0f3c3f507ee1ebc38e89b482eb0a1c2cb87d502ce1e040da893102ea24420dac5f70bda0fbc3b6862b0d0905d63aa817501c217dc2f681bf0d06242c22e845f086105d61b2837f0e8e07040da81bf122a242c480892f07ea0b740d6857b120e1c7448782bd044a49ec185886110c61b8c37087f1232e05d40bb8f171dde08a40e481e6850f059c00f94ad050e0d941bf893112222454485892f124e0fd40d68633120e0af438e890e850f007ca568013023e1f5435186750bee17b410c868301c2059c0df872d0f721f5c143845f21e643dc83d90a7060601123ebc1c1038a10549fd47d5a26a1cdc0e081bf04351f0609285108f5f0fe41fa89668e3b07040e184170e391e061e483cb13211d5e2d287788adf1d24112869303d1140e3d0879b14d106562ce819488bf2464161890a8863446485882ff21e50a1e2818914850709144c682c3136d091615f82c1133103860e281bf08620e9c07083870646431c3c040e185061d54218840b0812103c2fb85f30bda03844ca89ff136a1a6c390868318390386143856f02e60a0c3aa82450862102c204840f07e6059c3d785ad01c20afc4c8875713520f546af857b246d0386218840b01c2243a143c56f02e60a0c12284310816102420783f30bee17cc0b383910d36086432586550f5e117c4c689bf137215ec3c982868f5f29944f189af0f3a1ff222fc5f70bda1d54341816702e616b43e087af08be214a3d7c2dd0f5d1f0610c87570d264484399911e8f5f1d1ca5988f70c6f1e446af456f85060914218840b081e10344ad898912be0afc0b38391130208642bd87930c9619544b6828789a619b45d1428388621034141898510e2241a141c28301c210c42078934850710c42058287138621c41414287850e1d240b9843108120fcc2b7863727661ecc4d694e313f518de0b9891529c6242a2b7c9df0f66203a143c5ad11ee20746af42458862102c204840f081a1ebc3ea8245135a29a44ef898513f6270c2d283d102e60b7449887c127650916218840f0ade09149d98934848b15bc218824527660a0e205890e848b1f543c986370b4e15bc2bd8431081210341f98019003e1f5c3bb8c9310364ecc0aa891507aa070416e824521be0cfc849424582e61d1c0e081bf050e0a0c852885d11e2242c122875e903715bc40747d78c6e15bc3eb880fa76624423ebc747086210243eb93b312291f5e47b817308620fcc16e94b32766242a31bc431081a25d22b7c7af0862102c207840d0bee17cc2f692b30d0615bc4ad898912be0afc31b456f88621e3c3ea857b0f5e102c20785a70fae26bc4c8898d07aa357c47b91970ebe3a6c4ce941f035615ba3ebc5f70bda1ebc34185f308624acc3ea840b081e1f5c4f189b308be30723ebc1730f1e10c42058409081e0fcc3eb87fd87b21d1c4ff89c505ba0a7c112927c8faf17dc2f686830be610c4959840b08121f5c3908c1d13691f5e2d3817308621e3c20589bb05ba0f6443f47d58f5e059c218840b0812103c20689a914ca26044fb89bf13b629840b985ad05ba0f54a1787c18f1e21fa3d7c1670dbe10c42058409081e10341f983a70f6652f43b48e4d0b32)) (q (ReplayFast.packedGroup 6 0x133c50f47fb88821fea450c1a9129d0d5e33283568df722842d984d709ba4ac446288f50df6110c22085750b22163c52785a9144e253c525866b02e2339a47ac4dd0982156452085d3124a23860a192e90e5e05aa46ec3cf0b0a19ac3cf91e11d352286450897691b71f9c448851091a7503c33888cb91da21ec25748c589ba4702461c7b5117b163c71e43a58882292c5278a2712ee1e443358301074a253a01fc2cb007d228645387b111410986130894e8a2f110c21f87030a2d228645086fb8df6282a45dc747088611042c2885910ee19ac25748b794161b7452048a19142229e26e85d289af163426b48a18f56219449281a9149605cc2218441129e338c4d1866d19ce16142c08a271c3a28f2439c0ef02d921962d68a4e904716242c2894a903719ac63547fb8cd60e923f7d19f11410ae636f8182853307cc1bf841110b60a6415c446787d21bd423347e78882110c3e647818822516a392c6c91196324a390c567265a01fa38ec0fd0acd1bbe163883a83c3193c0e9918d03c21f9c11986ef01711c6625e94fc8ddb0f2ca9f46d38b4a169c61d4669828251cc0b180bb017e070a326c1791cfe15ca31cc6650f1e504a30fc2dd2815186620c82cb23b90c5e9f39449062e504a159c0c305650dae1b588ec8bf71eac5ba45f99136236a2fbc48500d917ce7ed81d08bdb184c32d80b88027004c376403f802600fa19ac01306690d2600983488487004c121434f80260d3a05ac013016907ee00981fa84cb004c13241f1802607c2180c0130601172e0098e7c8acf004c7324503802639ca273c01320e1123600987fa88d3004c390445f802653a222ec0131e6510f60098f62829f004c0a743718026208a1adc01308790a0e0098ec684f7004c9c04131802604c2062c013018909160098e388433004c2e541cd80261c620e2c01328fd070e0099204822b004c08a41bf802634aa0b3c0130f01048e009827a8237004c36940e18026048a05cc0130bf50086009802080833874050801f95260a0a00ec18d031e0e9c00cc5570345004e08d81c3008206fc311801d01c2004c05c801906e216f408d850302cd00662de80b90f72046c30c871d0bee17cc00c801f263a08640ad869d03831c4c7694175880a468200ec0e10082007408d81c1037e187c10b401d8172284405c811b0c72206c00e40e181c20102009c5ed002607140ba84dd09b611520bac04102ea07142c88d8a838b071402080b906b5071608d861882eb046c020863901c202e43268167803a186448c411189b20372070c11b039a11a205cc11b0c720382020c11b00820714070845c8083046c02080b90c32044205cc11b0171010608d8041017303841ef80b88083046c38e8041136e18640ba866902ce079c30f848d07ca193412288a710e5010608d841f09ce010422f44e7883e046c22e435b916e2604a99892e86530f9c315411b85b2046c50441b587de1b8208dc9230652248c08d88650bee17cc1b887e30d3a3b4c39687ee8237248c504811b129a06bc1948a4282370ca45218329035a25d41ca87ef036a1ee41ad811b0be617e40b5873f02861c921adc5ed0bf205b4a1584e6836b0d6c39981b486530ca40b3944f00810a5e1128296876b0ed42b3878a9037206c508879f14c10d6e1f7835a917320b447694b48fdf0e543f748b7aa66241a453c999128a021c5024873936e266450a8a05044a0f6433892e3281d214e1ec940f0ce24d8a423d00b0496413a410c66d2335206e3d1879d1429140e2819306891b12340b3480f8af64ec473447fd91d623c441f8869280d140e2818a190f262852376c6ed0b2e04548ce47eb8c2604848f4945e896f122c9ea42ff896e068a155c5f50d0900a630480291d020bfc15547458e1e0bac1ae44ab8ce212aa001c73f00061d123ebc3ef2a35083e0d0819f0aae083a152c011001a056a0ffc2d51b9d00fe208822f055e07fc3a683ed007e34ac0be9392807f0fb43a68411045e00fc91e82a48e4716d43914639838a18e20cec5310339073e2dc81ce859b102c16645f187ba17c2391c1490e451b9e15f86e68fab1e5c47a456b870215aa105c46904151a261ba8688897316b494b43c187660f020f7c7ab03dd01be25c806e8f8f0ebc3f547bd8cee3b0a3d7c04f1de50a7e3ce829e8f4f0ff47eb42fb87a20bea11fc24b047d09361eb824c851f0a3c83b4795a3c63cba1cec39d27b507a63a481e88f030b3c901476d82e653ba3a5c3d129811cae2d491808e430f9ca8c46e98c1652c2373c3d91f3d1b8e6e4950883c3182c0f043c187823cea19ac5b5066a1e22370c7a523091b7620787ad056d0d2698d8349261d1ac6174813b25a107c63d381f084830fb433f9394838b0fb412081c3038a073434dc74d293919d62c280c710c518a620c83c48c470fac45b40b98bee17b40e181bf04e202e4a8b461f8716059a260c4dd2561073621881cd08bb0ca422f41cd88ba0e9c2fb85ed0b3a4f9c3158685039a1db222fc61902e9044648c8111120511761d3861906520d6c218817582ea24620dac59d27ce06d2218c7b3285d0dc62fb85f30c450d6e2fb85ed0d610c261b382dd06110cf637a88848653012c0b343218b1e4ac2143c7931c59086638a87d6823707040e288728083248c4a681a912ea059c1c691eb008104460d489068083) (q (ReplayFast.packedGroup 6 0xc22184410e8e13fc8db92c31c4a15d404088590f9a236c43b88e50e020494095836f0f8206b44d5851514611f06220899b0a2a281a1b7c36f212227b47c7899689ff1d543a385ab02e6110c220886529ea1fbc42c88db07c2220c472812b09fe13d43e080ef139e063404088ba89ff0f844ea87fb07aa27d427f878f1d3521960018a550f8227722c1c9250b363874a0f80a1236e064c8f486a3014e0ea41d380fd053a060c07788650b0625ac3d08878853b064c1d388dd033e08f409f829d06e1237605f88dc91eb51cc1cb88dd8176008243cc44312f600bc4b245838b4603bc221843f130e295c50b83490aee13d4535858311061d241d0888f0e021c0c28889fd024a0e041ae48658b461fbc411c1ad142d1fbe0b981ad141a1f044e547e78b0224423e0c747088611042c086e50fdd095e22184410aee095a37dc371263918b61cb84130b2e067c0d2814b0ac6159c39082b8872f02fc1cb43a18b46110c21f94f30f9a1f2c1d0944c8b071e843cd8a6a8a73032c57a451794ae1e4c52d45158ce212ba254ca391c5a27b21d2c261261d0ae608a90ba853b158c3904261817e249a03bc3ef0b3a01dc0ca803b06da116430a87d68033103400c92fc841717c412c418380062912011d31d23d2511c121930e8007060c527800312560982001c3a50306008c105829d126e208c0c1802304160a742d582b90256280420481250006160c0b8892b06f213fc9f883a914d623741ae42b98006160c0b88823088610fc28888db11221d1c1008a6b057213ca14ec5ab0006160c0b88823088610fc66f829d0e02143c3e688910e8e080449984f5287e03cc4f0420b832e000c37d88f4804724ac41186fb004625bc72f85d312622472011c0030a6625dc0c18a4f1046000c21f8023024a160c221829d0e021454448820109ea03cc492943f13a5060e411800308861d241d285a9030605c42c1820b110612a428b8533125e1f3427a84f3024a1c0c07780f30dbe008c4b4862d12c9145e2d487490fce224441186fb12de008c092851713d24dac48e44a98df6065c0fc8183074a16a43a480030b0605c410588830302208c2218533125e1f3427a812502561c0407789050726058a0c1c94f0306507c411418392720e942d4892b1246208c00186fb030612a429c8a1d129614cc2c88301126a248229cc939074a16a441180030df6110c29c817310ca21dc43c888f110e1f042c8830125fa25bc077853309e91f0641180030df6110c21f8949127614cc3e0802290cb248c22088198cd6129a29cc3a50b521d2449188648953208c2208a3512aa20641808081130e12a40b9820b10ed060e1d2892b1246000c37d858f030614cc29c41839046060c36f8e590cca16a40018443087e110427988831112223c105887b0a2205cc2538125004625ca49cc0030b0215fc49588231496289c4a794452581248e41187b7124524d64118003088610fc97e83e101de13fc27a8883111e082c28781730e0625a2491c4cb0ba524164118003120a245c079836f122523763a387010f99082e22184410e9216a442c400391ba082c0018a1b0c0e283246ec003147a293c2d8915a8f9b110c21f88dc8007208c49280030ae228f2001c003129d0e961d28a4080070e9441180030b4216a48ad8a50800724944118393126a28f43db87490df652f449c8003080e292c0b88749088611042c487cd10ae23dc477938d0eed000e0b88443088225bc4c380030b121b7c49149398f22292a49ac8231cbe24949608931819e4752497c7490b52236a432c4430882161449a48238416282a3fdca290ae224821d2c5af074a16442e787b70b5e0e942c885cd0996173c3c7892f0416281c671899b0cde1ed43d88a168f6b11042c291e1281d0e961058a0b0b5e24bc1d288230dba28e44ac87fb0f6a29aa3fdc1710df6288c267844308821d1c33587fb07b6129c3c7887710f650a442c88ed14b62194949898b0dca17c44f243a58b5e24bc411820b1262282c3b78749125e16bc37d84430882289c50f84cf1272129c43b88590b5a0e943dac58f0f6a173a49cc6650cd6396452549358cd6446a498c171129d208e2ba85cf0416208c3da89470b0e281a411c82312aa161c51a492f8b5e16342e7892b84161edc50548db888610fc46d492781760454351492390b24caa48cc44f0041082e10586fb124a24645138041814e010248cc20b12321634513491992324ac44a781a912ed247e315891107ce2762063c5810cda031c47b49198416136c5134915800215ca488c4431cd2240637292828e2f4ba4293871725dd23d629981f891bb1f9c9c548bda63a1e54775925084af4e8c27a420b92022284525820b07de1beca3682572a89228622088dc8417228445e894f11ea47a404089770416105c209841b0df6338c4888a23138e26c4267866f0796505c7d4882e92231e644de89f113460b0411286930cde0f2ca0b890b83d2209a47ac8f51495241e34687ab118123d637d84410cd61e7c2c283cf1d3623b443d88f5094d22f64bb88bd0b0e05c448588ab0b661bec527892523520d3c4f88907148251c40a180bb24a6243e0b2803b0041241e3a484430882241a485c8bd12021fec52548bd8f3e22f44558a4a920f16a49128e2c917b1e3c3cc879f131622f453549038b1e173a480c6fb11eb) (ReplayFast.packedGroup 6 0x15c40c883c70eba1b7c7c987cd140e283c222853514051f3604b84ef073206b43dace1d0f99025e1cc85c5012e06b433193850f8239a43da89e48f830a744bd47b58a6239a44ec86ab12c9198e51c897314521aac2988a2c8733170c2e285bf0af60e621a4c41b069112be94084f8812f12bc04b86ab0cc6169c36e896a8cc71aac2da857b0e8e110c22086dd141a281c4b5859b01564e140b9899b1396216438983d90dca220c47284f90eba03bc3c794ed2311025e2578a391436166c05391ef25fa025c07e83930a2b515401044af8a2a1e0c52f853114b5129e00e84af1482129c49285310f2616942bd85c30f6a1f0433147cd945225cc1b7c191276a0ea41d38099011e0dba3e0c517144d1ed63fd83998cd60e62331ca0d140e481c024899a894f290429a8531283e028433184a7035a28349da891a8cc70a74494844512390a7635180a10b360a72253c663276a242214ec0a701fa0a721ccc4430882129c43d88ed07321d7a331c97f0a6225ea28aca0f0a622832257c9250f2616942bd87470886110425781911f260e9c1e386df28de14543ae44af924a007451e8583095d1456472885902e625da257c7930b4a15ec2e184af0a2a15fe084939d258605940a385668a2b1e4c2d2857b0e8e110c220851110b2239473489cb035a2592288c44302e6259473486e511d6221c27c80ef0c1912be3a3844308820f84a0f848d095e464c42c817307262eac31b8960895f110443b88e51cd220644e7448d870a50aa1dbc5b709c6165c0bc81a1034a08f40e283b726e1095e1128174809319c43da401d8092253c257818304ae0074520410587d64f8200ec105124a1a8c2bd87930b4a1d242218441003a12340b981ad10b2239428883c707d60f843af899b0ce2281a288c01d091a15ec22084430b4a1d240b9885911ca1a8c0c6809f0a220a7c4cf45119162268a246c6a30af61e4c288818d0102027c24687ee8a231a8c1f083e70a2225943f3897a803b050ca379471003a0ec41d38662820b1e4c2d2874901de145401d81050f9a1f9c2bf8173124a042407e87c112c904162cb81050216246c0d689090a8716dc46e81a10a8608f23e6ca0d125206b408380fd12f61f0646e94708a2b03bc2bd87930b4a1d242218441283e12340b988590afe22b4a0d87fa891b15ec220941f0a2a0234040809f0132123228ad41f0af6110428a80810066027c246c08f091a25cc4ae8671119622c228ac84312ee165c2ab8793081a14848f180bb087a145212bc925095e060c4a7804914821f043e6810b01de16943a4817304ae28f23e6d44714951f062c18987281a01dea2480768b07050ca37947107620e9c2c1801d0cc7462404c855901da23722c1c10701fa23722bfc443088216049d184430b0213d22a1c08f038914462cb857b29e2063c04087ee895f253c02484af149e22dc5258003148a144428bc4d1114114460d687a10af614444bb8a270f424c741d28151026214564e987e714791446516897f074a247c528450fa81e0af4a6244ff89d6053408192d4895f12bc3d28a4e895f504c1f791850cc647a21d0c40d0e1901264a78583124a000c0248571281a481c0c893b507520e9c04c808f06de0e842578a350af2298a257c0030af6161451843a18102000c22184410742298c518898313561d1c0b985ab0ce2216443b84ae8743020422184410b460e840b988230e8e06b442c88770f8113ce0b18145827605142b343a19176261a1b7ce7711ba0dc40cf4049924a160c1b7804923d2511ca40808f01fa13cc27f850f12f6008c46e88f506e2296c96e89f50e922834381879b0741143ea2380ef088610fc27a8883111e53cc4bb944701fa520401188f5149e1c0c4f844ffa88e03f407794810006110c21f8a55130613d401188f51106299c4fc888f0b521c0c28744f3800613fc52a857f1461012600180490aea150c2a494f5236e219453140498006110c21f804901de041c07e84f3130e298c52b88dd11ea13d498789fd110629ac447870329e513ce02480fd020e03bc22184410e8e13cc27a888311122234447887b0fa61444040809f0a2e25cc28a895c8a2f027c0478081000623741b892dd11761f044698a308a23042407e810701de000c288898313ba23d410787e70dca27e40b0878f06123aec5094511821203f408380ef087e0674092820f10f21e843c9896b0f06262a107c8dd041d13ce0018a5512f6237447a930f13ea145c52d8703074101260018443087e012452a8a5712f628a42d184f3011a063400e8a0d07d604943d089a50a2247c4a0744f38132023c3e688ba8093000c0248a631462260c2798099011e234c3e68a1289e7000c22192c3031a27741f586e5135613cc9408e6291a7000c22080810132023c04f837113560d8c33889c1095e3a548e640498092292c2d18443087e22ec961818d07d6234c4488511024a00744b589650f421f9a469c4430402465c27986e5139e272c4c987a1281d22ee0408099011e027c3f78371263a289c4d184410ce212bc43d88ed281e22c43d08a1a8fdf11044b5895d12e61e844694049888610fc22092fd011a155c0408099011e027c3e6898712ba25cc33884af10ee21ec44788ed29e622c4380804913151f361b8801889ff15dc2bc8a2886df24942c1836f00ee292a1b7c5ab02e6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4f4214bc2bf052d1dae48b876a923b0f2448e42eb8e1e0baa28bc3dd0a2d1bbe11786ee8453104411447a788361e9a11fc747047d0a3e3a4828e873f0f2c1cf41338b1604ca4a4c3f707f60fe45fc4947835a2a5a4a2c4d11b19250e33594b480c71e9403149418b4e305249fc5790aee2c4a345c2250d1524f6337893c916f19bc2a8454385ba53220e2caf9035a2a5c5618b1115f219342a188b7124a16dc590893f047a02fc05d824505720e9c04c81c5034524fe0d29477127e2ba41b38ad6927f13fc5748ad716362abc37282dd07d6027ca138db6916f1e3c3cd87a10eb22cca2a1c5b70e9a150a326caf90a1f06bc53e435187960d4227fc3cf0a1d0ede0df91ce847b165c2db83b7013208f20d2c5b709fe069404c808f11ba07140d041a58b6e13fc089820f038a23740d245438b3a47a4a4088b7011e150c0e2864d09d601bc3eb87270a511a2e1eb817105ba1a2a089c3e70226063249ec2bf0d8d22de2db874d282616748f4948100de19342a144998cd632da0d2c1a5076622dc11e4239893208e20cac1e3007200d40ca493b871e087a34ed2350d3924162da8fd28d3b241434e4939a5e6149a189c1d30625172e95585ca8c7f2eb429b8bc8851318fc144493786da05b249ac057043d24ce2f39350926300cca5d492d925a4412497c6d70db61d02496c92b22a61abc8ac492b8d521adc8aa481782fa205a494cfed04e9249e0e98f37239d24962bd8579162d1b5636a936492470bb433e49218042029403f491f91321cb431d94d90a5524761ea83d3173d245e3d1891692371e5c6d049178f2e1e746d9491389c6149402e9308826304c407049118afa15dc5cc490d8afa15dc5dd47f38a5214940a387f28e2f050c2db871692131e943ac46a5a2ae1a948ae48a382fa228a482c23304ed18a63a7822f0c51237e2f386ff0e81197e13b827500724aaa328c4910ca21162177c5e70bd617a4177926c80f7197c03d849a91b74d3c985856a91a715649cf467d8cfa19dc05c43258e4e1cbc192430f809e0c3a465c3fb080a54ea45dcaf306ce2b8245bc55b00fd1c6e1f5871a812b025444442c787120b1c0e994589113051c44440a5812a0292450c22f058e09c2062c5b7082e06940d1814d0189227e2bb85791841224e0a38cb8911b138c2c9889e899b133492e4889827a0082441c7970f3a311a43dc27104ea182c46f48798f2e1e7459948778d1a0702350c7d509a2177a30dc7d505820f241b386a0864f16943ea84d3249a4972189ce7927de0c9a155c3130aaa1f5c2f582aa8853186c21487d690cb07cc1be948e90af0fb48c2415b82b60aba33dc67b0431208e3de80b8814b029401048198f4a19ec4608819189107ee3d2867b03f63f7c141871126a9206638582828ff70dfc37a8e988fdf1044a1242ff827203f417f47ed8b1a50423f3c5eb21851f4e4358ca88e4b1a4c39245c587f617123e6d4c71add1f161f594d48f834b8446647bf8d2605d23dac7d50a3b476c73442c9859214723b3c66b0cda325a005c5812969000e001800a8bcb000c2f2476180061f123aec0030f7d1c7e2c086e50ec1198e1ec8eca8cb74fa492a91be85f7465c3a394b524f2152417d45c587ee342a28bc40f0f5a50ca105c7ad041514462c787b11c7912ae43591b90dd912a604391cc8887103c3f644418f5a4eca204c40906ee1fa20f8c3ed03e1056e074805b02b50f8e31e923510dd0eb61e7879f058223a20d3c643034d060e1f685d908a253f43b3409787da496a001c003030606bc505809707c60eb4525883912490eb604b83e3124a1d1c20683ad0006060c2be817108861104a378393095212ac42b88fd11de21ac28882d387be0b4a288c3ad1362357c4c744ab8306168c2d28a5e89531034a378747075a000c0c1857d02e2110c22082d107760d8c80c80c31c3e168409f813910ae23f4a3384cb01a602042818a41134612ac25443e38006060c0d781ab075a15f40b88443088225ac4c5890907261d242d2947d10ae23dc4778d5f12c2102c80c8e7112ba21ac4c340978006060c0d781ab141625dc492840f0dba1eb4738931d1482312452581250b461c0404b43ad83060eb43cb8510875b000c0c181af03560eb44b58909081e39c43ce8986875b1e3c0c18003035e1d3c624841b11824c7498783e3141617c4525835307590f8e3ce8182875b05ec1f183c5075a08ea288c003030606bc0d58a1b131624dc41c879d14d5129e16893b2834f11c49258059034d0bae1758fa4887f105438f878c8733021ca0b41318cb647e204bc0030b121d1c0b88443087e1104449401d829e067a001c003003a2912024d1c9061100764a7801d0092292a03bd4470e3a051ca66404980ee0074525940d1249007600e84a7012e0124098893712521b74298892c8263012449b891b125214c44968131035a2422098c5b50f42106ca3b91e3122e0fd428b8921015604c44868913058609661b386328093171402483e11b9210fc2e189370dba1eb44968259269a14d40fc8909122e0564095909709124262024c5c3126e246c0d6890929e20e9448680491241025e253857b0e8e007422184410b7e17141cc809711ca21640b9875d0cc64e143e0829d0a211d762bd844108861d1c00e85bf094e025c472885902e60e6427787b4812f0e642e2857b012e) (ReplayFast.packedGroup 6 0x54675188ec824f214c64488e480132c440048af881d30f6c072c5a9128500260728b1f0bfa42fc0048ac30bfa16cc07481270f1e240c4d64127917a42fc34f83f70582338c3888ae9164607c409380af14fa0f34590881b11ca23c48c9883110d21dd414a833724f5049e94e8151029a06fc1608ce314fa2c841e6812727ad07c616090bf0d3e22f43888ce303e11c463d882d5224103a667185b302f651dc20991d9034602ec07481f196462c742d4897281d31d342c783ed279a1ec442b938728d247e2004cb1f217e05ec3a7930f263a106c3d581ef017e07c44608c49299e1c440e580e9001208cc1e283c715860b045748ad706ce1e9c3cf8b208f4f49ec4308831108a1e9a2fecce3070752bc53e40e595f22c4458f80e513561d5434385fd155e42fc4a983cf0f3e3a6c476882d0cd642fc2c8869f15860fdc27f88bd1fc60e0a2fecaaf163e42fc2fe895395860f3c3cf8e9b11da20b43358953239917f60f785fc935714445904953810e29f2297c52f282d0e6605680d481cb039458841038d26204a072caf901ca271454b40e581ca1d5458f83990d0e26ac54b875512a62abc3cf8585125623948c98e350e020f3c409868d07f61644478886905861bb41b28ac328ba2ba419b836715ae0b3c08181f521b926ae1cc8aaf0f3e0f3c16189ab099623a43468ac328a62c8a4d5c5911b162c8a1ccc9bf15f21d544a9858507ee0f3c3cf892b11da23c4416886924f60e643aa89530b2226ac54b4399873227160d48a7c87332a241cc8a6c935705cc5578383a82e1b9c040823f03260f9c56b40e5963e26ac1c18af7155a2b0458b8a9505861d340d48a7b02f20fbc8f49447115602040778b190f321ec4025946d2a8a504c18b8ad5295a1b7c37886eb0cca0394a008f0906ce1044573438396422c7c57c8a97155e06a453e82c3070619bc3cc874d135605e41f791e9288e020407787b1009651b4aa2831715ae52b436f86f10dd62b0c07294011e120d9c2088ae89387034488e49ab93562c424e0c66f137b0f2c41449ab870626f45808ab7153e26ac4a981a9079616b43b68a85105251ac56f49bd952e26f43cc8af8937f0b0415f8aa8937b26f43378aae937b2abc6dc88f723ea2be4a5791cd297e29f24ddc66f0ed914be297835087072c8c4558b20848f074c1c18ffd1c26091ca8e49b995761c0c56349b795d21c0c58e49b594ea1c0c54049b38b66456a44ac41103e60dfc0e6948e82070f9c74781030ace064a41bc895106d1a6e372830682b7056c34d49b18596474241dc2cf107526be53b8afb01e62b4245ec693164517f63d588c10bfa164445e462982f20fac31445fb8e2617ea4d6c9ab16061e7c59949ab8f221e6458049a9a3b6206a4d3c585125522f62dc841b0e9e22f240cc78f1fd10c96679829f189908ee1f3874f083616e4091931d23c64c3c77582a51f823c6421e823b11820c947694113a63a0e5c987814b0ace044c46e43e38af652d21a9c81908362304624931d07c6072c1a98fb68feb1fd44478dcc8ff31e746cf44378f1e10da316c3e122e909161cb862d0176091415c8115075202642b3814f1a4915163fa87f90a8a21624d2c8dd01a5268e06591e893430b0c5eb412387d6027c091499f89a24ec20eec1dd0505048e98e930f054a048c0c6499b81860eec1cb83630aae158c0a5872108d11be6171841302f61a6c11883e51f6e1be22a2c8870a89047e883942d023d233e4cd8d088fd3103404f8e6105ae02342ab87e923c6233c0d1499d85a2030c4cb440985b2102237cc3750dea1be480881cd029e4efa479d19313311ae61528eeb015a034a280ce2d198d12c606183df203212c428088f311ce1ae41028f1e933752f467f49978826265c0cf49999c5a2e1a4cbc3970296159c06949958b4637f24c9c7b3245926468f9829e931f1e8c3cb8b02931b1e3c3ac876a93170b2c70b81bf07da23cc15049898b4a36820e2c9890b6e0eec0e24989952e06b457c81c5059a1dca4c3c1ad15f11e4e3c987a117a926163358ca493070fac04f82cb23a21a041f5822f013e527a4c0c22f0c4525fe05e80c1004125f61bf82cf03e64f923c9cb9f0f262e824bdcb49281e2e3a4bcc81b1b3d1a6611b869892eb0f84a6d92b70acd25c63cb8bd4927b0ea4795452189a222920e2c1c50dba1482493c66f10bf13442a6882f282d14865888ac316461e5c290885f27ce13443ea869311f61f3c49e8aae90bf13443ea869311f61f3c49e8aaf0a42071416b809f29e21f5447b919716422c6c3358e6924ee2b5c36f89268a9b15e4445885f0a991486591897912ea071429080af081a1f5447d8835052e25c4557497992ee1dcc536497783562a5a4bacb230b4a25ce5908a7d07b6250a4b8c2d70e1925be1ea894292db14dc407496b83562a124b4ca8703562a823b9c1ab14f9177e2d285df0ee5259e3ce8df092cb10143a494e292c753fca5e950a92c30204a6d495f881a25761c887e892b71694619495985b22bd24abc3db07aa2cda4aad52f01a5254e335866f156d2546335866f17c9253e335866f18e9253616c9190924f0e1c4934939927214922eac7a90ba9250e3c894e692434aac49044ab8f3e12aa0f0c38b03c124ae3cf894286371aec495430f86360c3a214c035085119ee3d2867a90cb1044432494b87ca)) (q (ReplayFast.packedGroup 6 0x16b40cb85431f9e2db47288e5305821a4c11288b7105217840ba45438b5a0fec8f4944b0102150c2aa858707920d9c33a8861232636e467c458798ca270465e455598e633344dd8d168a8747a40a2c395028a05aa163c6f5058e0edc2f1801b0ccd109634982c12241099606980bd08bd000e0018d9c824f4ed408584f2800700241328003084a049a215c38d05aa172a212c66b1bfd049e0938e0085c30d8c0618139027e06fc21441dd859607cc71886ef06fa21f2093c1dd0fc630bc0ee81270cae0fac71289830c52027c2fa85550319077611581dd072a0b846174331882a5252170c2d5261e4c747bb8f4d017e02ec09c882a83bb0b840ee82c11a1a161419885d7199a53c41f58e25013e3404a5b854319790cc616a84150e2a537419885d683bb0b540d4839521e610940ee8e9b11da1f3c2158587171a0d9c5be85cb83c23a322c3c2d51cc20fac3e2809f0aae09dc069818d0b0e0ecc07e9169126a172a215c2d5082a1c54a6e8bbf06630b5419841dd85aa07745e884150e2a5374198ce6107d6027c2ab82771e8a1e32170c2d506620f3c74d88eb107e10ac160839505c21ba434082330bae33341e794f11c4a188c68094b7197a071c34d42e185aa105438a94dd05c2175e0d48b6c88570f3c74d88ed0f9e16141fc82d527d60d940d4842b0dd21a042f78587013e2efa2c3c0d301ba132c365864b043e24d4906442b85aa105438a94dd05c22efa198c2d51a1a0b041ca842b1afe1ba4340823306620fac712809f0c4606346a481c701de0f241b382dd060a472493d442b85aa105438a94dd05c20cc60d48bd085c339842ab92350f19000e13280090d0e32640018e110ed61ee465a8ff50586447417082cf1a1d0b861e78e9b11da20b4472874707ee089427f94170dce1fc4040808705e62f4c9618d4a84571e7c6ff415d859e0e540ae911d085643ca0aec2c319661e7c213912c8007000c0ae87e3185d0576651800904ca000c161815d19321a1c167839521e606a46b883671a7a06dc5df41dd872a43cc5e88d7f06ce06dc6a4415d8012000c093c3810e2a5384167885b03e638c410b88650f0202f40ee8020800733e400181271e0600241328687193208ac3a383cf0b0a1e7ca5a815d11da23c41ca882d225a328ca0b80871fea0894a0b885d0102161c1988333065e427c04492f321d508ae1328dfe8007049c781800904ca32643c7800318aa34341e58585296a23c4434867506ca52dc1158bf5261e02fc05d866702d908ae0d481b716d9000e3c781271e0600241328687193205746ff800319460b041e7878f0b0a52d4478886924f623b441694170dce021c04281b3100e202491387d903a24eec3018ba3099e01b482587332089000e0d4800316ae31940dbc1090c19000e160878f0b0a06a40b983cf296a23c4434927b11da20b4472822b10621d1c11294170dce1fc40408085010606dc2c3833305be0b84197808905260a4439687270d2202cc0018761101a17949dd860322e5161e68b92c317190e763968f5486330204961415d85820f240ae8585296a23c4434949124f505767818d7f06ce0e547bc8f751205049e0048265082a1c547bb8127248205743468cf9185e37fc3cf83191a7a06a48db8bbe863332643438089070244b47fb8318824f00247bb826519321e3c09381810b0e39440d4808717ea310c45c91cc824f099464c86870f1e1c54044832d0012049c1ce8585296a2394476882d0d121b441fb84ff06d22134425884f244e235440485d702e606ca368c38116da50ac65e468987022d5ca158c648baf1d1c1e78225239a1b9c3f8808503a21b442eb87068ceb1bb421782c118a90e765e88d4925860514344412780123ddc617878f0cea33e41fc817307921e3c16089531bfe328c2c2812729690c6616083c907020c6465985852336133c647860d06da174218cc2c107f205cc1e4822512e620cc46492db05260e7436386c501662c2c2678603063125ce1e491f50f760bcc9a449538e8e37fa33ac3f912a6315468686750dd9254e1e482c124f6218c8cb8e9b1bfd240e1e482c124f6218c8cb8e9b1966538c6bf4127844a049a132c2650ecb1d9470048bd86c6105c0618139027e262a43ec0c1017a20ae21980208f130e348d541fb88321e940fd43b7859608bc1db4765a7ce0d4c36bc657185d19ee32a84de86a71e941f6817b06a5195e0d48bbe88530b3c06942658cae09943f18e0084cb195c004867b04ca2f4c175c59d23d2511c8db871d08525192132c419177e05e42ce9447236e0fbc07e87a505d60c5c72682650dae4ae232bc0090cae1d9470085b9261e46a46518cf9015e3c0c04382c30cde4734413883126e64b6a3b2ce0100462efa32bc6570cf706a461746579c02002432b867b177d1a3e3ae923e8cf716748f49447236e020407787a5282639346518cf91a7a35c433286df239a20ac18446578cae2efa333c0ff021a008232bc7a5062e504c91a924083f707ec2ab94510f121a5433d43b7858e0eda175d2a30e2a49041c085610aae1a5c34a82eb01721bc4a6f876489274f746a5422b89261a3c333822b0cad06f66418087173906ee0dd81bd0fe112962d48b1c801300248438b1e893f1e3c895430d894a127c18647758ce20544a07471190fa20ba2fed1c7281d07c642982fd005d) (q (ReplayFast.packedGroup 6 0xf2424e82bb0cda093473488ed105a0bec12786e7239a05cc0bb81c903661f9404542fb9cd223ac44385810dca52dc56494a31a0e138427c424d9ebe0f24126824f02e630dc70e8a9c849f08943368747049d0bde0a58f5f079218cc2178863049a0bdc179c66d044a0bea126c6731a01052e7af87470792532c728814b0cda09340d48b6d044a093e12782f3047e02c2126d4cb0e8e2fd45a082250b12093411f824e82973d7c1e4842f10c619b4255814b05f519ce70e8ac885ef19cc655422b815208aa11ec2610479093e3a38b0b05ee4c0c12746739c3a2ad2334c2fb10c5195e0548dfe8c730044006815e8bc7033c987400385b2000a2ebd03b182611ec81745d580761152120c12f1e921bfa118c00f295107f616a868683d3026c76c40cb81964c3a054c5d50bc62c7c0f488850de21bac1f680a30cfe26c43b7869f0f7a02e42ec87330e6a0b54054821f048207f411885d703d20b54120823107da028c33f89b1293117d616082928bc707a400485e5000517562ea85e303d22cc46d885e585ae21c22eac5e303d21d548fd85d90baa000a22ec2d726850686a38939d11b903b61b885590aae068c0d083b1017e237422e80ec8bc71d940f4415da8e605041cb837302b9052e1128b6c81b3104c1cb819f029603622f0c96511ed06e611282bf02ea02bc74581b9105115561c093408a5f0f5c6e940b1857e02c200ec4130039052e0a58502884f225405c43558b32264a0f4c1e9286a0b640f4c1e91b3908a632780b883973124460870b039608a482c41e983d2328a11bc7e301860b3c0f9883b10b60acc11b91de83d3107c00181e90bc2178a17ac4d901a907a617a842705ea107c001852f0b3215542fa81e91f9e1794a5c835519f118a6925874086ab0fa4178841f0006166458f85e506ca0b0c1128e010d260d5441388c72a421bd433291cd26921b1401681c70c06547419181d128de0b6c4088f97101221fc0b881b28bcb0b0c2f2886119f238041aac2c30ade35c20f4d41505863f3ca658c4517ea303c3a487990d2607a4112856f07d2209c43088c70bca0d94a9086f50cca47349a486c70102071c265832301aa0b6c05783548beb0bd458f85e3084e17be67c91a90b4251cc05782c3044a1efc70045e5885e49ec1fd8d0e85eb178c17a8909263a16e40bd841f000616642f281390f4a08a433c8c4911821c2c82c82188bcb106c2dc85990e9a1e5424a87a50cf2086462445e38aaa30ba2f0c0c3082e2c7c0cf8587827e04e42b5c503085110fe097843e84531e9433c86e10de64fd41d483a7249e19cc10c80b90f0e18d439d41cd839a08a22aac52f0cad150e08081c30a064992297c3ef0c56376c20f849d000507a60f48c0e884f1e6470043b7879614ba0cac3ef0b3a50840ca42eb8e2e51c2132c225057a210441e882d10c6094c31c835082bb02ec333816280eb0df4334406d879e0d9c17d95248007376c6ce80030ede01d43dc876b00120574036826505c230ba132c68719320994167911c84cb0b0c6514263872a083e213913080db000c3b780750f721dac03682d5041e19ac67c876f05821094131911c841f0b543b785431a19051604f88dd041e04fc490406d82ba000c3b780750f721dac00486871932413c03694f9028a0edc2c2892b11ca464c1758264876f53e45e88d0d1966021c2b588291afe16848d4406d99321a1c0c081b310121f640368473099e50c20aec00300ea00241db855502b903fe1c480fe8aab195c254c3eb0f8a027c0c6842901fa25fa0aec76f0f721a1c64c815c831f041c0c743b7800601d42d68dff079e250c67c40ff876e03fc4a54341879e250a189c88902d50c162d6840502561c0c3bd8b0d11f60e8c9ab407580ea3672175d1a90b42357c67c42c787f64692132cbbf0b0e33e20a2c4a90aa901d6001800900ea1dbc0a288bd03ba0fb49f382cf07f61e641ca82c704ca0bac6078b41180630f41e682dd06ce1c0c71692bb11ee23e4092883d1092058c1a080ef03ca0c140e3821685d706a45c68b7d17960a5616e83671eb509961ca82cf02d605b40a3813d037e228413281d5024101d60048003028a0b3c1ca82eb052a30bc0bd8417018610a4a3384df0caa18341108033015a01d41878e4884a3094436581c726f10a560a282eb0cad05160a293e70cae33e41ca879905aa0fb43b782c10d260a54617869f084a43d42f080bf017635c41b38d3d0cce0c4a2f0c0d3013602442ebc37102d50a561ca87fb26820a542e5c14102d50a566018c3d27ce2d0434982c10f320b541f68fe511f620d43e785cb015e0a540f293e5043e07e432584cf0d91172e3cc8fe511ee1fdc2d480db01a6132c040855121b2199492d8c368a871a7c21241458a8605142548cf91f9e2efc2c3cd71194615ae34982c10f32161a2aac7991f9e2fd45f18b41181e0b043498586895312a48d494730b4202bc2aa8cf889531e647e783fb17ea2f8c5a082c10d2619bc1128087095220a441385a9106230f414981e50ad5161e112890b095319bc25445558f320b043498175044a328a0a2d1e9028a47a4040944b07f61e642aa81e90b063e5c2c383c906ce19d443091931c5a37e20f4c79907f62fd45f18c0305821a4c1e5822506ce07a443086748aab1e646398ccd181e0f2c33785831f2e20a22a1c7990352) (ReplayFast.packedGroup 6 0x23dc8cb843129ee309c14f824717b921f6173842b06aa1b74441887c864f220c6238327187121f61aa86dd10ca30c461984050eae23dc8cb829f17bd1f263e4829e88570b5c21548658d2630ca3e0c16d09b2044406d8243848605aa08bc70b1022044c0e28355022e1b74a0f8a9f15421e743ea88f7232e0a7c1238e36822f20f408b884e85b7089415f87c1053d095647288ed0fe220b416d8f8b04a9217e44c893890bb217460a484f8af615f45a1484b8f3a1e8c6cf470b8e16044c61681ad1b3510ae1c6842b17523a3431d867c8e17044c385884b035a213c42ec1af1675216e2688c1e909f15fc0e2484b835a06bc1948b3a908329b4544886b153d20f62bd857718711c2e0898c150e1607142bf883b83562e5a419d25d03f11c2e0898c1503561c2a081c66d07b2040a415c0a304e920a61eb866f010e217a413c2c1057e2f6a408c7fb1975203601384f48ff72b0c0898bef035606dc5b347e58a6e1e1a290c79d0a411f2e298853719c91efe62b94bd18a11e6e5b794bd16d113ce08484f325851e1e2bd829f09a64ec237ec57d0aee2da211cc23901711bbe1618b468527267c40d411382260a4c65d86ef19a919e69898f3680f74c7409c85b90836478c987874f02f6082c3d69261072620e477e845f00f6167c86542d38f3a206a0e5c5b902f6072a149c2930fc219e2149c2931a8219e43c382930f2e1bf4169840518c21b4469846fd8cf21e1c16982930cf21e1c37e8c610f2e1f5447b919710d620e469f479385b2475a3c3c29315ad1d961ef840d05ae4ad233cc2930226346a149c2930cf21d920d3c1a726323b4a3b2c2930226145c57c476189a6361237cc12506890a4e08986f90dde36843b2878f034251d414987892a2a25143b087d511fa222c2e3833b8a623662149c5bd0eca1ee43c781a128ea0574385833d0f12366c6cc87d511f620d447c87cb02e210146a88c7d0e061a4c1eb8225057e373443f833b05251e062028b4b172a1dee3cb86d1857e1b423b2c1a10f121a7c6cd8d990f2e1a4c298916c8ec306846cd473b8a6a171a38bcb11281e2aba38acaa9080a26fc368470b86522e5a383c5a30b32171a37fce2d15c51be60898af90ddf10344a646cba8ee366a2ccc5311651044e0898cbb02261b2c37c87a3035e1bbc98e8139083616e48f186ab1a622de469d8023028a159c26885a31a7e31849da88a50a6234e20e5c7a50b32072a37ec29d16f11be636581130dde1be234dc66f0d351be63d181af1a6235045bc83f7028a318415e86d0828b041473087c501fa156c0a246ef8d960a7408981af16f11ba673b844f11b91b462d286930cde3742365cad70227044c56180ed035e2d9a364c4d1175d0d5e2d28bc282270d5c0898679a61e02ec20d85b923c608ee3339402822719e40e2850f022608ea35fc44911b90f8e2d18b1c86af0d5c3d183e30d7e4f9c34846bf87c61afc0d785a527ce0cf40d087890faa542c47e888b175e13442e386c5977a14c45dd46bfa7ce06bc2d2833d0df2071453d89b5150215e426886930aa2177c33285310dfa29fa1f1c3e30f46512c34886c5035e512c5a886bf0cde2eba362d44b0b32548433281af16a21afe2d283cb03731a4c0dc43e3883e263c1f14681835e2a1a1f1c3e3035e1a040e28b1915722a1c59683cb1b9219bc8f48b2901021a6e298885e8d0306bca248bc287c706bc2d286f507c61a043eb91e90cca02044de85a5155a13442a846818b4a29ec53784d1116d0f8ea248a7c86af107c48b8681035e0d5c0768bc3083e16f43dc869f05aa10921abc1af06ae2ccc543857b079e06946e48329165a2ca458c84d10b4614c49d88e9a86af1a045908357079e16944a18b1086af028c3ea88f7232e0d5c1f1468993322ef2340c41f035e1a043cd87a10f2603b45994681835e1a04076868917851a460d78bc28d131a040d7868901da2d42344c1af0d021a240d0838d01da06bc5de869111ee1a5e8cb829e8d2302dc35f89988d1303b45e0468196462c8455786790a1e0f9c6e481c5044a0af42bd8b11163a2c6ca0784ff10a614c427088e511d60d940e39193110e02dc4db940526d919e6194850e81db46dc9618099011e03b20d0c1a1021a19d60a181648ce71c0c71690131b9918ce45891db050d17be5ad8e2d1691139638784e48a3b4ec449544f98d6a442a210c3630186519c21481390a06137c32a89370e810f0617b920d017e04fc96e430787a2100c12742fb83e60dfc38a94fb0f020a0c329821e802716d418e87130d2e244c00942f98b5a04ac381919885ef0e3c49d94d3042d09362c4874707a2021c126940f11ca23bc3f887d105f10bce0a0816301fa041c47a422b85ba0f44431822b107a0c1a158c3c10561093633880872602503a115c74710c2218c3f891972651000e16c800282970f543a394a0811720b4476886a8007367469e865705aa0b3c045822b00060aec0a5836708420bcc126829d163d0bce55a8c731eee01d48d4947b196a32ac2d0851d0ef10936210836707920bcc1278171171a093454142f3a96e2b24126cf770bdd052e1e48cf907ee49ec43182f31945022e115800305760b54167814b0c561a8c1d483a701de0bdc1b3808b18e62ad470e94a3195632b473486e50b021384257408b80061a8c077862b074e0ea40c082cf1ebe)))) (q (q (ReplayFast.packedGroup 6 0xdd61e4842f06ce2e1a18fc7d516cd09561b180c30b0d07362e3925d2a55045e2e3925d0a622e9a026c04d0afa15dc2bc8117039a29ec6e48b12839b0bc408b82471152045c0e68dc9009a15f42878a76839b045c02683290aee15f453f411785e2045c089804d0aea46dc2bb857d039a1e240268575236e453c2188910839b06b40e64117809a506408b8575236e15dc2be81cd035a1e2448841cd8f122cf208bc575236e0eec471890c809b0c7c1ee81c505e2091c08b804d0b7a09545448a9b152a0b1426885a31b920b8c2e388a5115a2a7c8c981cd1e1a22e212ac31f05e2091c08b82551336193212ac31f022e2be4178831f048e0d8c1ee81c51dd60a941dd85570fc6143c1f38dc908d2064c02e86e304aa0344328425591aa239c22c4175838a22bc8cb837504aa05d21eec31f022e0ca4326431f85e20f740898363018604fc09c856b0b7a0f7417881130f12030ca33831f09bd12362f78b5488cf2d340d78c7887bb06dc1ee43e998320d5433782c3138645721aac4d1184d0c7e1c6816b02da0b3c9f2865503ea0884333831f017a18a41aa43dd809a045c42e43d7983206bc5a1438789be519a193c49b1ecd045e17881171152091a12ac8ad115e464c8cb87171c5a0a7c578417596662ae44c88706822f0f74178811723ca044a08bc1b707ba25643c4851705e2506408b87fb02ea013416c82550b460a7c16d88e511de02048c9888b01ba18dc265881f187509562d18b3517ce2f645f086370d261c0c29888f70bbe330c8cb81f918d6195435d84f8844f10049cb419d87b220820bac38528560bc40ba88a9022505d628b8385009a0bc4a0c84310f121fec08b8be51686311c19385a3044a0afc1eb84050da2357c34981f902ea309c47b816d09b202bc3fb80ef1a4d01360d6804d15f206dc0d681ab172e013628b81ad070e2be42338dc9070e0ca41f481ad009a0dcc2bf819d18fe363c6d38d530c66368a0cec46707d20e1c026857f06e606b46cd89351aa101369618081071a04246e4832907ce06b42d381731b66321c6cb8da90e8e0dcc2bf940f1ab636b447288ef07fe04ac29884e11002223c445888d04aa066c0ce8513099a089c317804c88cf06b40d58b97070f0bc41ee838709e612341ee82f1070e119c279cbab048d119e1f481ab05e250643c487fb08ce2d4c5e48103178d119e17894190ff6045c3c483dd07d225640d584670db213cc5c888e523261f5236cc5310356169c0cb893517aa22f40fc829f05b6148447280811772200417a80af2475119e5ad893516910fa64958f0d032e24ac3d483e9035a06ac2d385bd058a1bd495286e10f4a4a9c23386d9071a155c5cc877d11662e0c5cd84d1025614c42e388ad111e3734380873d26b21e123d4c2f114f21ea41c2934b048d24ae0d682f1086224ac194944b1b92091c58181c515f6073457e8ae3126b04ac339492b886206b441d490b89a62e92279c29f171d126624c8c9c86e70dcc27941db8ca6076a481c531185523d68ed953491ab015499348a18b4e256a1aac49127b212fc1aa486f9af238b470546178caa05ac314886c8b3325ec5c24375962a2caca078ab28647166459642e3953214c454d41cd8dea1f5c0bc83e908220b8c1ba83232572185c0e6407f846a02f424b809300fd210606d80dd0182140a3d9c5a513291b663d2886e8d33465c36c447988f244ea05bd1db016d0ace061841705660abc31a86988e2f2a9c7168ab88dff1bfc58146d98e2e2c82357cff30db21aa435791628db3459c35b91648543030c20b817b059608bc1f28d6101463bfc15041a780ba069a1aac23524c9091e08b8811022623d421883550356145c36c8a870f2e3f9447b919711422a1414f824714dd1b6647a83550806145c28286d91b92507c43c89250f6614c4593859916263f9436888f71562465c12347b391ea1b6428b88791082507c2d189250f65210628b86d910f222b48c98fe50a2e2c8a3d9c4230b8d0d5628b8aa111aa0e1c7f288f711fa47d48cb888b120629b41aa8a95103614bc54f8a890f664f1a1aaca6d070e0d5454f884118d60b5c05186652721240e28b88d50b461b646e4941f153220f454a8531283523d64c38947152114763d084d10a3923563cb8aa091732a3c7168aa09163168c58c85990a422ae2450c57b0afa2a12441c65504411c562988b1a8e171e8c3ce8b0088572bdc38a8b0282c72a6c0d58a80822f045c3858113185a06ac58e848d1779045e38588110226045c24e81c5070a0f740b1845d05ae220c9e34163893a07141c2842b0dba10c424e81c502c606ac4588579114122361128254885712740e2838508564f1c1ee82d708ba220e5d4891f1d1910ae218849d038a0e140b186dd110610ac45c888d07e6253245ccbe517ce0f6c44ac5a51285223644180870da20b6c6234255a81e0f64338825488572cd45a282e7880a1b4208bc70b1022045c44a81ab05ce1e3c6ea840f11724e141aa88b085cf06ac36e82e708562ee46dc88f7232e10c4a7f8bb7053e091c5a7442b870a058a173c2e708564e14218888d229e06ac45048bd97921f945ea48b988621e5c4b348b18f3a25c2450cbc11786040c5a8416382124b0c04780991112058a44ac1170e160714a0f877290fb1f5459141178e162044089811710fa1b7461487d50f2e) (ReplayFast.packedGroup 6 0x12344724177880a1b4414f8de4825b07c401888391b3103d60c78cf4806307c4028818f0b061ecc14e80311942044c2988c7d081a39c464a8ca509a2203a018c1f100a2063c08985830f660a74018826501ea37f40948e6911ca464c6af412989ea37a207ac5831072366a018c1f100a20bcc17f80311aa20f843c9403189c214c42bb818f0226160c3d9829d0302065c1ee84cd1c5a19cc47b88fb025a04a4100919712ca06c47348177100e291c6ee875d039203d4042880d006113366ef85211c050f7629885770b061ecc14e88391b4238b447e888b128a171a17fc05105e6063c66381f100a2063c66a83e1081a0bfc67e8673024a006496e810711b907c602881f1193e0bcc0c78113053a160c2668d7719fe37841b383dd09fe3812266c2f3031e044c14e84cd09e635b415e83c906ce0b1c70584ff1bcd13ce0c782f30226511c8f480ef010203ec6b644cd8792341466482c3058d07c6028858303e232840c78c4f05e631bc0c781130792329c263c2c1058d07c602882f3031e044c2c181f104ca0f746b782bd298e37ea1eec18f05e6044c2c1944723d203bc04080fb1add09960c7858319ed07c6179818f02260a7429884e107ba0af41128265098e358c6b981f109fd131e15e83c9058e531c7014265831e044c1e482f3053a511c8f480ef010203ec4938d6281f7089415e83c906ce09941a8830910c61b7c8fa80fb0fad0f76179818f052e044a179c38105e50a5e1e482c319fa0b1c663418f87760d8c06185570ac604fc09c85670e42063c01041cd9c8a3682078c839178101ee5d08e2d1705014602880f1261e1aac05d81cd052e06bc2de807b1b31093611283fd04990a5e5dd81cd81e24c3c05d86ab00a216f40e681af052e01ec6cd42978fc64c3c05d86ab0b7a0a5c03d853118fa20a466a42979eee4c742de807b022603cc29884e1005e05c40928d4f18f6334c6ca82dd07fa1e9462487011b9a22447e594b2839b03c498780bb0fc61aac028950b177a13cc7bb85bd039a01ec5cb41cd8a62044c1e481cd16a22e1c5b38367057a13fc3d387a517810736089841f169e089c14b886681e30f740d781cd00a201346fb8dd71b3203c464f82e719e912368c98e2d1ad90f760e68bba86eb0af4163c367058d0736028950b009a07340d783751c8a0f7424684c7099a03c441c84f50ffe328227acd0905ce32ba266ce451bb1131e7228cb11bd61ffc41c8e0e891b3914224c04d1a750f7672287b307ba123426880f309c214c40178448891b03cc27085310b8e22bc10084f4889320e46ee43dd8a6239143d9840d009a044c1b180c31c3e0b4409280db09960f743398d1487bb01346348d37114a39c46a6437586ea368422486cb009a0f746c68c7d11961d246a8868b19a911262638d9a87bb044c2638d1e86eb0dd40268d1b01e61d2427085310b4605c46c68c7d0a8a43a21bac5310b4601346cb8c871a4643a43fb88af28350736028950b009a073472280f10d922ef41ab8bc30a62171c45682a7a3260c7a14bc88b0d92171a078c40d02f60eec1b180c305a2159409f813901a603c432441cd839a13340e68374844f0f445b28b95170a0af41b3927a839b01340288b79098e387c5de853106ae542c36485c7115a22d48c98869091a26645c88ba1022f0d9c1fa86ec80a324340e687c3039a045c41c8e450f66014415382271bee0a5c0a081711c8a01346af88f7232e0f743e98e0487bb0a9c089853507ba1d2c14f8d7887bb32341c9816d02d6112409c8120852f37dc72287b307ba51cc0578d5f11f620d414b8c9e87bb37dc72287b3009a357c66188fd05b2222c2e382f70782132c44c864f092236f2113c051054e044c7228227028305048d7422781e6089c3d981711abe23dc8cb8e691bf632943a58d72844f089c2988dfc844f380c01784e11bf9014615381131c8a089c987931d107202ec1b88cf500a211243e54227854e33d441c82a70226391467e822706f2172a113c7b300a214c4a938ccb069a089c734405181e633ec0288cf6822f073415381131c8a10341ee85df0b724c3c98e883923c602ec09c83710a062eec2798bc11cd223bc44585ef0892045a2f7c4cb05b203722efc2a71c8a20e45e187d511ee465c2ef8b53053e2f1a2efcbc30faa23ec41a88f7232e044c2ef9473015e39a414b8b588bbf1a2447b91971cd22f021eecb67054f0d8c06182d1027e04e428180d2839b095408983dd054e06bc0e686ab0bbe36620e6c255054e06bc0e645df835e03cc2c3cd9f1b3611a62988050854f2e5c12a82a728e63ddc23442a787ba095402683f1022624740bd83750e9e4c3c98e841b024a04e45b383f705822e1c16e8367085e218442283430e023b4c097c12f054d13e6298880e87bb09541ee81af09f207322b5c5a31b35145e6a88d9b12ca44320e6c989039a51cc0578cd51b42101428b41cd9312044c66a81cd28e251bc05783f31b42145e349877911f620d42b541cd9b4233544c481710a2623dc47d88fd0fee20d4445851721b202040e680af0ad70a5c63e41cd85ea035426581cc8a2f31fc4b28d528a2726246af43dd84aa0f7427cd31d0d5604e40e544f38b462ef21eec25507ba1336a398469815e2f0c18f88fb106a2d9c14b8b5087bb09541bacb97022654e45e1831f11fe21a41ba82c10ddd)) (q (ReplayFast.packedGroup 6 0x9520bec12102fa4dd211ac235035a06bc59b4255846a09360d6885c846b2e5c113c1ab10b907c65fe81ab16f105de2c98573092e2462098c2dd06ce4aea07ac86123260c7c5e140b1a61e02ec20d85b923c601d2028c7a511823b7432c93f48063014498780bb083616e48f1803100eb0e5422f405181ea04c40588051006203c41b781411ace35f45c585a500ea089a07ac177016203d42d1813100a205040f88d63044f044c1ea8943198d07c663b8d6b19a2021c16d4177816204c402880310eaa0dbc0a08b910b3223cc47240f581ea01d670f8131006203c42de8075035e354207ac13101ea00c2098c03101e20144058813102ee044c1b78bbd03e216941ea8227192e250c6294227880216940b8811307aa0b74113940f11ca464c1a68778844f21fc67741f182e232c46f5824d1a1505de098803106de05dc0d78254826302c4098811307aa15ec0f88e2d11ee465c3af840105ba1d54113940f1309089e058874702260f54018836f00a2465c11381710f761d5419282251929089ea42829f169d07c609880b100a200c41b78bc31bbe329c0d8c08705b633f2098c23502620cb401880f10b7a01d46d04131865a02c4028803106de107c0988113036238b447b88ff035e465c4349485044e2d3a0d8c367035e2d6c5dc84ff16e104c601880b10af601441b7804d046a06bc1fa83cf17022d6c5dc866f06ce0b0c9f540f1a8e202fc05d81c30ce902c602880310b7a02c40a080f1026207c4153829704ca0b9c0d8426598c60992153c1af054d07c60a08c7503e231c2153c0f1006202c40a0836f171607c45c74131828235d2078c141016231bc02880b101e204c42828031028216f40d78265052e0b9c66794bd19810a5e6a788391ad109960a080751aa104c6018814106de2d240988b8f297a2e0a098c03106de107c07a811302820bfc5af40f586de387c5c340f1816200c41b781411b062e44a5e82f2816300c407880b101ea0a5ca5e81f1190103d60d7803106de2d42058c0f10162169407a82dd00620f440988171035e095443f81b189de0994722946f09c623840d88cda84cb233c66b4255865a16f463180751b3504c6078803106de04c413294bd173607c6a3784e311c206c61d39184826303c405880f500620dbc1b381b102620d44153886083630dbc0bb413186de05ec5b5813116dd05de6318bbc81eb044c6318448816303c4018817b016232c40988cb6816300c4078817703e202c407880f518c606c20f8c03101e206bc0bbc36f02f62f3c5ea81318b6e51bc0a184e30a4e4ba4470874d0b2a0e9c098857281e300c41b7817704fa044c0f880f104aa06bc63e840d1ce2329212acb59297a07245a540f180620dbc0bb83fd04fa044c16e81f11c5a23dc3a494b302e20f441ba805101e21e020f8cca700620dbc0bb81f1016309f408983d105ba0ff402881af016210347388e02816315f40b88d97010e19bc268852f016220bc2a984ac83e30dbc5e1417782ee08d401884ef03e22d1c3df81af189507c60bb823503e200c412a8177035e08d466a840d1ce233ea12ac3d109de1e6c5b086ef058d08d60f882dd1c5a23e44248703080200c42d1841706c6030c092813f068646641b281e508be08d416782ae83e30cb4282804d0b7a044c0c7807516f206bc68d41778a0a03d40bb814119a105de70f8d7481eb00c407a8d11297a503466e81af16e103d60c78bc3065a16f40f8807586c604fc061841705a20e4c8eb80db01a60eac210932f2881014618a803104aa01d402880f502ee37f4202834d0eae23dc34b8ca0862b00c40bb80f504aa33da17fcb8702e214140d7851681eb00c403a805101ea31bc0188075039a11146ae41cd8b4614d43c340f580620a74026825500ea01440e682ff1c5a23dc8cb8efb0dbe111407a831507830e4c16c8f5105ed0c561c987410c9e0b641e042ff8b4614142bd868911ee23f48cb888b088a242c14f873b16990bce0d78d5a83e306bc6d041cd806201d46ba803100ea01440e68255022607c465383fd05ba05c41ea8747044a1fc4472829e83e30a745e141cd84aa33f20e4c3c9098d06c666e8e451a1504c6321813082ef51bca3883b10dd10146018817703620144089829d039207c40e685a51abe23dc1328171052e25946bd8e451ab10a5e6578e45190909965cf8e45179907360e68dfc83e3013497282c11c0616946af88ff10d249ec1b381af171d0726018805102ee06c4089829d039235cc71688f7178205c44b28ca4839305dc70141b180a233ea0bbc03100a2044c14e94bd088a03d40bb834d19ee06c45c581af1aa906c63d982dd036236b46408b9b07a205c443f41b187fa0f241b38dfd0eae23fc43482c124f505de27182ea81eb00c4028869f02260a7407a8177036215f45c341b18b4635d40e48d5c82ef05dc2a385490afa06c45d0807b0bc22d2a0d8c3fd05ba0f241b382c1058e49ec18a8b5a82ef168c0bb81b1190e31e40e4c535198506c60d885351b0906c611283d11b421a4c7df872a82ef168c0bb81b10a6a119a0d8c1af08ce330c5ad417787920af41638690825b0f2416340f580620144089829d19aa0a5c0d78b4680a30d8c03f813f02722462018c05100624c7409c930f11ba041c306403180a2160c0188c9f1be6014401880f505e60a740968df702ee) (q (ReplayFast.packedGroup 6 0xf845d5820107a2095418a8df6802f00cc017839302da041c07e83e1175601341ee801700660124017941f29ea14c43c183e107262eac1aa827906f20f440948767069a204a1bcc02f072605b408380fd07c22eac026837907bb14542aa808f108615642ab885f05b20bda1bcc02f0f0637f213cc02f0066507c3c183e107262eac024803104f20a7c472919318661f545f7435580620134022881106aa169c6a085c31d150d5640882bf04f22fec60383d909a24f5a18ac407062a040c67a43159bca1b4468142558da609e46108c3b12862fc2100c04d008a34cc6a2881109a23a2a019c033040206ac5dd4201806230ac019c031002e14dc0fc8033005e01341c9816d197204f4090803903e30b6444140338066005c0d586c4806700bc3e180310066005c0248ef7053e23bc3e888e5232600bc0f88c35187614d47f2828703f22fc44be8c0c83e354b477b81f10a6e14c43ff90d903f2020412a41f1967e14c459e4033806201340f84017805e005c36e802f0066080400b804d0726102484882d905ee18341e0891f085a088213ccc27188e169413c4033802e00bc02685bd062a0e4c16c94cd0c1a04f409080330072037433d8220862b00bc00b83930092453c01883150b4e0b64a6687c1024a04f40a3850301ba034c26580af0b8e22b41aa880109710d562d381ab117a07e218ac0170092453c017803105b2533409e81470a06256c06e84cb0b8e22bc8cb83dc8277169466181f8802f00bc09d8783062a169c00b857909a2171c45691930a4200bc024813b040210241bc835510dd0de627a8e0e86ab00bc2d382010cde1344290840906aa3a2c7014355999e24d468843158276012400b802f00621e0ca9682010a4209e2100c3e123c904ee0268017009200c4100813b0356169c2908bc0827704ec2d18b3f186a1ffc61f413b827614845a1413b8af212742908355027630e213cc49d188e0d544288bf6840308042d381ab0a422dfa100cc010b461484602413b84f243a200bc02f002e507c02494f5027608046f483e1283e1e0c1c98deb1756040c6774201809a00bc100941f29ea0f8418a8de50f060e4c6f38bab020633b218ac02f0f0600bca0f831506f237744398468862b00bc1f0941f07262eac18a8cc51ad6040c6b44315926a377a100d41f29ea34d41f0941f0f060e4c69b8bab0206204209dc049005e005ca0f94f5006201345fd8c21184e308c37284e125060a7a00bc017005e0e4c026816d02d604ec100812084ab308c62081110c6e0b445f94201872600ec0b64017805e00c40268016832b03cc2344017872605b400b816b022f038c0af4049886200be017804918f900be12a8195021601240178031009a045c6cc8555299a18340a380ef04021c740b342018af2346c60a81731aa2335430f82bf060d045e08b80491b3d065612a84670092366c0248d990b4614c4024802f022e14846cf411784aa47a4a40808f098e0954a2391e90e3a50340268195005e01246cd808128ca346c1e88d990d363352017c049005e3632024c1ad009101de09294cc80930bfc0d694cd009a00c412a8201062a01dc5fe813d028e159c9da80491872503c4788869022d0126100814704aa04f42b38149009a00c418a8bfd0796112437284cd09fe18340b380ef054e01245f444cd809a00c41008bfd02920d9c605444980ee112208bc149022e3032264c901281d01de12a91e900ee0802263c8892999042e08590bb006e023c4448164862b06b418a44ad80c61e949fe404980921232100c2550402119e085860c840306b410080311859080610080311206119c18a85a3006213444528c30891b0fd4a9e4467862a00bc0188255288e47a404087a5282619942ce83ef0ed21bc436f80ef0e9e05e402684d127fa1a14920865d05560f1420c82a708ce14c45ff8c0d06ce5002233c54d105e47345f74315805e0c521f4c4ed0b7509963368df0824f0e040934201835a0954018802f0b7a0804085940d21761ee43438265058619b488e916b01a2170c8ae426587d2309a100c1ad006200bc100889f07ba23bc4458264840306b4017803104aa01340ca889f04020996615952d10b6171c2988c2c840330ac457820123ea511c8f4871d010203bc44f8c2d09c214c427b86df0fae19948e6946517dd00be12a94491c3a00bca8786a301de01342468d9f1b32346c3728e6911d6221c13285c309f5099612a8e1d005e36640189449128209944b681f9072a119a132c4cb09b207e44b68264891b00bc0188255128251240508e1d05ea03540fc84cb04ca367c4b68d98889300c4618402f835a00c45ef825500623874a2481ad107a18ac1e386a301fa03bc05380a1009a00bc4bf82a708420a7c61588eb110e2ff437287fd0892152c2df84f688930d9401882551c3a30ac14f88ef111611243f281f908cf095405386a301fa25fc05094491c3a166c018804d02d6035c24b84c928c2185a224c4cb09b220ca210c1ad186100be01881ad009a0bd406a81f9099630c414f88ef111630ac29b925d0a9600bc5fe440190ca2fba1eec29f18610d0e203840319b90c96071812082ff0b3c7188840816b02d40b5417782fe05da18ac031183d0bfe0188bde85e743a47c3852e85cf013463042a7904e268214bc1ab182909960268d1d1a421f9462d42558062) (ReplayFast.packedGroup 6 0x1b1c9de82dd0e0609fc37c94cc8783464c66a85131b410e3e1848c14866b232c66e83fd1ab50c7e6c285351b3505f6175946f28e216dc07886750ab215a427583a7076602fc0be81bf29750a1e6cf8d9b050e3542184c1af006104ee0d78c148203534434a833481ef1a4c66a409786e2035a018c0970062005c16b85bd01ee0404a0f809f01ba137c16b809f01a6507c1638393272205ac4998055025348349f241018276025c08082f1002e00c41ef82d723ae1104094831f0b4e0c241ea835792862f0a18fcb43168a255c44a413b82020bc404b801700620b1c1ef82d70726475c220812902760c7c5c88b85171e1a4c051857b07aa4e443328812863f005c018809702020bc41c983df05ae475c220812902760c242bd83d5063e1a4c14588130cca4e44051809b01222ecc4448cb8863f0b5c2208bc28613025c5e0428b8d260b740b993bd05f20a2c55f413b85ae2d0c4278b39168a255c05187d527223eec47b412981ee2d9a080cb79002e00c416b83df072610d41d893b31cde1ccc74640f7802e23440184097802e1794018c1010062025c09480f70275093616a862281ef005c9f3809f1c4a12a473083eb031a03f468d80ef1b1a335420184d10b4e15d42ad85570ab2005c90387c51b3e0f54a42894311ca23bc400888b0b8e36646d085370b0e07e4389852901ee04946458920827700c460a8129812e00c4080801727ce027c71284a9240e0fac0c680ef035a04a409d81ad049a0c2418f855518590c7e16083f7035a30c4605825918550c260d685a312060de4618424d97e22fdc73486e508d223ac5f9883f0aaa0c245f4413b984e2fb461084690582531c6118555181104a60d68bfc81eb0f3c9f94097972e0934018c017028a2e5c00b8145012e3ddc170802f00620d4c5e08b6700eb269c478886905820bfc5c34031a61e02ec05f8f77002e0514170802f02022d940188b850582531c03a8bb0812f005c1708145005e040404b80f5134e2394478919310d20c7c0a0812881eb005c0a28bae812f005c0a2803106ae040436482e1005e03d40788141071e2d9c1608bc30aa204b43328097171d03d600b82e1028a00bc1e48101027605041c7814302d60d945b382c101ea49ea1c7ccf71716186c5e7413b8af2005c0a283570d920b8401781410276171c2988b69179207245c4438789a625b20bbc74f0b6a138c283813d028e05dc48c4101802e02ac5cb80170156093424e8017015600c4080930f263a3ddc05d8371089e2e5c00b80ab005e0b845b382c11776531c5c341038f22040a1bcc5850a390d560e28afc86870fdc2fa433d8f32109218ac5810c3d048e0a28122844f005411342ff8792123217dc1c516290bde16782fa85eb108c00442e787f20d0a165c93f00110b1e1ef845c84f30b2c4c04267924a0022123c2f1048d09563c893d6846b18242f9422780361c82080cb97002e0b84018802f07aa0404078814116ce0b045e18bbd058e2e1a080c017005e0b8401882270062005c01782e10af6050408084d903fd089e45688af2326465c18f8e69179100c601881af1b1a01260d78d9f035e089c00b8353002e19fc05183ed13621764442857d0b7a099c39a823503e226243b08cd50092171c6c3925d2a3d07c60a194cc809322b48c987d51b4100c60188baf178201240d68b968093005c0248b3b03e215dc00b80a307da19fc4d885d924b61e9437e8bc902820c7c8c5825483e3005c33f80a307da26c42ec888524b61e9439a81f10282040411ac16d05ea05ac07186be82030d5c48585c70c7e08d43ea88ff10d2095429b8b930202357212acb9902022e2211acb690a6e2d8a0f8c0170cfe028c1f689b10bb21e940a0813b916a21a44569193063e04a60948ba082030f24080412987922dc45c8810185821232024c02f046900c600b82f1005e22cc19e8b9f035a0f5a017c2e10225005e018801703560bfa00bc031005e005c2b88b50806304a40d5802f0f86040402483d9005e005c2b88031072605ac2228963024a04a409d866f281e204c472868d1002464c25c87d5015e2d9c20582d1242e479209dc02f002e15c45d74101802e00bc2b88bc2809300bc00b8571297a2f02018c02f0f8604a40d58017005e0e3c2de8049009a0b6417b94cd00b6117c3068101021e00c409d83ab025215c45d28e490442192c32781f1241a155416c857109de134c12a8279057e1c9213cc79b039a2daa12ad4cd024a18342d385bd17aa0a7c0e688e5179e20042aa8b9107fe066c057820181b6150c26f41f192fe01fc1c34129805e1f0c01780170ae200c4024884f009a080416c838f05ee533430683c100b6090c0f8822103f2192c32784d3241a1554a968255025214d45f98855187d09565fc8c47057e1f22121c2070859080610083a7002e00bc02685bd05a20e3c674845f001e01fc05e947928ce090c0f884de8487239c0f14201805e005c018804d0277479484882d9071e256417b94cd0c1a016c087810102be483448f85e7102904a62d281f902761e1c5fb40178252005c64f4129802e04a410082430b4e0b9c017839307c22eac024941f04aa32941ea8943189d095664d87b51899090e00b8201005e1e0c6534201802e04a40d58b508253005c17f4033848605b200bc031005e00cc3c180170da60e4ca0f804929ea))))) (q (q (q (ReplayFast.packedGroup 6 0xf5401881c502460aac34688e8819702dc0188281007e2a5c98780cb017602fc15c40b780620a1c140803f038a02dc16580fb152a0b8c5458aa12a5a1a8207dc2bb0062071416a80fb022a2c545898b170b4614c417a880e822b00c41eb83c9038a04540ba85c3064609545934175806207141f182f505662c8208acac5158e2b2c29885a306f103ee01882d507ae0f241658247057607148f494472902268c040808f01de007407d83e305ea2b0c08a85c706460a9c12e4115915a22d48c988690faa22ec93d40b780620a1c140803f29e20f5c05b8a9515122a2c55089490ef502de01894f107ae0aec2de824507820a4c05b811502ea0c24a9c87b903fa089433884ff0eea3fd411f885282eb2ae4554812d154d045658c8af7025a2b9a05bc0b71599033654281af160100fe01f80cd022a00c454b8031038a05d43f183bb06c626742ab84b1054a4bf4026910682eb00c4143820b0062103438682f5038a0f8c1f082cb15ea1fa40ba85c706462c9c1ea813b158e250c17d413b838a2c9c1ea83550a62250c562411580622a5c066803f0062071420683e3022a044c38688a914e62b6456a8adb15be14c409d41158062071408a80c3046e0d8a08ac031038a10342de811508864c3c98e80bb017e06c4169840d02f60f7c7db8347086906c62cf85b90e9e05ec24d83270f2a073c21f84ec822b00c420683a103610336066811486630de454f91e927ce02044938a88822b00c454b40cd807e00c40e280cd0fc60eec06183630aae049414089971cc20a940269107288e04540e28ad915b62b843398ace819b00fc01881c5050e0a04066930f263a008c05f833105a70b4c58e43318046041409180e306620aaa1aacb1309f22c5a198c567020a0fac34e89330cbd0aae2dc8330819b00c40e28b1d00620a1c06682ab06a90c261848b3286ab00c4169cb1100620b2c59082d3155e2c6c27084c885a700c438a42b3901e229455842ab806204140778b21023f11a458d40cd8062091c0e294ad23d2511ca4093e7010203bc1f182f507ae047c07d80cd158e2cb412ec8b71565033607d869f05ea0a9c066866528261f5c39986ae823f0fbc3a68413102e0974a0987d70e6a1c9c08f40cd854e033207dcac115ee2b9c07d8aac854f07142de8e5d0a620c8c1e48ac515620dd457540cd8a9a23f441787170dfe4734561403f8062033401f8a970fc60d8c15394f11b92536c4ba809911aa016c47382b303c6086a153c363018600c40e2823784fe08dc35c427f8fc612c201fc0cd00622a5c01887e306c6049401f828129e237241228ad7022b1a1c2de87b9038a0e1c0ad829f0cda239488e919305860d5201fc3bb0ac6155c1b180c3082e1f8c0bd8031038a00fc0268281048a089c1f794470556045495c88d511ce1a1492d40cd8062071414380cd152a2a6c54585a304fe52f454f948511da20b415383d5128629b49c18aa0854f0f4c4a18aa10f5a10e42978a8884ff00c40668a8b152a0a1c2de82c5152253c41fb83c9054e2a24337877b154206d43438a9f1eb2093c27f40cd80620a1c066840d12ba03343f08031081a52f40d8c27f05a62c645438b33036250dc55c42d3806250dc3ea869911ed09fe0188ac2819b00c40e282d30e9e4c3c98e85b9083602ec05f81a70c9a165c12282b9022a0a943ca80cd27121774248827e85a700c416994f1048a0f042de87b907ae1a7c591833d016f02dc56043c1806253c41eb8245038a47a4a23808101de0f045638ab301f62bb21e0d1e901020fbc01894f107ae091412385a324b619941e08acd157222ec1db43d788562af21e0c2f50aa22b0a169c031038a0c7c1e0840507ba0fb43bd82d307ae2aa40d78a6e85a716f43dc831f0d3e1f5447b9197067a2c041698a7687db2bf40d78a8087af0fb401883d7063d0f7653d81af15ed0f5e2d183c105ea496c332855115f10f063408b0286ab1bfc1aa438f95ca38b4587438795e22ccc58081311655056e55c8ab3155204c4553403f845e00fc0ad431f94e206bc55e4309956e2bc458083cb06e902de0e28abd15962a8c4dc80b7281d0a4e0e28ac715fa2acc59582fb0b8a2bb41128671057a01b2143c24702262a32140c64d006300bc00b82d708820f7c8eb8031035619240778c33005e005c16b844107be475c43891e5080222841c9843507e600c42be877911ee30c48cb87f707b631ac0c3866501024e42017c02f035600c213fc6f72a4504ee2be8292805f04ec017417d8d26368209dc2d5002d01261ca8f26805f005c01782e1071d00be09d838f002e00bc987931d0d560d4c05d80bf02720dc40df80dd061205f422781111b3215ac018818101e601241c384691b1105f62b584cb263a0dc42de84df0896367c19d880f1b3104ee1c780170276028c0188181005e0bc4088800102fa1ecc1848cd51b42005c0188181005e0bc4000817d0afa361418f8cc2827700c409d81f1061205040188017005e0f4c34f81710b7a0f043dc83d7050e365c6a78d910d264ef43819121050209fc8c390730ec643b2143cda100620a1c47b919712f10f5e66e8cdb19a626a414343c1861226244a280310afa0f5c1e085c706770cec6cd43c1878222b21ebc01707da05041848335005e496c3328cd51b42251401883d302e21a4c28988f911f621243e78d9b1aa2) (ReplayFast.packedGroup 6 0xfd41ea842f0616152411540fb802e34f206cc0171be9033600b8ca28163005c6b8408d8cde0eda033c017185d01462c086e5094212bc38f404d8cda19ac63d403f802e37fa018c01719f100be00b8e008047367400bc017035e00c453e802f00a2008c0188017035a0ca401f8287022a2a3201fc02f0062005c0d6811300a2008c026803f015600bc018801715862c7455782bd047a51dc58d94c715d101360188947002d00fe07d8031164100be02880230062005c0d6841f0b7a0134162832901f61a8c0558a8d01de023401f4017802e00c4028802f009a0332017c03112ee019a00bc031158600bc0188067002e02c40c0816307b605c406c8aae816304643b2802f8062019c0c081ab1516046401780510046005c3ea88f7232e31ac4358665023a38da017c02f0062019c0c08969160610345668163002e0f6c0b880d9023e2ae200bc067006202c408c876527da005a08fc2d7286d02c60c085bd058a10c405840678062019c53e411d81460b5c1c8939080cf019c08c403180a200c208acc6315b5044e54b80cd98c62c72017c02f022a1f8c089402f823e1f843a78051022a05ec2dc930f005e008c1dd804d063e0fb438981c1121251dc2ed80cd026e04740d782c114ea531c53f411d823a2b8a09bd231092a3a449a3411d85ba29dc06682f100a226bc57d811d04821b949b09089066e41e2017c7e100a200ba08fc05100461a8c08a803b0691045608f8051027502360288031011a008c23481cd022a11140fc411f8fc20466028817481f701440d840d980a201343a3829f044a23948a38b1d28ee2ba200bc051002e2c82033c051283e008a031c1e520d5014640e87a3123601443c785bd0eb20adc1d3806300560712031c0510f1e0adc1d387131096018c033835b0c6a535a033c0510f1e212c0338b970eb20a5a033c59d1cc212b2028c7a31b361e3ca1780510f46246a028c0510f1e019c9a580d90f3a2c8206cc0510f1e129c033c0510fc6019c3d1829680cf01443c780670f461e7406c8a7726962f0206cc0510f1e129c3d180fa816325ac54f4051903a02c442580670f1e16f416287a3131e2af41a98fe918922304987931d00a22aa44df8ae30e021a34057812515f60ff406c40b18f46019c41d80b11829032e31c832481631e5c42580b106a63682058c7971096019c3c78da10a0a4c7405881390396044c17880cb172d03ee0338b9681b3373441b92da8197363460a8c7d1b32346c624931d21d21c0409287f4816f0d7c3a2835d09460ea41dc921b04e5016602c80d280cf1e3ca1780d9131e02dca2480b7036a019c06c824727ce032a06cc0b727ce019ca24940d2896032ea2380ef0f1e504c8f480810cca393436f87a32a2a3354282833b1a36366463e84e1057e08941e884f70e22094a05bc0b710f202dc21b870a816f1e3c05b9091122d02de3c1884a80cf02dc03394490f1e504c726861307de10643a781791e1a0d640fd86eb1e124ff49aa9241232a511a033c0cb0f42019c21040cb8f1e18b43fc40b7816e1e3c3168916816f1e3ca098e4d07de16743a680670c5a05e428285bd131e06443758317288e17b407e83e880cf1e3c316818f0fc6263a026c03100ce044c56b802305420132033c023006202dc03380cb074a1a8c077811e8197019c3f180b70416032c0ca80311635032e0118593039e019c20d85b90e9e14140188af901964a3403340cb8f2a12543d68edc80cf008c01880d9283e2be405b80d900461a8c07784690062019c58d80d9004601fc31580a119d20ae2033c0b701b2008c35180ef08d218ac1d380ab283e141401880fb0196132c26c819f024a019c558824502b5019e2bd81cd0586019c0ce40d9839e02dc17880310416065409b83bb06c615842ab817504fe036408c8aaf029e2ba208cc57b004600c45948ab9039a04620a7d1c7053d046608c84450dbe2aac47a838e81b309fc011803101b2053c26c8ab1039a2c1a0a7c36300fe113c0a74137816e073c105817107aa15ec011803115f22c8c561887d11ee465c14f875f155e19941ef82d7026e028c13b8ae904464ef2105c03114f902de0118031016e0a0401884311641036606182d101b1073e018850e83635124011417580622be20b1c247050e06ac539413b8062251a08aca99035a2bea07dc0230d4603bc0508031016e11a406a80cb84c22c6a05bd4491641023658081ad153d00fe54481ad1551008e01f87e1019600fc01185a7032e00c40e2808d05f6058c5968b2b059a091c563896f15b5023601f80fb059a03ec01880cb04ce008c2d38247011a2b545708811080e13446dc877b11fa2a9444594f10b8e14c456c408d8062032c133803f004602345608b19162e0f54081828b155a04dc573408d81f6032c01f8031011a02dc5998acd157222c44b082da816f032c01185a70062101c05b83d5022a250c55185fd15750456204803e816f2b2c3bd8ab6811b03ec065803f004600c409b94f1013e02dc04680ef022a2ccc2348b28822b099c2d38fe509a223f409d93ac81f7008c0188772819710c401f40b7959a2aec49a8ac4807f00c44c38023807e0b6401f82cf050200fc15d8031038a0a1c05b80cb00462a5454d8a9105c62a2c2d183c90661008e01881c500460f8c17a80fb06aa2c5207dc03105ea008c0e28b2105a6)) (q (ReplayFast.packedGroup 6 0x6d414081a9063d0d8ea66860d1262222218dc31b125a1acc360917083d319ac0e741df87ca07a40ef8ff086bf0ea4887435d802e0f3c9f54017802e3d7a1adc01709250d6600b947a8007005c00140a9802e02a2004c017001106f600b81bc845b005c1164357802e532a1aac0171b010d4e00b8c98869b005ca0a4347802e52da1a0c0171e050cee00b8ab4866f005c62a4331802e2fd2193c01715910c9600b8d0c8647005c26a431f802e2f4218bc0171bb50c4600b853a8617005c29f4309802e1502183c01719990bf600b8b8c85f7005c68b42f5802e355a179c0171afd0b8e00b8de285b7005c61b42d7802e2c92169c0171b490b3600b8d008597005c70342b9802e382215bc01719590ace00b8df88557005c5e542a7802e36aa150c0171c1906ce00b81b2853f005c5a04297802e309214ac017181d0a4e00b8c028517005c60b4287802e2bfa140c0171b5d09fe00b8d9284ef005c6324267802e2b72131c0171a85098600b8d4884bb005c6a5424f802e2bba123c0171661091600b8a828483005c597423f802e31ca11ec017196508de00b8be28457005c6414223802e32aa107c0171739082e00b8bd283ff005c5da41fb802e2df20eec0171789073e00b8cf0839b005c5b641cb802e341a0e4c01719b1071600b8b1e836b005c62141b1802e36c20d7c017188906b600b8dee8357005c708419f802e343a0cec0171969065600b81dd0011035e06e80d5059e035a0c7c7510ea602e20c3c4190621060e1d3938e82ff483402d8cb882f3015465c40518b121d1c0b8805082eb053c0114163802e3c1c0b183670352303a0b1c017095639d20a7c017025a01dc36b412f802e06a45fa412d825a01dc00b931d0fc64c3c05d80971eee3d34001812f072a10ca097c017263a1f8c98781391eee3d3420d817b0e9e000c05483f1025e1774907821e8283005c61e8c451fca2fd2096c01700ee02a43dc876b025a04de00b86d6825b005c0018137028234f400b80a905c20d8c0618125027204fc069850319321a1c88e82c3025a32d20a0c01728f61a7c1319120826f005c1c08e1f28f61a7c10791208263005c5df412d802e32b40988c72811b005c32b407780ea1eaca08858b0abe22ac0f7874f02c642fc20d931d1892230476e81390db619841e2813b07e101d603a80770b1e1ec428885d30b9e136c26e856102ea02342e984db099606a460f866f17fa4074615408d97862ef45d787990cde2e945dd853329fa45aa03bc07500ee023409681371a9a311c0a090bf03ce360c6888df106ce0bcc043866f1c160edc3c783be826f0b0c3cf886b11e221a409b84db03ce301c17f8c1102fe1e7c1618171079625240798bf8826f1e7c43588f110d223b4416866d0b120b0c0a7813705fe30a40a08d6a829f301c69b90bf0a5e32fa096c075035201da046c07500ee1e6409681a9029e351c61f8141217e079c6bd8d091bd20d9c043808c829f1e641fd85890cda12ac4358c2d1a7605040f38367026e359a096c1a9029e1e641618d3f025a30c40a08d72829f16a43cc83fb0b1219b443588e523263f947168779029e04dc0ad84db03ce10040bf8c0a82b733ac85f8c1e829f2ff40a08d1480ef2f0c5de8077029e079c59d414f9676050485f815a80ef0b0c3cc807709b62de4096814f02fe2e1a0a7cbc116ce19b43b640778f320b0c2d483cb16f204b403b8bc1175e2e1c33689a70b0a0e04472881323261a3471a870128b901de1e58bc1175e0d5c5b3407580ea01dc0a78511035230b20a7cdfd029e06a40c187991a7637ec6168cf71be6050416087cc829f0f342c581a902f2053c0c1d0bf1859053e1a6814e82f3079c616414f829e132c6fd8cf7075a37620a7d2b10b9a30fc6118bf30b42250a03bc07500ee163c3d885d309b6173c2b084dd02ea14440c1818680ef01d41e680771a82053c65b85890f3e06a45f38141217e079ca9c8c7718b212641b382c127d5053e03a8077029e04ee85f834f0282183416a94cd072a04ec09c8121086649fca41414f835230ca03bc075029e05e40f390bf02821e640c888f7232e063c0ca881b00ee31d20cac79918da0724626418f8f32050485f8191031e35cc03bc79900ed06467f28500831f1e6447b9197134e39a403b81e7028204ec6b24179829e0f3469f81e7217e16a465d89431a61053e0bc81a9029e2f7a0bcc179030f06a45ef41798352061c0bc879911ca464c71681dd1815061e1fd85a90f3206a4200877911ee465c0bccc1f134e30c20bac6f311b24fd20b1c60d0196533209dc34f0c1a0b54a6680e3021e06fc4d24075827614440a090bf03ce058c5e78b7b179a2dac5d9879900e9058e0f381410a2242fc0ad8b8117aa2ee45b8879f00e9056e2d4879902b60f240b18175134e250c47291b316bd05d63cc8b8f03922dba0b1c799170a07245b2415b96fe2ddc1a08b5c80ef01dc098413b977a2cec09d8b510f62174c26e8857030504ee09d8b51029f136c0ff413b96f204ec5e0879f17860a545a881dd170d04ee5d78b7917822d9c1e485ab06ad04de47787d111da20b416183cb010e4cfc0c382fd073d04760b9830681e7093c255405181e6138473488e511de21643e8805121b1046600b8dc0822b03f409e8164814b0fac95580a504e102563e283eb2312063404a88d28227) (q (ReplayFast.packedGroup 6 0x1940e680ed064d01960178065039600e419b808d0f3e014c08f886b11ca464c03684ab064e0d940ae83071c5a067c03d816c80db00bc029834102ba0c9a032c08d00ca19b402981a1034a1e7c1e7811f005e00e403b8747048a0c9c0b8858910d60fdc11293eb11ca1fc44189477049e15bc197824710ee0d0a032c053034200e419d40538072019419d808d0cda019408f80a900a62634017803900ee0a1c193826728ee0fdc112806d049d01960298003007200bc08f80a90d56026a029c08d023e014c032879f050e0a740ba4065811a019408f802f007201dc05d8175017d030e1fb82250cd20d4205fc3d9064e0914133828707ee05c407940bb80a60a740e2406580a6047c01c8065053a0cea032c22b025a0cea029c0a900721a1c1a98003023e00bc03b8197001200640ba8473205206040d988090fb2026c20d85b91eee01ec98e81a723c6235c83e910121ba009c029806481371ee43b583590d3e02fa01cc02f011a047c0618039020a026c05d80e9029e002205dc0c300120b54a379471074e0ecc05d83628137030c0918091013604341b8800881d3072413f81b1054e03a4107410d823e02a401c876b0f720b5401783590d3e4484181810c82470f9408f80a900721dac3dc80c305aa00bc1ac869f2242074c086887b071a0882082c1450186002201cc0c305aa02a40bd874f0836041409c931d02460fac04f8039029a069449482ef038104e6061811f00121aac03d940302e904160618f77001100e601c810481870b5405181c502220062017c02f019a030c17081390146002209cc2d501a5036608f8022805f047c01187e30272023433683d9023e02a43b580c3058600bc06c820b035a1d7c4788869053251cc076834d06b610ba14cc7e3048d06b62c08585057211140d640d9877616843f1813918c6023433683d9023e02a43b580c307f60acc06c88e523264fdc3bc8e2d0e021a3414c80b081b3269c3af83170b02111406c402f98c6047c05487e30ed6030c046886b11ca464c01781c5056651cc71680b0805f1f8c017411f8152047c01f42eb86d631aa08fc37505d6103408f80cc85d70cf405882eb0f222064017433d881a0f6c0b88747067a00c41a488e5027e21aa1a4c225228e253407d433d98c61f8c159802f0f224e9a175c2eb0062387c0e242eba8ee0acc43588e523263f94946802e85cf137406e4285840211dc81f420183be07c42408475206507c6242848308f1077e2eb8c13090e11f489b41bf8ab24e6a0cdc359283905f68bf91790d6a457a07bc0f702fa33720c8c2e70335056ea2781438652002203bc07704560b0419b403980720d2209fc0a9007e1e7c40e8022827700c415f80cc827300640e240bfa24201dc05f410d80460b0419340bf866e067419e822a80ef0afc16181c8803301dc00c80bf0f5a106c6ea8003088102fe306807ba61e02ec37d86ab021a041c0ba40198032050ca3882eb017e02ec275890e803301ec206894d00ee01ec00c800323ae0eac30694cd01c604fc01d812111ba0802078d4670a06137a03dc0e500ee02a43b587b901e205d40a2829d06a61a1c26f807b22b903c61c680f102da46ac0b580e3021a04fc1b888dd0a0649949ea867881e301dc054876b0f720e3407284df050a18840b5407b899e0c5a03bd08700f6079c03b9247032101de1b780f1077a01da04bd025012e43f424390fe812f11f423f910a80f701ec3f6807b217e16cc0ad838e80f707c40f3807b069e421c02890bf01ca05f434f846b0a22367c343804d228a459c23e904880f7079c671834f217e01ec987931d0a2202ec09c8097037e1eac2e985e303be04ea03dc07b210e1444aa68d9e80f703941bc908700a205f4671936b072e231c4649193232e36342888d9f00f6521440d81a116e50e5e0728379210e01440be83970d860e7c33585111b3d0e7e8438d8c872f133c6c6407b9b1a133c33586c31192465c40d807b173509563f6800881cb09540728b0484ab04648438d8481cb07c408c81e70a22014407284cb1b8636d41e782c104aa0eb44838dc481cb046402890ab0ba646f43d58db51b8a370c0728dbe86f3192c0c8c34f26d642fc1ca860d03ce48a410e836d258a1d020adc7ab2139014602890bf158501461cb90bf19fa079c0ad936b217e331c85f839f00a233543cc819119ee160c0d08b6719760d9c16e936106f1064685f839f00a233543cc936b032223dc8cb89a706f3144467d40519c8a230c00c8cf719f62d9c2d4879100a20de465d439fa17e079c1cf858b01e20dbc4d984c1077a01dc66a439fa17e33d21cbc397217e2314670415b832e056a1cbc397032e1eac1cd815a872f0e5c85f85b30f56427467a4397893a11cc85f84ef071f1eac76e85e908a10e1e054823c86f31edc2f84375803204c2131c2610cc6098a180c359102509962f392ac83471264337826483272d3c3368bb6803b25445ee866d184d006600c8301034a000c4af401987c2006400e83750326155c93780cf15e900660d1838725ba006405f871d06f10e1e0d1808f01320dc41bcd41f0011068e20683e1031a064c2ab926f034602ec273810705490dd618083e1072e00740c681930aae49bc05d843d0006037200ec3e10132023c29c801c84531d049b4865304510c7e0d481fa826b386430281348503) (ReplayFast.packedGroup 6 0x30e24380ac8177435407440b78716076a04cc41f029d025e1ca906a811f0b54415406faa720cd2028c051005d012e02580a88093161418640398e5e0e72018c60f0ba900ae0569247012d004e01c803105ee1b74009802f058a00c418e85b50e2600ac13d84e300921fca015c6dd004600ac037810d016101be0178395011a004c018943d0f1e00ac047806f03ba0bf4439831480df00bc04681a900de058a047c31f052501be061829480270234018831d287a1e3c34a802f00561b740378013016e023c04c8166811f00ac018806f0dba00bc18e8695287a1e3c0468013016e0e54189808f02cd02de0548287016e02ac4c140b781ca099c19d82d7049e0b0c3728112812b50241104013863a1a542da871302164c244899215002501be17b8031815200fc018802b000616d4389806f0f1a02541f5809f1cc21a742ac8288812b00ac08e813f016e042401780bb002e025416081a903f609640ee409583520732037c02b006201bc08e813f016e042405d802f0dba1c4c090809501f6018204ac3950766000c04f871b0306025408a80dd0fd63c9c26f41218006028c0c18665015604e40a182c10241050e1ae8367063d04e62c0858903b902de0158003015200c403780b7016104760158003015200c403780b701761b74085811d01f602c208ec06f02ee042c01786dd00c103ee09089a711e221a409f82c105fe03ea084c02f00cd030e017802b05260d9c16e871305b604fc18a936101de025414f40b78e261054482814907021c8c46d80b70ba101be36e802f00620b14055800880631b740118031038901960548240806302a4018823d00ca155417940318dba01dc1ca802b00061c4c01882770aaa04241b3823e806300c4017806500de155414a406f857a04fc015811d00de030a08ec55505f501be09f811c80cb00c411282bd072a00ac05492e5005e000c2da8713065a04241b380650526042c18f4065872a02a4032889910be13a429593470ab215b40a3806f241a247c46f4065872a02a40018217027e098c03281c726c5042687890f9204208b487788991c92085a005c9a7027e0d4c00582e2805700e401781090dba00ac1624109a80600e436e802f0272042409b8022827300e436e802f058a00e436e802b805e0f9c0158008807317ec3d58713225600e446291c511a502ee36e8022817313740df92e7020e116202fc4dd02d605b406b836d0c5100f673381f7017100e62d780388043008498584890406036a010d30b0912080c1038021055a00f418d892d027202ea01ec64726ce017c9ec802105460aa4027803d1c421874323807312fe050c0f1826b1245050e172830f2845022e04586e680e7146c28f850c80bf050c01e8e212616122430e820300420aa4151830f03c625fc027881704d20372010c64700be00f4238930b09120814101889900e6008406482e902a501ce03980dc82870814985844501d504e649686ad0d6a445a075c16d0011039e07380eb0267059400441298066037208cc4cf015903cea1c8c7c81cb093c1b3826681af124407980ac818b42fc01740c38cda030a056c0e503f101be39f86d50e85014e2b185ce806f1ec437993f5026606242e9401b872a050c08c8037031e1134094834b00b648340628143023200dc0c78447089a18541d7855d0696016c104920902aa006c8c487c7207100de01b8129041a050c248851f09ae002201bc34b041a050c24880530252146c28f8037098a0824088405382f64bec7104037825208340a184910a3e0464104834b00b6483409c80a9006e0eec90581550036035c06d85db05520a8c1e2818b07c2228c0378052806f082406e8129041a050c248851f023208241a5805b241a04e401b83bb015208341a5805b2416055400d80ad045e036c2ed82a9078a0f7c13780538f721dac0294143841a050c98580f2828707e41a5805b023248346318128823304a410684650c8e191407981f90b6e14942ac85b70b9a046209cc1290dba0e54094834b0412470409685b500b6036c06e85db0ace0c74075885e825b00bc1624129a3fe0834248812906960e540728158825308340794121839207340a781a90d560cc205fc589039a16042c282cd1c3a073a048c2d5017e463c1d9925f05920e1416a81d3239e524c44180a309be024205fc3932402103c1ef8bab0d3e4f24096840d07660ec416a812903aa075c05f893b0122048426c80a32955024616a80dd01b6024470a4121926e54c40b540bf85aa193c32a872d02da05ac0718121053602e43de84df017e0372096c39324020ecc1ef8bab058e02a416a827104e6028c499817f042d04a61c982d5013e034c06e82c7095202a4055939109be24cc0bc812881b3137406c4123837a09fa036c18100d9047e1e783d9045504361b380fa80fb01f41e2410588320a0c15840f383be08040f88285206103a685990ae81b30b9c05fc03301b5018e03183772755018e1bb81f300c60b44396821e8177444c353911480f7163c054406386f6018a032c66d04c1018e208893d1755014e0be86a50d4e1ab48bb40398a46173a017c0d9038a047c029801900f6023403280390f3e02ec43588ed105a1b9c0e388e510620fdc2558365044a00bc1ac8063068500e601c80cc80f701eca0140bb8262014c076806d82860912032c053005e)))) (q (q (ReplayFast.packedGroup 6 0x164427e857f020e127c0228889044e15a442f8083043a4a243a087010eee23e44248825129e358a002c08500061374002810b0cb5001616a80030a7a1a1c002808509ba00b416782d9002610740b5813d028e16bc044858b0f12117ca1484e307e2217c041821d125e013c03e8572811349540754085800603ac976804924a9017e01682d500bd020e911872d0a4901ae001802d0f62012c2e988a701a200dc0b580eb23d2032a02fc04d00a300740d4806a805b000c0168083238100b601680850f32017c0418051000616cc16a91b5001216340cc92eb0f6212946af8aaf1636031c59040859646017e00c80030b66135c02f40838106000a016c003005a020e26d84dd0032002202fc65500bd00b600180830caa0064016839b001100b600182d9018a1954190808501ee1a7c028878f03ce00b2041c00303ce020a016c2d50d0e0134016811922b102168e0800280d72d443378192809b0b6416a804d1b3d011e09f83530d0e01dc88e4043826e008a010c02101ad00c6a3380d3099602041284027a10e0712012cb2304aa071200dc3950441001e0038221202e42b400d90b7045a42a424590ad202e006c85b822d2152001c042401b800e405c8568217003641d401380250061009e00388828037001c10b801b01de05a40048883004b405c85687af1de202b4074806b215212ec259877108dd001e80b90ad004a030c8578731202e42b401280c3215e001c83a801b211a42dc285820d026a0cfc8504025804a42a42459017000e41d401380252152006c8468043215a42bc244806b008e142c0b787db243e044c27886b5017642d404490b0808f405c0039075004e006c8468043215a045444e87df02dd001e01290a9202e42b400390af018612240234073872a0022023c007215e01ac02386bd0e5e42e2023d017215a001c85780c3003642342858115113a1f7c80b85f7215d001e01290a9215a405c00d908d0f5e3bc402380ad006201ac30784b7007612cc85a93cf08ae428427792d7000e42dc28586cd0c620cfc18885f90e11011e012848b2151009680b801b211a010c85680e90a1208b408a90b7112e49cc086862501d9006e00d90af202e42b40129017003642bc24580b32151009607493cb2151006e084801b117e0d8401280468037006c80b90ad01860424222864b0f5e3bc47f786010bfe42d4858886d097a01cc25a84c300d64e1c19c80ba8037405c85680c30c96189431390a92142122400d4025a02e009482b84bf0bee01aa023c89b06c2405c85680c30236428408a816f0a0a47fc02390a88237405c0c290ac8213405c85680c30c96042405990a9091201ac08f90a1023617fc85880bb0d7a047208fd017215a030c05990a90912192c00dc01b044104768e190b88213192c85a86010212088208dd017215a030c3138fef117e0d842fb4109821242a480b90ad0186122400d90a10c4e3fbc45f83611cda41d40b080088213405c059d0ad016603a2076c731215d02ce076845b215a01ac06b80b30c1e00ec14687d90fb6220490f811309de116424e811c8167011c8569075004e05bc3ed921f016642d42788112816702cc22d872901ad03b62478047215e189408488750fbe0a32059d0ad045a42da044c6590235021698582168063030c01890ae80db07ac06d402d80da00b2041c00900bf000c00c839500bd01b6001800900320e54024c65500bd00b66ef8c1f05aa325415d85ad05b200b4024876d1b1901260dc83cb1b3e012c68c402d844a1a4c64988f7232e47d40b984050e920f64081814b0dce23343dd875b0b0200b4367823480731a4c182400b8b5e162c2e795410e6a03aa001c0a9007e0b3c001800b00720dcc0ae8153029e107c0a480490ce20182024c13f029e04e42c094b511da20b420f800b000600e40ae837302920aec0308153065a0bc42aa8049035214bc19840498b020d741b4884d244e52d4476882d06ae1d1c1e581cd053e0aac3ba86e709c216ac04281d1009209243018ba280730524004400b829204fc00182d505760b64005808d023e00e413f822b051619c4a0780c511da0724416822504a6048c076806c8073002c0468149027e000c16a802f052e08dca0782cf11da0024198882d0a5e1dd418c829e80170b640a4813909de04fc00180a905aa065c0a9815508060d4c0a280390dda0edc4318081232e002c0a1828080730aec16a8003027e04e40a482d902a605540a280a9007e0f2c054868706a60894201827d02e613bc3a385810352002c0a888e511da0204004883103761fc441692c30dce0bf40ff81c7005a0b7c199832f01060224148803901661a3c423414581520d4c6cf827f0b020f643af88ed105a14bca0b8145041d055616c8003059e07240d481cd036e0c9a0a8c1510ebd054e16a80cc829305240a7c2d9004505260a48136829b06a409841498652000a09cc00305b200bc0a4814d05a60ca409c414d85b2008c0018dc9026f00bc09b414985b20b3c09f800305aa05246e487890259052601780a90596088c16682d305c604e43ba81458102050e9618008810f503c3388087298504e60ee81a905b5046e31e811a8243162ca4440538ab6014a08ec47306450456239830a822711cc184410d88e6118a084c47308c102b624180ac81f711fc05640e988fa02b2072c47b0159) (ReplayFast.packedGroup 6 0xbc14a81a905e900ce05882b3000600041ca821f03ca1104a0c803b17560eac2058091044204fc0178033035e067412e8355025621ac16e88e51002211491d8345015e1c042148035012900ee09f802f015206d417981ab0542098416e82f8806704fc0178003015238b42d488f711fa465c402886b046e010413b80452475001e0e28013005a0e4c00180910002192444980070442090c96294191c91001e0008003127500060e2803b000e07cc01d8381000e00f432a813f0002194c02b802f000646bc306803325e607b406e82310192137c24b8079097a4f5422b873f04524b5c3bf93c0807b00ec1c086550006034c06d80b509bd00ee003863b007a0e4c30694cd0caa038c02d920d007600cc078403b800e18eca66805b0c1a483400180d3017a00ec2734041805e08dc11f812b056d00f6003803d03ea0174017804102be038c3064041800e08340b5403d800e083431d920d00b605aa011c02f01520a02003c06b000d005e0548387057e0c92003c007007a000c0548739002e011c03b8023072a04b2011c13f000640ac05080dd01a64ebc26c910301d2444200bc03d002e0e540324017807a001c1b280170cca012c09880230b1204fc017835d05820102025c60b0426013a00bc003002e027c1098274802f0d9400b8213011d005e098802f0046005c03080410582012a003c03d00a2194c1098007011e09e478f819507be00b439c806f025a01340114007807a084c028813f005e000c0548067070e01ac6cf82c3000e1ce488e835304960a04050905e80d70e4401e4067807a019c035406f88320402035c3950675019e01e8051027e000c3368067223a0b0c1ca8391050d019e39c803c80a3182c00180a90426014420c806703ee186408287dd01460d7c39c8737249d019e00180a904ca1f9c08240518c16000c054805123ce1a0c32e943b00d50146028839100590146405948c807b019c0288003042e00f430586550c9e01bc136825b04d6075406e80d312fe137c33b867d084e0bb420c802c80df000c054854f25f21f9c32e810500d71fbc016406780a2000c10b803d0152019c32a806b04da026a035c0031c820372033c0510006085c01e806b04da2ea406e865500ce137a035c003007a02a434386550e0a12f406e405f9ca2022c02040518006085c01e80a9087601442a792f90cba50ec3d680a90d0e507c09880030cca192c32a835900be132c38280dc80bf04fc01780a90d860bac46381b5255206aa028c003042e00f413681d51d0e0372027c0a90a5a08cc126403d8006085c001805f03c2014402f80030146034c06e84d900d64e440c180ab0c220754327804f136225fc1d4806f1cce00f492782190536469a037c02d0d6204b2027c067005a1a7c027882280cf02ac009806680d7000c0519391015602a43dc873300260f0c033c1750259017e32a8e49262646ac0e2405d802600b2028c6552451013e387948e805b023401183cf038a00bc00180a9027e1ee4027809b0d3e00b41ac82c1033e0cc405f88130cca1adc0f4808f0336074c10983472261013e05487b9011a008c0e2802f009e019c09f8003015206a409884a9019a19b488e868704ca029c31586a324260e9c1d580fd12fe0ad2027c02f00ce008c16181c5019a12a40a6404d895203fc04c404b8b0a04fc07a4049818643fa022c0af07a605c416e92bb0e0638b48cc88f703ca0a3c8cb82af064a21ac19b402d8d3e00b2020c12f039100de00180dc805b04fc1ac9120805316bc28c801f09fa255200fc78f0b92245200ecb75030e3d22002c0a101b9000e016801d152e0074001800500521fb4591801f09b60284320866502b60b545578ad70eda0b3c5614029805a007454b801d14fa06a400fc2d915f20076002801d0006136c00f8093013a1e2401480d70caa544200fc00309b61e242c692eb005a0b5432080d5006e08c400f8655009612441329366806f000c26d80d500fe030411d4029a8060e249678666803b000c002858d09b60b5400e92eb1c92195406b91ff012d007600184db0ba61fb46e3858d25d60b6416a804101320074325935d059e085410880f704be05ac09280370e661ec40798d9f259a19b4014403785b2000c3f680f709b6174c3c78dc70b4200b416a82bb0c82035433280af006e06449828802806f2fac5ed825718350076001858d09b64bac06b862129990016002801d000600241be804928060df48d59254803b000c00281ef0012001400e837d000615540758075024e041c01b8452803b0df401b801c8053459c89490d720924514014917a806f0124001401d86fa03ac01b9255235e0df4075855505b20b5408786212486007400a403786fa03ac8d182cf0112070c34f8003006e193c32984e503fa08e200ac015008a039407d9040808b40d4061913c802b41148b180e9228100160398003001200b416a8005008a13740b6816b009a038c31c80d702be183c1b6801500aa02e41cc4045800a0024022804d805a05ac075805d022d011600480eb000a0b3c035945705aa1a1c16c80450d3e017c92a8789013203dc8b3914501d24122022c0030c0e4952002c005001100766c6866f18f90016001802d05aa14f4002804d00a20b5401680030a7a001400e8013034616b40268085019e0b64167806f02d6051c09280eb0b5e)) (q (ReplayFast.packedGroup 5 0xd40ab80310e72008a004c02d005e002400986530c1a002a009c0450006034c016802f0026011400180d3005a00bc7a4922908aa01c400680470461004e156922904350026022800301a60004016803b0d3e02f406081c300110006016802f08a200bc00088e7005a000c00987190035004e2f38006800317a42f380330026009c00e878b074e000403d80e08003004c013801d076a011400180330f160ecc1d3949f000200bc0168687003500062f485e7005a00bc00192ef25ee11b407c80008037491c00a802a80273d240628033008a00b40178003248e4954229800f001a49440f68013003e007400d832b0265004e017802d08a600442f5801309d9012602580e90091012e81180e5204d011e018821b0442037c9064007808a00bc0034041807200d42718046801711442ea8455026603ac0058040808f007c0114045a362010e002801b805a00bc00d404186fe0a9200dc0032452006a014c63902be114c0738040802b005435786b70d52450c0749046800300a4000401f803e000200ec01d0001002e005800080830484000403f80a6000201ec0d9000100ee3038000807316bc00040358b160002019c5b1000100c62d98000805f1374000402d89b60002013c7ab000100962e980008047173c00040218b9a000200bc58d0001001600b80010012136c0018004802f000400481e7004e0e0a003c46d00060162000c1c5000e005c0508e1d0006044400083952626088200bc395000e00040018221002e37249ec4017800600041108e49000e000c1f5809f29e21f140c680d301fa0e540b5805527b20292003c007038a010c1c08131000204fc00180a900c615542208091002e06ac0cf819d2772022a00bc0a9007e0244001844100c604fc0178017028247f411b40178b12000c9a183c701221104031813f002e0cdc3368300802f040c0664007800e005c01280270ede00b200bc1310002000c1ca821f044207940e3802100461104048813b002e04fc01780310662072c19b8307033e0be41d18dca806304fc017808b046e08fc0ce8039056d005e01780a9036a0bcc0d582a1002e00e419240238042000c1ca80010442071c0ba85c1004604c409f802f00bd00860018001072a087c1108021038e04c409f802f0066008c018828b0132013405b81d9046e0b0c043878900c2136422b4031826200cc0ba8131006600d4011800100061704018803b0586033201dc033000600042e08589072a04fc153822b10d6239447788010fa248ec0578429010221cc5694031800600042e08033072a04fc0d482a7045621ac33688e511da200441687cf247602bc01840358262) (q (ReplayFast.packedGroup 2 0xe40364001801200bc00180010bce183c30a8007002100060048003000200b401785d508aa003c006800b00d251a401f95230e66004600a80490d5d002e0228003005e00b422a800d03da1754000804101d604cc0058019070200a2005c02d005e175400080450006115400681ed01d6004402080430266) (ReplayFast.packedGroup 1 0xa0e54001803d0002000c06d8001006e002400380d7004a000c39c81290009002601a801727d1001e00080030042)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35234 : (runProg 6 (evenMask 217) (s35234,get4 s35234 0) p35234).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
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
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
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
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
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
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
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
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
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
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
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
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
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
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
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
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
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
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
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
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3899 := (m.poolC true [11] [16, 32] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4323 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4641 := (m.poolC true [38, 61] [16] 0 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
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
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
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
  have Z6025 := (m.poolC false [3, 63] [12] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 63] [60] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 23] [12] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6401 := (m.poolC false [18, 23] [12] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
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
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6473 := (m.poolC false [23, 53] [12] 0 0 (by decide))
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
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6513 := (m.poolC false [27, 53] [12] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6515 := (m.poolC false [27, 53] [60] 0 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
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
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6637 := (m.poolC false [43, 54] [12] 0 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6673 := (m.poolC false [53, 54] [12] 0 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6685 := (m.poolC false [53, 63] [12] 0 0 (by decide))
  have Z6687 := (m.poolC false [53, 63] [60] 0 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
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
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h12 h16 h39 h56 h68 h72 h80 h84 h98 h103 h108 h124
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u34 := (R u98 Z1712 98)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u120 := (R u56 Z2840 56)
  have u60 := (R u124 Z3052 124)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s35234 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3460,Z6700,(R u1 Z3 1)⟩,⟨Z988,Z4511,Z988,Z988⟩,⟨(R u29 Z1566 29),Z5241,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2524 49),(R (R Z5831 u39 39) u103 103),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z247,Z3691,Z7264,Z247⟩,⟨Z1151,(R Z4915 u12 12),Z1151,Z1151⟩,⟨Z1835,Z5458,Z1835,Z1835⟩,⟨(R Z2781 u120 120),Z6094,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨Z489,(R Z3899 u12 12),Z7655,Z489⟩,⟨Z1323,(R Z5010 u12 12),Z1323,Z1323⟩,⟨(R u98 Z2182 98),Z5567,(R u98 Z2182 98),(R u98 Z2182 98)⟩,⟨Z2999,(R Z6376 u108 108),Z2999,Z2999⟩⟩,⟨⟨Z671,Z4234,Z7846,Z671⟩,⟨(R u124 Z1449 124),Z5126,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u45 Z2335 45),Z5701,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3246,Z6528,Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),Z3505,(R Z6818 u68 68),(R (R u65 Z34 65) u97 97)⟩,⟨(R u84 (R Z1041 u68 68) 84),Z4582,(R u84 (R Z1041 u68 68) 84),(R u84 (R Z1041 u68 68) 84)⟩,⟨(R u16 Z1612 16),Z5278,(R u16 Z1612 16),(R u16 Z1612 16)⟩,⟨(R u49 Z2576 49),(R Z5974 u68 68),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u72 Z288 72),Z3735,Z7489,(R u72 Z288 72)⟩,⟨Z1184,(R Z4936 u12 12),Z1184,Z1184⟩,⟨Z1934,(R (R Z5482 u39 39) u103 103),Z1934,Z1934⟩,⟨(R (R Z2838 u103 103) u120 120),Z6168,(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩⟩,⟨⟨Z510,(R Z4087 u12 12),Z7684,Z510⟩,⟨Z1354,(R (R (R Z5034 u12 12) u39 39) u103 103),Z1354,Z1354⟩,⟨Z2234,Z5606,Z2234,Z2234⟩,⟨Z3042,Z6416,Z3042,Z3042⟩⟩,⟨⟨(R Z772 u80 80),(R (R Z4338 u39 39) u103 103),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u29 Z1475 29),Z5147,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨Z2382,(R (R Z5731 u39 39) u103 103),Z2382,Z2382⟩,⟨Z3280,Z6596,Z3280,Z3280⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3568,(R (R Z6864 u68 68) u108 108),(R u1 Z89 1)⟩,⟨Z1102,(R (R Z4627 u39 39) u103 103),Z1102,Z1102⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5302,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2614 113),(R Z6010 u68 68),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u72 Z332 72),Z3800,Z7538,(R u72 Z332 72)⟩,⟨(R u56 Z1210 56),(R Z4970 u12 12),(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨Z1966,Z5521,Z1966,Z1966⟩,⟨(R u56 Z2859 56),Z6228,(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨Z544,Z4138,Z7782,Z544⟩,⟨Z1382,Z5068,Z1382,Z1382⟩,⟨(R (R Z2268 u12 12) u60 60),(R (R Z5631 u39 39) u103 103),(R (R Z2268 u12 12) u60 60),(R (R Z2268 u12 12) u60 60)⟩,⟨(R u124 (R Z3102 u108 108) 124),Z6448,(R u124 (R Z3102 u108 108) 124),(R u124 (R Z3102 u108 108) 124)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4403,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1497 93),(R (R Z5170 u39 39) u103 103),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨Z2452,(R (R Z5763 u39 39) u103 103),Z2452,Z2452⟩,⟨Z3320,(R Z6638 u108 108),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3614,Z6991,(R Z139 u68 68)⟩,⟨Z1133,Z4702,Z1133,Z1133⟩,⟨(R Z1788 u39 39),(R (R Z5435 u39 39) u103 103),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2720 113),Z6046,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u1 Z415 1),Z3866,Z7587,(R u1 Z415 1)⟩,⟨(R u29 Z1267 29),(R Z4990 u12 12),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u45 Z2084 45),(R (R Z5543 u39 39) u103 103),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2953,Z6280,Z2953,Z2953⟩⟩,⟨⟨Z594,Z4199,Z7816,Z594⟩,⟨Z1411,Z5104,Z1411,Z1411⟩,⟨(R u109 Z2318 109),Z5671,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3183,Z6480,Z3183,Z3183⟩⟩,⟨⟨Z927,Z4463,Z927,Z927⟩,⟨(R u93 Z1529 93),Z5215,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u49 Z2497 49),Z5796,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3373,Z6672,Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3471,Z6712,(R u1 Z12 1)⟩,⟨(R u84 Z1020 84),(R (R Z4522 u39 39) u103 103),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R u93 Z1580 93),Z5249,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2531 49),Z5846,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R Z268 u8 8),Z3712,Z7290,(R Z268 u8 8)⟩,⟨Z1158,(R Z4922 u12 12),Z1158,Z1158⟩,⟨(R u98 Z1845 98),Z5464,(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨Z2785,Z6116,Z2785,Z2785⟩⟩,⟨⟨Z497,(R Z4055 u12 12),Z7663,Z497⟩,⟨Z1330,(R Z5015 u12 12),Z1330,Z1330⟩,⟨Z2198,Z5575,Z2198,Z2198⟩,⟨(R Z3023 u60 60),Z6386,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z714,Z4250,Z714,Z714⟩,⟨(R u84 Z1453 84),Z5131,(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨(R u45 Z2339 45),Z5711,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3260,Z6572,Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3528,(R Z6824 u68 68),(R u1 Z38 1)⟩,⟨(R u29 Z1051 29),Z4595,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1624,Z5284,Z1624,Z1624⟩,⟨(R u49 Z2586 49),(R Z5982 u68 68),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z292,Z3741,Z7503,Z292⟩,⟨Z1191,(R Z4955 u12 12),Z1191,Z1191⟩,⟨(R Z1946 u34 34),Z5488,(R Z1946 u34 34),(R Z1946 u34 34)⟩,⟨(R u56 Z2844 56),Z6186,(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨Z528,(R Z4095 u12 12),Z7723,Z528⟩,⟨Z1358,(R Z5041 u12 12),Z1358,Z1358⟩,⟨(R Z2238 u108 108),Z5611,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u124 Z3080 124),(R Z6424 u108 108),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨(R u16 Z780 16),Z4350,(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R u93 Z1485 93),Z5152,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2394 45),Z5737,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3294,Z6610,Z3294,Z3294⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3575,(R Z6874 u68 68),(R u1 Z99 1)⟩,⟨Z1112,(R (R Z4642 u39 39) u103 103),Z1112,Z1112⟩,⟨(R u98 Z1751 98),Z5419,(R u98 Z1751 98),(R u98 Z1751 98)⟩,⟨Z2626,(R Z6018 u68 68),Z2626,Z2626⟩⟩,⟨⟨(R Z352 u103 103),Z3827,Z7542,(R Z352 u103 103)⟩,⟨Z1229,(R Z4974 u12 12),Z1229,Z1229⟩,⟨Z1974,Z5525,Z1974,Z1974⟩,⟨(R u56 Z2865 56),Z6240,(R u56 Z2865 56),(R u56 Z2865 56)⟩⟩,⟨⟨Z548,Z4151,Z7790,Z548⟩,⟨Z1391,Z5090,Z1391,Z1391⟩,⟨(R u45 Z2301 45),Z5645,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6458,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z900,Z4422,Z900,Z900⟩,⟨(R u29 Z1501 29),Z5177,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2475,Z5772,Z2475,Z2475⟩,⟨Z3331,(R Z6650 u108 108),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z3619,Z7035,(R (R Z165 u12 12) u20 20)⟩,⟨Z1138,Z4730,Z1138,Z1138⟩,⟨(R (R Z1812 u97 97) u103 103),Z5442,(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,⟨Z2743,Z6058,Z2743,Z2743⟩⟩,⟨⟨(R u65 Z446 65),Z3875,Z7625,(R u65 Z446 65)⟩,⟨(R u93 Z1292 93),(R (R (R Z4994 u12 12) u39 39) u103 103),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 Z2121 109),Z5549,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R Z2970 u60 60),Z6292,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R (R Z615 u68 68) u108 108),Z4207,(R Z7825 u108 108),(R (R Z615 u68 68) u108 108)⟩,⟨(R (R (R Z1437 u12 12) u20 20) u60 60),Z5108,(R (R (R Z1437 u12 12) u20 20) u60 60),(R (R (R Z1437 u12 12) u20 20) u60 60)⟩,⟨(R u109 Z2322 109),Z5678,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3207,Z6488,Z3207,Z3207⟩⟩,⟨⟨Z954,Z4475,Z954,Z954⟩,⟨(R u93 Z1533 93),Z5223,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2507 113),Z5805,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3385,Z6678,Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3491,(R Z6766 u68 68),(R u65 Z21 65)⟩,⟨(R u84 Z1028 84),Z4534,(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨(R u93 Z1590 93),Z5257,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2552 113),Z5868,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u72 Z276 72),Z3718,Z7323,(R u72 Z276 72)⟩,⟨Z1169,(R Z4926 u12 12),Z1169,Z1169⟩,⟨(R (R Z1869 u68 68) u108 108),Z5471,(R (R Z1869 u68 68) u108 108),(R (R Z1869 u68 68) u108 108)⟩,⟨(R u56 Z2794 56),Z6138,(R u56 Z2794 56),(R u56 Z2794 56)⟩⟩,⟨⟨Z501,(R Z4070 u12 12),(R Z7672 u108 108),Z501⟩,⟨Z1342,(R (R (R Z5021 u12 12) u39 39) u103 103),Z1342,Z1342⟩,⟨Z2211,Z5586,Z2211,Z2211⟩,⟨(R u124 Z3030 124),Z6396,(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨(R Z720 u80 80),Z4318,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u124 (R u84 Z1457 84) 124),Z5137,(R u124 (R u84 Z1457 84) 124),(R u124 (R u84 Z1457 84) 124)⟩,⟨(R u109 Z2359 109),Z5719,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨(R u56 Z3266 56),Z6580,(R u56 Z3266 56),(R u56 Z3266 56)⟩⟩⟩,⟨⟨⟨(R Z61 u34 34),Z3536,(R (R Z6849 u68 68) u108 108),(R Z61 u34 34)⟩,⟨(R u93 Z1076 93),Z4603,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1645,(R (R Z5290 u39 39) u103 103),Z1645,Z1645⟩,⟨(R u49 Z2590 49),(R Z5994 u68 68),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z314,Z3762,Z7507,Z314⟩,⟨Z1196,(R Z4959 u12 12),Z1196,Z1196⟩,⟨(R Z1950 u34 34),Z5498,(R Z1950 u34 34),(R Z1950 u34 34)⟩,⟨(R u56 Z2849 56),Z6200,(R u56 Z2849 56),(R u56 Z2849 56)⟩⟩,⟨⟨(R Z534 u12 12),(R Z4114 u12 12),Z7729,(R Z534 u12 12)⟩,⟨Z1363,(R Z5050 u12 12),Z1363,Z1363⟩,⟨Z2243,(R (R Z5617 u39 39) u103 103),Z2243,Z2243⟩,⟨(R u124 Z3087 124),Z6432,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨(R u16 (R (R Z798 u8 8) u12 12) 16),Z4367,(R u16 (R (R Z798 u8 8) u12 12) 16),(R u16 (R (R Z798 u8 8) u12 12) 16)⟩,⟨(R u93 Z1489 93),Z5158,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2411 109),Z5746,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨(R u124 Z3302 124),Z6620,(R u124 Z3302 124),(R u124 Z3302 124)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3585,(R Z6880 u68 68),(R u1 Z103 1)⟩,⟨Z1118,Z4651,Z1118,Z1118⟩,⟨(R u98 (R Z1759 u97 97) 98),Z5424,(R u98 (R Z1759 u97 97) 98),(R u98 (R Z1759 u97 97) 98)⟩,⟨(R u124 Z2668 124),(R Z6025 u68 68),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨(R u72 Z395 72),Z3847,(R Z7551 u108 108),(R u72 Z395 72)⟩,⟨(R u72 Z1235 72),(R Z4980 u12 12),(R u72 Z1235 72),(R u72 Z1235 72)⟩,⟨(R u56 Z2044 56),Z5531,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u49 Z2908 49),Z6252,(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨Z556,Z4170,(R Z7802 u108 108),Z556⟩,⟨Z1400,(R (R Z5094 u39 39) u103 103),Z1400,Z1400⟩,⟨(R u45 Z2306 45),(R (R Z5655 u39 39) u103 103),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z6466 u108 108),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R Z907 u20 20),(R (R Z4438 u39 39) u103 103),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u29 Z1505 29),Z5185,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R Z2485 u80 80),Z5781,(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3337,Z6656,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3647,Z7165,(R u1 Z195 1)⟩,⟨Z1142,(R Z4907 u12 12),Z1142,Z1142⟩,⟨(R (R Z1817 u97 97) u103 103),Z5448,(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,⟨Z2754,(R Z6074 u108 108),Z2754,Z2754⟩⟩,⟨⟨Z466,Z3879,(R Z7636 u108 108),Z466⟩,⟨Z1307,(R Z5000 u12 12),Z1307,Z1307⟩,⟨Z2152,Z5554,Z2152,Z2152⟩,⟨(R u124 Z2983 124),Z6354,(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4218,Z7833,(R u45 (R u29 Z628 29) 45)⟩,⟨(R u84 Z1441 84),Z5114,(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u109 Z2326 109),(R (R Z5682 u39 39) u103 103),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3216,(R Z6508 u108 108),Z3216,Z3216⟩⟩,⟨⟨(R Z960 u20 20),(R (R Z4483 u39 39) u103 103),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1552,Z5228,Z1552,Z1552⟩,⟨(R u113 Z2512 113),Z5816,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3427,Z6683,Z3427,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3498,(R Z6798 u68 68),(R u65 Z26 65)⟩,⟨(R u84 Z1037 84),Z4550,(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨(R u93 Z1594 93),Z5266,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 (R u98 Z2556 98) 113),(R Z5962 u68 68),(R u113 (R u98 Z2556 98) 113),(R u113 (R u98 Z2556 98) 113)⟩⟩,⟨⟨(R u72 Z284 72),Z3729,Z7376,(R u72 Z284 72)⟩,⟨Z1173,(R Z4930 u12 12),Z1173,Z1173⟩,⟨(R u109 Z1917 109),Z5476,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R (R Z2834 u103 103) u120 120),Z6150,(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨Z506,(R Z4078 u12 12),Z7679,Z506⟩,⟨Z1349,(R Z5028 u12 12),Z1349,Z1349⟩,⟨Z2229,Z5599,Z2229,Z2229⟩,⟨(R u124 Z3034 124),Z6402,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨(R u16 Z729 16),Z4326,(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R u29 Z1471 29),Z5141,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2363 109),(R (R Z5725 u39 39) u103 103),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R u56 Z3273 56),Z6588,(R u56 Z3273 56),(R u56 Z3273 56)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3547,(R (R Z6856 u68 68) u108 108),(R u65 Z69 65)⟩,⟨(R u93 Z1088 93),Z4619,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R Z1656 u80 80),Z5296,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u113 Z2604 113),(R (R Z6002 u68 68) u108 108),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),Z3793,Z7511,(R (R Z323 u8 8) u39 39)⟩,⟨Z1200,(R Z4965 u12 12),Z1200,Z1200⟩,⟨Z1960,Z5511,Z1960,Z1960⟩,⟨(R u56 Z2855 56),Z6212,(R u56 Z2855 56),(R u56 Z2855 56)⟩⟩,⟨⟨Z539,Z4122,Z7775,Z539⟩,⟨Z1370,Z5064,Z1370,Z1370⟩,⟨(R Z2264 u12 12),(R (R Z5625 u39 39) u103 103),(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨(R u124 Z3096 124),Z6440,(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4382,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1493 93),Z5164,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2424 109),Z5759,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨(R Z3314 u120 120),(R Z6632 u108 108),(R Z3314 u120 120),(R Z3314 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3594,Z6951,(R u65 Z127 65)⟩,⟨Z1124,Z4670,Z1124,Z1124⟩,⟨(R u98 (R Z1763 u97 97) 98),Z5430,(R u98 (R Z1763 u97 97) 98),(R u98 (R Z1763 u97 97) 98)⟩,⟨(R u113 Z2708 113),Z6034,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R (R u72 Z403 72) u80 80),Z3855,Z7559,(R (R u72 Z403 72) u80 80)⟩,⟨(R u84 (R u72 Z1244 72) 84),(R Z4984 u12 12),(R u84 (R u72 Z1244 72) 84),(R u84 (R u72 Z1244 72) 84)⟩,⟨(R u72 Z2069 72),Z5537,(R u72 Z2069 72),(R u72 Z2069 72)⟩,⟨(R u113 Z2933 113),Z6270,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z561,Z4187,Z7808,Z561⟩,⟨Z1407,Z5100,Z1407,Z1407⟩,⟨(R u109 Z2314 109),Z5661,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3179,Z6473,Z3179,Z3179⟩⟩,⟨⟨(R u84 Z923 84),Z4447,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R u29 Z1509 29),Z5210,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2492 49),(R (R Z5790 u39 39) u103 103),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3353,Z6664,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3674,Z7224,(R u65 Z232 65)⟩,⟨Z1146,(R Z4911 u12 12),Z1146,Z1146⟩,⟨Z1825,Z5454,Z1825,Z1825⟩,⟨Z2777,Z6084,Z2777,Z2777⟩⟩,⟨⟨(R Z483 u12 12),Z3883,Z7641,(R Z483 u12 12)⟩,⟨Z1315,(R (R (R Z5004 u12 12) u39 39) u103 103),Z1315,Z1315⟩,⟨(R Z2161 u34 34),(R (R Z5561 u39 39) u103 103),(R Z2161 u34 34),(R Z2161 u34 34)⟩,⟨(R u124 Z2987 124),Z6368,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4226,Z7839,(R u109 (R u93 Z654 93) 109)⟩,⟨Z1445,(R (R Z5119 u39 39) u103 103),Z1445,Z1445⟩,⟨(R u45 Z2331 45),Z5691,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3235,Z6515,Z3235,Z3235⟩⟩,⟨⟨(R u84 Z970 84),Z4495,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R u29 Z1556 29),Z5234,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2519 113),(R (R Z5823 u39 39) u103 103),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3454,Z6688,Z3454,Z3454⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3464,Z6704,(R u1 Z5 1)⟩,⟨(R u84 Z1016 84),Z4515,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R u29 Z1567 29),Z5242,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2526 49),(R (R Z5837 u39 39) u103 103),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z257,Z3707,Z7271,Z257⟩,⟨Z1152,(R Z4916 u12 12),Z1152,Z1152⟩,⟨Z1836,Z5459,Z1836,Z1836⟩,⟨(R Z2782 u120 120),Z6098,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨Z491,(R Z4050 u12 12),Z7659,Z491⟩,⟨Z1327,(R Z5011 u12 12),Z1327,Z1327⟩,⟨(R Z2185 u108 108),Z5570,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3018,Z6378,Z3018,Z3018⟩⟩,⟨⟨(R u16 Z682 16),Z4235,Z7847,(R u16 Z682 16)⟩,⟨(R u84 Z1450 84),Z5127,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u45 Z2336 45),Z5707,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3254,Z6530,Z3254,Z3254⟩⟩⟩,⟨⟨⟨Z35,Z3506,(R Z6820 u68 68),Z35⟩,⟨Z1042,Z4587,Z1042,Z1042⟩,⟨Z1617,Z5279,Z1617,Z1617⟩,⟨(R u49 Z2577 49),(R Z5976 u68 68),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u72 Z289 72),Z3737,Z7493,(R u72 Z289 72)⟩,⟨Z1186,(R Z4952 u12 12),Z1186,Z1186⟩,⟨Z1939,(R (R Z5483 u39 39) u103 103),Z1939,Z1939⟩,⟨(R Z2839 u103 103),Z6178,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨Z511,(R (R (R Z4090 u12 12) u39 39) u103 103),Z7704,Z511⟩,⟨Z1355,(R (R (R Z5035 u12 12) u39 39) u103 103),Z1355,Z1355⟩,⟨Z2235,Z5607,Z2235,Z2235⟩,⟨Z3044,Z6418,Z3044,Z3044⟩⟩,⟨⟨(R Z773 u80 80),(R (R Z4339 u39 39) u103 103),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u29 Z1477 29),Z5148,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2383 45),Z5732,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R u56 Z3284 56),Z6600,(R u56 Z3284 56),(R u56 Z3284 56)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3570,(R (R Z6868 u68 68) u108 108),(R u1 Z90 1)⟩,⟨Z1107,(R (R Z4630 u39 39) u103 103),Z1107,Z1107⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5305,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2615 113),(R Z6012 u68 68),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u72 Z334 72),Z3801,(R Z7539 u108 108),(R u72 Z334 72)⟩,⟨(R u56 Z1216 56),(R (R (R Z4971 u12 12) u39 39) u103 103),(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨(R u98 Z1967 98),Z5522,(R u98 Z1967 98),(R u98 Z1967 98)⟩,⟨(R u56 Z2861 56),Z6230,(R u56 Z2861 56),(R u56 Z2861 56)⟩⟩,⟨⟨Z545,Z4142,Z7783,Z545⟩,⟨Z1383,Z5071,Z1383,Z1383⟩,⟨(R u45 Z2297 45),Z5633,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u124 (R Z3103 u108 108) 124),Z6449,(R u124 (R Z3103 u108 108) 124),(R u124 (R Z3103 u108 108) 124)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4414,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1498 93),(R (R Z5171 u39 39) u103 103),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u16 Z2453 16),(R (R Z5766 u39 39) u103 103),(R u16 Z2453 16),(R u16 Z2453 16)⟩,⟨Z3324,(R Z6640 u108 108),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R (R (R Z162 u8 8) u12 12) u20 20),Z3615,Z7008,(R (R (R Z162 u8 8) u12 12) u20 20)⟩,⟨Z1134,Z4703,Z1134,Z1134⟩,⟨Z1789,Z5436,Z1789,Z1789⟩,⟨Z2731,Z6050,Z2731,Z2731⟩⟩,⟨⟨(R u65 Z434 65),Z3868,Z7604,(R u65 Z434 65)⟩,⟨(R u93 Z1281 93),(R Z4991 u12 12),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 Z2110 109),Z5544,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2964,Z6284,Z2964,Z2964⟩⟩,⟨⟨(R (R Z612 u68 68) u80 80),Z4202,(R Z7818 u108 108),(R (R Z612 u68 68) u80 80)⟩,⟨Z1412,Z5105,Z1412,Z1412⟩,⟨(R u109 Z2319 109),(R (R Z5672 u39 39) u103 103),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3195,Z6482,Z3195,Z3195⟩⟩,⟨⟨Z934,Z4466,Z934,Z934⟩,⟨(R u93 Z1530 93),Z5217,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u49 Z2499 49),Z5797,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3375,Z6673,Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3472,(R Z6730 u68 68),(R u1 Z18 1)⟩,⟨(R u84 Z1022 84),(R (R Z4523 u39 39) u103 103),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R u93 Z1581 93),(R (R Z5250 u39 39) u103 103),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2549 113),Z5852,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R Z269 u8 8),Z3713,Z7291,(R Z269 u8 8)⟩,⟨Z1160,(R Z4923 u12 12),Z1160,Z1160⟩,⟨(R u98 Z1847 98),(R (R Z5465 u39 39) u103 103),(R u98 Z1847 98),(R u98 Z1847 98)⟩,⟨(R Z2786 u120 120),Z6118,(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨Z498,(R Z4062 u12 12),(R Z7667 u108 108),Z498⟩,⟨Z1332,(R Z5016 u12 12),Z1332,Z1332⟩,⟨Z2199,Z5576,Z2199,Z2199⟩,⟨(R u124 Z3026 124),Z6388,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨Z717,Z4251,Z717,Z717⟩,⟨(R u124 (R u84 Z1454 84) 124),Z5132,(R u124 (R u84 Z1454 84) 124),(R u124 (R u84 Z1454 84) 124)⟩,⟨(R u109 Z2356 109),Z5712,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3261,(R Z6574 u108 108),Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3530,(R Z6828 u68 68),(R u1 Z40 1)⟩,⟨(R u29 Z1057 29),Z4598,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R u16 Z1625 16),(R (R Z5285 u39 39) u103 103),(R u16 Z1625 16),(R u16 Z1625 16)⟩,⟨(R u49 Z2587 49),(R Z5984 u68 68),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z293,Z3756,Z7504,Z293⟩,⟨Z1192,(R Z4956 u12 12),Z1192,Z1192⟩,⟨(R Z1947 u34 34),Z5489,(R Z1947 u34 34),(R Z1947 u34 34)⟩,⟨(R u56 Z2845 56),Z6188,(R u56 Z2845 56),(R u56 Z2845 56)⟩⟩,⟨⟨Z531,(R Z4098 u12 12),Z7725,Z531⟩,⟨Z1359,(R Z5045 u12 12),Z1359,Z1359⟩,⟨(R Z2239 u108 108),Z5612,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R u124 Z3082 124),Z6426,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨(R u16 Z781 16),Z4351,(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R u93 Z1486 93),Z5155,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2395 45),Z5738,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨(R u124 Z3296 124),Z6612,(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3581,(R Z6875 u68 68),(R u1 Z100 1)⟩,⟨Z1114,(R (R Z4643 u39 39) u103 103),Z1114,Z1114⟩,⟨(R u98 Z1753 98),Z5420,(R u98 Z1753 98),(R u98 Z1753 98)⟩,⟨Z2628,(R Z6020 u68 68),Z2628,Z2628⟩⟩,⟨⟨(R u72 Z382 72),Z3829,Z7543,(R u72 Z382 72)⟩,⟨(R u72 Z1230 72),(R Z4977 u12 12),(R u72 Z1230 72),(R u72 Z1230 72)⟩,⟨Z2030,Z5526,Z2030,Z2030⟩,⟨(R u56 Z2866 56),Z6242,(R u56 Z2866 56),(R u56 Z2866 56)⟩⟩,⟨⟨Z550,Z4155,Z7793,Z550⟩,⟨Z1394,Z5091,Z1394,Z1394⟩,⟨(R u45 Z2302 45),Z5646,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R u45 (R u29 Z3125 29) 45),Z6460,(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨(R Z904 u20 20),Z4427,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u29 Z1502 29),Z5178,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R Z2482 u108 108),Z5773,(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨Z3333,(R Z6651 u108 108),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R (R (R Z166 u8 8) u12 12) u20 20),Z3620,Z7087,(R (R (R Z166 u8 8) u12 12) u20 20)⟩,⟨Z1139,Z4731,Z1139,Z1139⟩,⟨(R (R Z1813 u97 97) u103 103),Z5443,(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,⟨(R u56 Z2748 56),Z6060,(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨(R u65 Z447 65),Z3876,Z7626,(R u65 Z447 65)⟩,⟨(R u93 Z1293 93),(R Z4995 u12 12),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 Z2122 109),(R (R Z5551 u39 39) u103 103),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u124 Z2973 124),Z6350,(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨(R (R (R Z616 u68 68) u80 80) u108 108),Z4211,(R Z7826 u108 108),(R (R (R Z616 u68 68) u80 80) u108 108)⟩,⟨(R (R (R Z1438 u12 12) u20 20) u60 60),Z5109,(R (R (R Z1438 u12 12) u20 20) u60 60),(R (R (R Z1438 u12 12) u20 20) u60 60)⟩,⟨(R u109 Z2323 109),Z5679,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3208,Z6490,Z3208,Z3208⟩⟩,⟨⟨(R Z957 u20 20),Z4478,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u93 Z1534 93),Z5224,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2508 113),Z5806,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3413,Z6680,Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3493,(R Z6770 u68 68),(R u65 Z22 65)⟩,⟨(R u84 Z1030 84),Z4535,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨(R u93 Z1591 93),Z5259,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2553 113),Z5935,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u72 Z277 72),Z3719,Z7342,(R u72 Z277 72)⟩,⟨Z1170,(R Z4927 u12 12),Z1170,Z1170⟩,⟨(R u45 Z1879 45),Z5472,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u56 Z2796 56),(R Z6144 u108 108),(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨Z502,(R Z4071 u12 12),Z7673,Z502⟩,⟨Z1343,(R Z5022 u12 12),Z1343,Z1343⟩,⟨Z2212,Z5588,Z2212,Z2212⟩,⟨(R u124 Z3031 124),Z6398,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨(R Z721 u80 80),Z4319,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u124 Z1458 124),Z5138,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u109 Z2360 109),Z5720,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3267,Z6582,Z3267,Z3267⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3538,(R Z6850 u68 68),(R u65 Z66 65)⟩,⟨(R u93 Z1077 93),Z4614,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1650,(R (R Z5291 u39 39) u103 103),Z1650,Z1650⟩,⟨(R u49 Z2591 49),(R Z5996 u68 68),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z317,Z3763,Z7508,Z317⟩,⟨Z1197,(R Z4960 u12 12),Z1197,Z1197⟩,⟨(R u98 Z1951 98),Z5501,(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨(R u56 Z2850 56),Z6204,(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨(R Z535 u12 12),(R Z4115 u12 12),Z7731,(R Z535 u12 12)⟩,⟨Z1364,(R Z5056 u12 12),Z1364,Z1364⟩,⟨Z2244,Z5618,Z2244,Z2244⟩,⟨(R u124 Z3089 124),Z6434,(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨(R u16 (R (R Z799 u8 8) u12 12) 16),Z4370,(R u16 (R (R Z799 u8 8) u12 12) 16),(R u16 (R (R Z799 u8 8) u12 12) 16)⟩,⟨(R u93 Z1490 93),Z5159,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2412 109),Z5752,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨(R u124 Z3303 124),Z6626,(R u124 Z3303 124),(R u124 Z3303 124)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3586,(R Z6882 u68 68),(R u1 Z104 1)⟩,⟨Z1119,Z4654,Z1119,Z1119⟩,⟨(R u98 (R Z1760 u97 97) 98),Z5425,(R u98 (R Z1760 u97 97) 98),(R u98 (R Z1760 u97 97) 98)⟩,⟨(R u124 (R u84 Z2669 84) 124),(R Z6026 u68 68),(R u124 (R u84 Z2669 84) 124),(R u124 (R u84 Z2669 84) 124)⟩⟩,⟨⟨(R (R u72 (R Z400 u68 68) 72) u80 80),Z3849,Z7552,(R (R u72 (R Z400 u68 68) 72) u80 80)⟩,⟨(R u84 Z1238 84),(R Z4981 u12 12),(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨(R u56 Z2047 56),Z5533,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u113 Z2921 113),Z6258,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z557,Z4182,Z7803,Z557⟩,⟨Z1402,Z5095,Z1402,Z1402⟩,⟨(R u45 Z2309 45),Z5656,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z6468 u108 108),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u84 Z920 84),(R (R Z4439 u39 39) u103 103),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R u29 Z1506 29),Z5186,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R (R Z2486 u80 80) u108 108),Z5782,(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩,⟨Z3339,Z6658,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3649,Z7169,(R u65 Z221 65)⟩,⟨Z1143,(R Z4908 u12 12),Z1143,Z1143⟩,⟨Z1818,Z5449,Z1818,Z1818⟩,⟨Z2768,Z6078,Z2768,Z2768⟩⟩,⟨⟨Z478,Z3880,Z7638,Z478⟩,⟨Z1309,(R Z5001 u12 12),Z1309,Z1309⟩,⟨(R Z2157 u34 34),Z5557,(R Z2157 u34 34),(R Z2157 u34 34)⟩,⟨(R u124 Z2984 124),Z6356,(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4219,Z7834,(R u45 (R u29 Z634 29) 45)⟩,⟨Z1442,Z5116,Z1442,Z1442⟩,⟨(R u109 Z2328 109),(R (R Z5685 u39 39) u103 103),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3232,Z6512,Z3232,Z3232⟩⟩,⟨⟨(R u84 Z967 84),Z4486,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1553,Z5229,Z1553,Z1553⟩,⟨(R u113 Z2514 113),(R (R Z5817 u39 39) u103 103),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3430,Z6684,Z3430,Z3430⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3500,(R Z6805 u68 68),(R u65 Z28 65)⟩,⟨(R u84 (R Z1038 u68 68) 84),Z4551,(R u84 (R Z1038 u68 68) 84),(R u84 (R Z1038 u68 68) 84)⟩,⟨(R u93 Z1595 93),Z5267,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2557 113),(R Z5964 u68 68),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u72 Z285 72),Z3730,(R Z7382 u108 108),(R u72 Z285 72)⟩,⟨Z1175,(R Z4931 u12 12),Z1175,Z1175⟩,⟨(R (R Z1920 u97 97) u103 103),Z5479,(R (R Z1920 u97 97) u103 103),(R (R Z1920 u97 97) u103 103)⟩,⟨(R Z2835 u120 120),Z6154,(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨Z507,(R Z4079 u12 12),Z7680,Z507⟩,⟨Z1350,(R (R (R Z5029 u12 12) u39 39) u103 103),Z1350,Z1350⟩,⟨Z2230,(R (R Z5600 u39 39) u103 103),Z2230,Z2230⟩,⟨(R u124 Z3035 124),Z6404,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨Z750,Z4327,Z750,Z750⟩,⟨(R u29 Z1472 29),Z5142,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2364 109),(R (R Z5726 u39 39) u103 103),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3274,Z6590,Z3274,Z3274⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z3550,(R Z6857 u68 68),(R u98 (R u65 Z70 65) 98)⟩,⟨Z1091,(R (R Z4622 u39 39) u103 103),Z1091,Z1091⟩,⟨(R Z1657 u80 80),Z5297,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u113 Z2605 113),(R (R Z6004 u68 68) u108 108),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u72 Z328 72),Z3794,Z7514,(R u72 Z328 72)⟩,⟨Z1201,(R Z4967 u12 12),Z1201,Z1201⟩,⟨(R u98 Z1961 98),(R (R Z5513 u39 39) u103 103),(R u98 Z1961 98),(R u98 Z1961 98)⟩,⟨(R u56 Z2856 56),Z6214,(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨Z541,Z4123,(R Z7776 u108 108),Z541⟩,⟨Z1374,(R (R Z5065 u39 39) u103 103),Z1374,Z1374⟩,⟨(R (R Z2265 u12 12) u60 60),(R (R Z5626 u39 39) u103 103),(R (R Z2265 u12 12) u60 60),(R (R Z2265 u12 12) u60 60)⟩,⟨(R u124 (R Z3099 u108 108) 124),Z6442,(R u124 (R Z3099 u108 108) 124),(R u124 (R Z3099 u108 108) 124)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4390 u39 39) u103 103),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1494 93),(R (R Z5165 u39 39) u103 103),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R Z2433 u103 103),Z5760,(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨Z3317,(R Z6634 u108 108),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3595,Z6958,(R u65 Z128 65)⟩,⟨Z1128,Z4671,Z1128,Z1128⟩,⟨Z1765,Z5432,Z1765,Z1765⟩,⟨(R u113 Z2713 113),Z6035,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R (R u72 (R Z404 u68 68) 72) u80 80),Z3856,Z7567,(R (R u72 (R Z404 u68 68) 72) u80 80)⟩,⟨Z1254,(R Z4985 u12 12),Z1254,Z1254⟩,⟨(R u72 Z2071 72),Z5540,(R u72 Z2071 72),(R u72 Z2071 72)⟩,⟨(R u113 Z2934 113),Z6272,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z562,Z4194,Z7810,Z562⟩,⟨Z1408,Z5101,Z1408,Z1408⟩,⟨(R u109 Z2315 109),Z5662,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3180,Z6474,Z3180,Z3180⟩⟩,⟨⟨(R u84 Z924 84),Z4450,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R u29 Z1510 29),Z5211,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u49 Z2493 49),(R (R Z5791 u39 39) u103 103),(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3355,Z6666,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3675,Z7227,(R u65 Z233 65)⟩,⟨Z1147,(R Z4912 u12 12),Z1147,Z1147⟩,⟨Z1826,Z5455,Z1826,Z1826⟩,⟨Z2778,Z6086,Z2778,Z2778⟩⟩,⟨⟨(R Z485 u12 12),Z3884,Z7642,(R Z485 u12 12)⟩,⟨Z1316,(R Z5005 u12 12),Z1316,Z1316⟩,⟨(R Z2162 u34 34),(R (R Z5564 u39 39) u103 103),(R Z2162 u34 34),(R Z2162 u34 34)⟩,⟨(R u124 Z2988 124),Z6370,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4227,Z7843,(R u109 (R u93 Z660 93) 109)⟩,⟨(R u124 Z1446 124),Z5121,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u45 Z2332 45),Z5696,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3237,Z6516,Z3237,Z3237⟩⟩,⟨⟨(R u84 Z971 84),Z4506,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R u29 Z1557 29),Z5238,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 (R Z2521 u97 97) 113),(R (R Z5826 u39 39) u103 103),(R u113 (R Z2521 u97 97) 113),(R u113 (R Z2521 u97 97) 113)⟩,⟨Z3455,Z6692,Z3455,Z3455⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3465,Z6706,(R u1 Z8 1)⟩,⟨(R u84 Z1017 84),Z4518,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u29 Z1568 29),Z5245,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2527 49),Z5841,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z266,Z3708,(R Z7277 u108 108),Z266⟩,⟨Z1154,(R Z4919 u12 12),Z1154,Z1154⟩,⟨Z1837,Z5462,Z1837,Z1837⟩,⟨(R Z2783 u120 120),Z6100,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z492,(R Z4051 u12 12),Z7661,Z492⟩,⟨Z1328,(R (R (R Z5013 u12 12) u39 39) u103 103),Z1328,Z1328⟩,⟨Z2189,Z5571,Z2189,Z2189⟩,⟨(R Z3020 u60 60),Z6380,(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨Z688,Z4246,Z7848,Z688⟩,⟨Z1451,Z5129,Z1451,Z1451⟩,⟨(R u45 Z2337 45),(R (R Z5709 u39 39) u103 103),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3258,Z6532,Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3517,(R (R Z6822 u68 68) u108 108),(R u1 Z36 1)⟩,⟨(R u29 Z1044 29),(R (R Z4590 u39 39) u103 103),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u16 Z1618 16),Z5280,(R u16 Z1618 16),(R u16 Z1618 16)⟩,⟨(R u49 Z2578 49),(R Z5978 u68 68),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z290,Z3738,Z7500,Z290⟩,⟨Z1187,(R Z4953 u12 12),Z1187,Z1187⟩,⟨Z1940,(R (R Z5486 u39 39) u103 103),Z1940,Z1940⟩,⟨(R u56 Z2841 56),Z6180,(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z512,(R (R (R Z4091 u12 12) u39 39) u103 103),Z7711,Z512⟩,⟨Z1356,(R Z5037 u12 12),Z1356,Z1356⟩,⟨(R Z2236 u108 108),Z5608,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3051,Z6420,Z3051,Z3051⟩⟩,⟨⟨(R Z774 u80 80),Z4343,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u29 Z1483 29),(R (R Z5149 u39 39) u103 103),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2385 45),Z5733,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R u124 Z3291 124),(R Z6602 u108 108),(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3572,(R Z6869 u68 68),(R u1 Z91 1)⟩,⟨Z1108,(R (R Z4631 u39 39) u103 103),Z1108,Z1108⟩,⟨(R u98 Z1749 98),Z5306,(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨(R u113 Z2616 113),(R Z6014 u68 68),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z340,Z3823,Z7540,Z340⟩,⟨(R (R Z1222 u8 8) u20 20),(R Z4972 u12 12),(R (R Z1222 u8 8) u20 20),(R (R Z1222 u8 8) u20 20)⟩,⟨(R u98 Z1968 98),Z5523,(R u98 Z1968 98),(R u98 Z1968 98)⟩,⟨(R u56 Z2862 56),Z6232,(R u56 Z2862 56),(R u56 Z2862 56)⟩⟩,⟨⟨Z546,Z4146,Z7787,Z546⟩,⟨Z1386,Z5072,Z1386,Z1386⟩,⟨(R u45 Z2299 45),Z5637,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u124 (R Z3104 u108 108) 124),Z6450,(R u124 (R Z3104 u108 108) 124),(R u124 (R Z3104 u108 108) 124)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4418,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1499 93),Z5173,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u16 Z2454 16),(R (R Z5767 u39 39) u103 103),(R u16 Z2454 16),(R u16 Z2454 16)⟩,⟨Z3325,(R Z6644 u108 108),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u12 12),Z3617,(R Z7021 u108 108),(R (R Z163 u8 8) u12 12)⟩,⟨Z1135,Z4706,Z1135,Z1135⟩,⟨Z1799,Z5438,Z1799,Z1799⟩,⟨Z2734,Z6052,Z2734,Z2734⟩⟩,⟨⟨(R u65 Z440 65),Z3873,Z7611,(R u65 Z440 65)⟩,⟨(R u93 Z1286 93),(R Z4992 u12 12),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z2115 109),Z5545,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2965,Z6288,Z2965,Z2965⟩⟩,⟨⟨(R (R (R Z613 u68 68) u80 80) u108 108),Z4203,(R Z7819 u108 108),(R (R (R Z613 u68 68) u80 80) u108 108)⟩,⟨Z1413,Z5106,Z1413,Z1413⟩,⟨(R u109 Z2320 109),Z5673,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3205,Z6484,Z3205,Z3205⟩⟩,⟨⟨Z936,Z4467,Z936,Z936⟩,⟨(R u93 Z1531 93),Z5220,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2505 49),Z5800,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3376,Z6674,Z3376,Z3376⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3488,(R Z6747 u68 68),(R u65 Z19 65)⟩,⟨(R u84 Z1024 84),Z4527,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨(R u93 Z1582 93),Z5251,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2550 113),Z5855,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R Z270 u8 8),Z3715,Z7308,(R Z270 u8 8)⟩,⟨Z1165,(R Z4924 u12 12),Z1165,Z1165⟩,⟨Z1850,Z5466,Z1850,Z1850⟩,⟨Z2787,Z6122,Z2787,Z2787⟩⟩,⟨⟨Z499,(R Z4063 u12 12),(R Z7668 u108 108),Z499⟩,⟨Z1333,(R Z5019 u12 12),Z1333,Z1333⟩,⟨Z2209,Z5579,Z2209,Z2209⟩,⟨(R u124 Z3028 124),Z6390,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨(R Z718 u80 80),Z4314,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u124 Z1455 124),Z5133,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u109 Z2357 109),(R (R Z5717 u39 39) u103 103),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3263,(R Z6576 u108 108),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3531,(R Z6838 u68 68),(R u1 Z41 1)⟩,⟨Z1065,Z4599,Z1065,Z1065⟩,⟨(R u16 Z1626 16),(R (R Z5286 u39 39) u103 103),(R u16 Z1626 16),(R u16 Z1626 16)⟩,⟨(R u49 Z2588 49),(R Z5986 u68 68),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z298,Z3758,(R Z7505 u108 108),Z298⟩,⟨Z1193,(R Z4957 u12 12),Z1193,Z1193⟩,⟨Z1948,Z5494,Z1948,Z1948⟩,⟨(R u56 Z2846 56),Z6192,(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨Z532,(R Z4099 u12 12),Z7726,Z532⟩,⟨Z1360,(R Z5046 u12 12),Z1360,Z1360⟩,⟨(R Z2240 u108 108),Z5615,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u124 Z3083 124),Z6428,(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨(R u16 Z787 16),Z4362,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u93 Z1487 93),Z5156,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2398 45),Z5742,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨(R u124 Z3297 124),Z6614,(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3582,(R Z6876 u68 68),(R u1 Z101 1)⟩,⟨Z1116,(R (R Z4646 u39 39) u103 103),Z1116,Z1116⟩,⟨(R u98 Z1754 98),Z5422,(R u98 Z1754 98),(R u98 Z1754 98)⟩,⟨(R (R Z2652 u20 20) u60 60),(R Z6022 u68 68),(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨(R u72 Z383 72),Z3830,Z7544,(R u72 Z383 72)⟩,⟨(R u84 Z1232 84),(R Z4978 u12 12),(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨Z2041,Z5527,Z2041,Z2041⟩,⟨(R u49 Z2895 49),Z6244,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z551,(R (R Z4158 u39 39) u103 103),Z7795,Z551⟩,⟨Z1395,Z5092,Z1395,Z1395⟩,⟨(R u45 Z2303 45),Z5652,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6462,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R Z905 u20 20),Z4430,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R u29 Z1503 29),Z5181,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R (R Z2483 u80 80) u108 108),Z5774,(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,⟨Z3334,(R Z6652 u108 108),Z3334,Z3334⟩⟩⟩,⟨⟨⟨(R (R (R Z167 u8 8) u12 12) u20 20),Z3642,Z7127,(R (R (R Z167 u8 8) u12 12) u20 20)⟩,⟨Z1140,(R Z4904 u12 12),Z1140,Z1140⟩,⟨(R (R Z1814 u97 97) u103 103),Z5445,(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,⟨(R u56 Z2749 56),Z6066,(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨Z455,Z3877,Z7629,Z455⟩,⟨(R u93 Z1299 93),(R Z4996 u12 12),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R Z2133 u97 97),Z5552,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨(R u124 Z2975 124),Z6352,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R (R (R Z617 u68 68) u80 80) u108 108),Z4214,(R Z7829 u108 108),(R (R (R Z617 u68 68) u80 80) u108 108)⟩,⟨(R (R (R Z1439 u12 12) u20 20) u60 60),Z5110,(R (R (R Z1439 u12 12) u20 20) u60 60),(R (R (R Z1439 u12 12) u20 20) u60 60)⟩,⟨(R u109 Z2324 109),(R (R Z5680 u39 39) u103 103),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3209,Z6492,Z3209,Z3209⟩⟩,⟨⟨(R Z958 u20 20),Z4479,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R u93 Z1535 93),Z5226,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2510 113),Z5809,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3417,Z6681,Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3495,(R Z6778 u68 68),(R u65 Z24 65)⟩,⟨(R u84 Z1033 84),Z4546,(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨(R u93 Z1592 93),(R (R Z5260 u39 39) u103 103),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 (R u98 Z2554 98) 113),(R Z5954 u68 68),(R u113 (R u98 Z2554 98) 113),(R u113 (R u98 Z2554 98) 113)⟩⟩,⟨⟨Z281,Z3722,Z7352,Z281⟩,⟨Z1171,(R Z4928 u12 12),Z1171,Z1171⟩,⟨(R u109 Z1905 109),(R (R Z5473 u39 39) u103 103),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2828,Z6146,Z2828,Z2828⟩⟩,⟨⟨Z503,(R Z4074 u12 12),Z7674,Z503⟩,⟨Z1347,(R Z5023 u12 12),Z1347,Z1347⟩,⟨Z2213,(R (R Z5590 u39 39) u103 103),Z2213,Z2213⟩,⟨(R u124 Z3032 124),Z6400,(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨Z722,Z4322,Z722,Z722⟩,⟨(R u124 (R u84 Z1459 84) 124),Z5139,(R u124 (R u84 Z1459 84) 124),(R u124 (R u84 Z1459 84) 124)⟩,⟨(R u109 Z2361 109),Z5723,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3268,Z6584,Z3268,Z3268⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3540,(R Z6851 u68 68),(R u65 Z67 65)⟩,⟨(R u93 Z1082 93),Z4615,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z1653 u80 80),Z5292,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u113 Z2602 113),(R Z5998 u68 68),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z321 u8 8),Z3764,Z7509,(R Z321 u8 8)⟩,⟨Z1198,(R Z4961 u12 12),Z1198,Z1198⟩,⟨(R u98 Z1956 98),Z5502,(R u98 Z1956 98),(R u98 Z1956 98)⟩,⟨(R u56 Z2852 56),(R Z6208 u108 108),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨(R Z536 u12 12),(R Z4118 u12 12),(R Z7769 u108 108),(R Z536 u12 12)⟩,⟨Z1368,Z5058,Z1368,Z1368⟩,⟨Z2247,Z5623,Z2247,Z2247⟩,⟨(R u124 Z3091 124),Z6436,(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨Z830,Z4374,Z830,Z830⟩,⟨(R u93 Z1491 93),Z5160,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2420 109),(R (R Z5753 u39 39) u103 103),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3306,Z6628,Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3589,Z6931,(R u65 Z125 65)⟩,⟨Z1120,Z4655,Z1120,Z1120⟩,⟨(R u98 (R Z1761 u97 97) 98),Z5426,(R u98 (R Z1761 u97 97) 98),(R u98 (R Z1761 u97 97) 98)⟩,⟨(R u124 (R u84 Z2674 84) 124),(R Z6027 u68 68),(R u124 (R u84 Z2674 84) 124),(R u124 (R u84 Z2674 84) 124)⟩⟩,⟨⟨(R (R u72 (R Z401 u68 68) 72) u80 80),Z3850,Z7553,(R (R u72 (R Z401 u68 68) 72) u80 80)⟩,⟨(R u84 (R u72 Z1239 72) 84),(R Z4982 u12 12),(R u84 (R u72 Z1239 72) 84),(R u84 (R u72 Z1239 72) 84)⟩,⟨(R (R Z2052 u8 8) u39 39),(R (R Z5534 u39 39) u103 103),(R (R Z2052 u8 8) u39 39),(R (R Z2052 u8 8) u39 39)⟩,⟨(R u113 Z2927 113),Z6260,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z559,Z4183,Z7804,Z559⟩,⟨Z1403,Z5096,Z1403,Z1403⟩,⟨(R u45 Z2312 45),Z5657,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3158,Z6470,Z3158,Z3158⟩⟩,⟨⟨(R u84 Z921 84),Z4443,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R u29 Z1507 29),Z5192,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R (R Z2487 u80 80) u108 108),Z5788,(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩,⟨Z3351,Z6660,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3651,Z7203,(R u65 Z226 65)⟩,⟨Z1144,(R Z4909 u12 12),Z1144,Z1144⟩,⟨Z1823,Z5452,Z1823,Z1823⟩,⟨Z2769,Z6080,Z2769,Z2769⟩⟩,⟨⟨Z479,Z3881,Z7639,Z479⟩,⟨Z1310,(R Z5002 u12 12),Z1310,Z1310⟩,⟨(R Z2158 u34 34),(R (R Z5559 u39 39) u103 103),(R Z2158 u34 34),(R Z2158 u34 34)⟩,⟨(R u124 Z2985 124),Z6360,(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R (R Z4222 u39 39) u103 103),Z7835,(R u45 (R u29 Z637 29) 45)⟩,⟨(R u124 Z1443 124),Z5117,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨Z2329,(R (R Z5686 u39 39) u103 103),Z2329,Z2329⟩,⟨Z3233,Z6513,Z3233,Z3233⟩⟩,⟨⟨(R u84 Z968 84),Z4487,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R u29 Z1554 29),Z5230,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2515 113),(R (R Z5818 u39 39) u103 103),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3451,Z6685,Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3501,(R Z6809 u68 68),(R u65 Z29 65)⟩,⟨(R u84 (R Z1039 u68 68) 84),Z4555,(R u84 (R Z1039 u68 68) 84),(R u84 (R Z1039 u68 68) 84)⟩,⟨Z1604,(R (R Z5269 u39 39) u103 103),Z1604,Z1604⟩,⟨(R u113 (R u98 Z2558 98) 113),(R Z5966 u68 68),(R u113 (R u98 Z2558 98) 113),(R u113 (R u98 Z2558 98) 113)⟩⟩,⟨⟨(R u72 Z286 72),Z3732,Z7390,(R u72 Z286 72)⟩,⟨Z1180,(R Z4932 u12 12),Z1180,Z1180⟩,⟨Z1924,Z5480,Z1924,Z1924⟩,⟨(R (R Z2836 u103 103) u120 120),Z6156,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨Z508,(R Z4083 u12 12),Z7681,Z508⟩,⟨Z1351,(R (R (R Z5030 u12 12) u39 39) u103 103),Z1351,Z1351⟩,⟨Z2232,Z5601,Z2232,Z2232⟩,⟨Z3037,Z6408,Z3037,Z3037⟩⟩,⟨⟨Z768,Z4334,Z768,Z768⟩,⟨(R u29 Z1473 29),Z5143,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2365 109),(R (R Z5727 u39 39) u103 103),(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨(R u56 Z3278 56),Z6592,(R u56 Z3278 56),(R u56 Z3278 56)⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z3564,(R Z6862 u68 68),(R u98 (R u65 Z71 65) 98)⟩,⟨Z1095,(R (R Z4623 u39 39) u103 103),Z1095,Z1095⟩,⟨(R Z1658 u80 80),Z5298,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u113 Z2612 113),(R Z6006 u68 68),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u72 Z329 72),Z3797,Z7521,(R u72 Z329 72)⟩,⟨Z1203,(R Z4968 u12 12),Z1203,Z1203⟩,⟨(R u98 Z1962 98),Z5516,(R u98 Z1962 98),(R u98 Z1962 98)⟩,⟨(R u56 Z2857 56),Z6220,(R u56 Z2857 56),(R u56 Z2857 56)⟩⟩,⟨⟨Z542,Z4130,(R Z7777 u108 108),Z542⟩,⟨Z1375,Z5066,Z1375,Z1375⟩,⟨(R (R Z2266 u12 12) u60 60),(R (R Z5627 u39 39) u103 103),(R (R Z2266 u12 12) u60 60),(R (R Z2266 u12 12) u60 60)⟩,⟨(R u124 Z3100 124),Z6444,(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4391 u39 39) u103 103),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1495 93),(R (R Z5166 u39 39) u103 103),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨Z2435,(R (R Z5761 u39 39) u103 103),Z2435,Z2435⟩,⟨Z3318,(R Z6636 u108 108),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3596,Z6970,(R u65 Z129 65)⟩,⟨Z1131,Z4686,Z1131,Z1131⟩,⟨(R Z1786 u39 39),Z5433,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u113 Z2714 113),Z6036,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R (R u72 (R Z405 u68 68) 72) u80 80),Z3857,Z7573,(R (R u72 (R Z405 u68 68) 72) u80 80)⟩,⟨(R u29 Z1255 29),(R Z4986 u12 12),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u72 Z2074 72),Z5541,(R u72 Z2074 72),(R u72 Z2074 72)⟩,⟨Z2942,Z6274,Z2942,Z2942⟩⟩,⟨⟨Z563,Z4195,Z7811,Z563⟩,⟨Z1409,Z5102,Z1409,Z1409⟩,⟨(R u109 Z2316 109),(R (R Z5664 u39 39) u103 103),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3181,Z6476,Z3181,Z3181⟩⟩,⟨⟨(R u84 Z925 84),Z4451,(R u84 Z925 84),(R u84 Z925 84)⟩,⟨(R u93 Z1527 93),Z5213,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2494 49),(R (R Z5794 u39 39) u103 103),(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3357,Z6668,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3677,Z7233,(R u65 Z239 65)⟩,⟨Z1148,(R (R (R Z4913 u12 12) u39 39) u103 103),Z1148,Z1148⟩,⟨Z1827,(R (R Z5456 u39 39) u103 103),Z1827,Z1827⟩,⟨Z2779,Z6088,Z2779,Z2779⟩⟩,⟨⟨Z486,Z3885,(R Z7653 u108 108),Z486⟩,⟨Z1321,(R Z5006 u12 12),Z1321,Z1321⟩,⟨(R u98 Z2171 98),(R (R Z5565 u39 39) u103 103),(R u98 Z2171 98),(R u98 Z2171 98)⟩,⟨Z2991,Z6372,Z2991,Z2991⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4230,Z7844,(R u109 (R u93 Z663 93) 109)⟩,⟨(R u84 Z1447 84),Z5122,(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨(R u45 Z2333 45),Z5697,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3242,Z6520,Z3242,Z3242⟩⟩,⟨⟨(R u84 Z972 84),Z4507,(R u84 Z972 84),(R u84 Z972 84)⟩,⟨(R u29 Z1564 29),(R (R Z5239 u39 39) u103 103),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2522,(R (R Z5827 u39 39) u103 103),Z2522,Z2522⟩,⟨Z3456,Z6694,Z3456,Z3456⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3470,Z6708,(R u1 Z9 1)⟩,⟨(R u84 Z1019 84),Z4519,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u29 Z1569 29),Z5246,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 Z2529 49),Z5845,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z267,Z3710,Z7285,Z267⟩,⟨Z1155,(R Z4920 u12 12),Z1155,Z1155⟩,⟨Z1838,Z5463,Z1838,Z1838⟩,⟨(R Z2784 u120 120),Z6114,(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨Z496,(R Z4054 u12 12),Z7662,Z496⟩,⟨Z1329,(R Z5014 u12 12),Z1329,Z1329⟩,⟨Z2197,Z5572,Z2197,Z2197⟩,⟨(R Z3021 u60 60),Z6382,(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨Z696,Z4247,Z7851,Z696⟩,⟨(R u124 Z1452 124),(R (R Z5130 u39 39) u103 103),(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u45 Z2338 45),Z5710,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3259,Z6570,Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3527,(R Z6823 u68 68),(R u1 Z37 1)⟩,⟨(R u29 Z1050 29),(R (R Z4591 u39 39) u103 103),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R u16 Z1623 16),Z5283,(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u49 Z2579 49),(R Z5980 u68 68),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z291,Z3739,Z7501,Z291⟩,⟨Z1190,(R Z4954 u12 12),Z1190,Z1190⟩,⟨(R Z1945 u34 34),(R (R Z5487 u39 39) u103 103),(R Z1945 u34 34),(R Z1945 u34 34)⟩,⟨(R u56 Z2843 56),Z6184,(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨Z524,(R Z4094 u12 12),(R Z7717 u108 108),Z524⟩,⟨Z1357,(R Z5040 u12 12),Z1357,Z1357⟩,⟨(R Z2237 u108 108),(R (R Z5609 u39 39) u103 103),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u124 Z3079 124),(R Z6422 u108 108),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨Z776,Z4346,Z776,Z776⟩,⟨(R u93 Z1484 93),Z5151,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2386 45),Z5736,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3293,Z6608,Z3293,Z3293⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3574,(R Z6870 u68 68),(R u1 Z92 1)⟩,⟨Z1111,(R (R Z4641 u39 39) u103 103),Z1111,Z1111⟩,⟨(R u98 Z1750 98),Z5312,(R u98 Z1750 98),(R u98 Z1750 98)⟩,⟨(R u113 Z2617 113),(R Z6016 u68 68),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z343,Z3826,Z7541,Z343⟩,⟨(R u84 Z1228 84),(R Z4973 u12 12),(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨(R u98 Z1969 98),(R (R Z5524 u39 39) u103 103),(R u98 Z1969 98),(R u98 Z1969 98)⟩,⟨(R u56 Z2864 56),Z6238,(R u56 Z2864 56),(R u56 Z2864 56)⟩⟩,⟨⟨Z547,Z4147,Z7789,Z547⟩,⟨Z1389,Z5088,Z1389,Z1389⟩,⟨(R u45 Z2300 45),Z5641,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6451,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z883,Z4419,Z883,Z883⟩,⟨Z1500,Z5176,Z1500,Z1500⟩,⟨Z2456,Z5769,Z2456,Z2456⟩,⟨Z3328,(R Z6648 u108 108),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),Z3618,Z7029,(R (R Z164 u8 8) u20 20)⟩,⟨Z1137,Z4707,Z1137,Z1137⟩,⟨Z1800,Z5441,Z1800,Z1800⟩,⟨(R u56 Z2737 56),Z6054,(R u56 Z2737 56),(R u56 Z2737 56)⟩⟩,⟨⟨(R u65 Z441 65),Z3874,(R Z7617 u108 108),(R u65 Z441 65)⟩,⟨(R u93 Z1287 93),(R Z4993 u12 12),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 Z2116 109),Z5546,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R Z2967 u60 60),Z6290,(R Z2967 u60 60),(R Z2967 u60 60)⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z4206,(R Z7823 u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨Z1414,(R (R Z5107 u39 39) u103 103),Z1414,Z1414⟩,⟨(R u109 Z2321 109),Z5674,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3206,Z6486,Z3206,Z3206⟩⟩,⟨⟨Z953,Z4474,Z953,Z953⟩,⟨(R u93 Z1532 93),Z5221,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2506 113),Z5801,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3382,Z6676,Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3489,(R Z6763 u68 68),(R u65 Z20 65)⟩,⟨(R u84 Z1026 84),Z4531,(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨(R u93 Z1583 93),Z5253,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 (R u98 Z2551 98) 113),Z5862,(R u113 (R u98 Z2551 98) 113),(R u113 (R u98 Z2551 98) 113)⟩⟩,⟨⟨(R u72 Z275 72),Z3716,Z7312,(R u72 Z275 72)⟩,⟨Z1167,(R Z4925 u12 12),Z1167,Z1167⟩,⟨(R u98 Z1856 98),Z5468,(R u98 Z1856 98),(R u98 Z1856 98)⟩,⟨(R u56 Z2791 56),Z6134,(R u56 Z2791 56),(R u56 Z2791 56)⟩⟩,⟨⟨Z500,(R Z4066 u12 12),(R Z7669 u108 108),Z500⟩,⟨Z1341,(R Z5020 u12 12),Z1341,Z1341⟩,⟨Z2210,Z5580,Z2210,Z2210⟩,⟨(R u124 Z3029 124),Z6392,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨(R Z719 u80 80),Z4315,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u84 Z1456 84),Z5136,(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨(R u109 Z2358 109),Z5718,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3264,Z6578,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3533,(R Z6848 u68 68),(R u1 Z43 1)⟩,⟨(R u93 Z1070 93),Z4602,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1628,(R (R Z5287 u39 39) u103 103),Z1628,Z1628⟩,⟨(R u49 Z2589 49),(R Z5988 u68 68),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z300,Z3759,Z7506,Z300⟩,⟨Z1195,(R (R (R Z4958 u12 12) u39 39) u103 103),Z1195,Z1195⟩,⟨(R Z1949 u34 34),Z5497,(R Z1949 u34 34),(R Z1949 u34 34)⟩,⟨(R u56 Z2847 56),Z6198,(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨(R Z533 u12 12),(R Z4102 u12 12),Z7728,(R Z533 u12 12)⟩,⟨Z1362,(R Z5049 u12 12),Z1362,Z1362⟩,⟨Z2241,Z5616,Z2241,Z2241⟩,⟨(R u124 Z3085 124),Z6430,(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨(R u16 Z793 16),Z4366,(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R u93 Z1488 93),(R (R Z5157 u39 39) u103 103),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2409 109),Z5745,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3300,Z6616,Z3300,Z3300⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3583,(R Z6877 u68 68),(R u1 Z102 1)⟩,⟨Z1117,(R (R Z4647 u39 39) u103 103),Z1117,Z1117⟩,⟨(R u98 Z1756 98),(R (R Z5423 u39 39) u103 103),(R u98 Z1756 98),(R u98 Z1756 98)⟩,⟨(R u124 (R u84 Z2663 84) 124),(R Z6024 u68 68),(R u124 (R u84 Z2663 84) 124),(R u124 (R u84 Z2663 84) 124)⟩⟩,⟨⟨(R u72 Z389 72),Z3843,Z7545,(R u72 Z389 72)⟩,⟨(R u84 (R u72 Z1233 72) 84),(R Z4979 u12 12),(R u84 (R u72 Z1233 72) 84),(R u84 (R u72 Z1233 72) 84)⟩,⟨(R u56 Z2042 56),Z5530,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u49 Z2902 49),Z6246,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z555,(R (R Z4159 u39 39) u103 103),(R Z7797 u108 108),Z555⟩,⟨Z1396,Z5093,Z1396,Z1396⟩,⟨(R u45 Z2305 45),Z5654,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6464,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R Z906 u20 20),Z4435,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u29 Z1504 29),Z5182,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R (R Z2484 u80 80) u108 108),Z5777,(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩,⟨Z3335,Z6654,Z3335,Z3335⟩⟩⟩,⟨⟨⟨Z194,Z3645,(R Z7157 u108 108),Z194⟩,⟨Z1141,(R Z4906 u12 12),Z1141,Z1141⟩,⟨(R Z1815 u97 97),(R (R Z5446 u39 39) u103 103),(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u56 Z2750 56),Z6070,(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨Z459,Z3878,Z7634,Z459⟩,⟨Z1304,(R Z4997 u12 12),Z1304,Z1304⟩,⟨Z2136,Z5553,Z2136,Z2136⟩,⟨(R u124 Z2976 124),Z6353,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z618,Z4215,(R Z7831 u108 108),Z618⟩,⟨Z1440,Z5113,Z1440,Z1440⟩,⟨(R u109 Z2325 109),(R (R Z5681 u39 39) u103 103),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3211,Z6500,Z3211,Z3211⟩⟩,⟨⟨(R Z959 u20 20),(R (R Z4482 u39 39) u103 103),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u93 Z1536 93),(R (R Z5227 u39 39) u103 103),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u113 Z2511 113),Z5810,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3422,Z6682,Z3422,Z3422⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3496,(R Z6794 u68 68),(R u65 Z25 65)⟩,⟨(R u84 (R Z1036 u68 68) 84),Z4547,(R u84 (R Z1036 u68 68) 84),(R u84 (R Z1036 u68 68) 84)⟩,⟨(R u93 Z1593 93),Z5263,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2555 113),(R Z5958 u68 68),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z282,Z3725,Z7369,Z282⟩,⟨Z1172,(R (R (R Z4929 u12 12) u39 39) u103 103),Z1172,Z1172⟩,⟨(R u109 Z1906 109),Z5475,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2831,Z6148,Z2831,Z2831⟩⟩,⟨⟨Z504,(R Z4075 u12 12),Z7678,Z504⟩,⟨Z1348,(R Z5027 u12 12),Z1348,Z1348⟩,⟨Z2215,Z5593,Z2215,Z2215⟩,⟨(R u124 Z3033 124),Z6401,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨Z724,Z4323,Z724,Z724⟩,⟨(R u29 Z1470 29),(R (R Z5140 u39 39) u103 103),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2362 109),Z5724,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨(R u56 Z3272 56),Z6586,(R u56 Z3272 56),(R u56 Z3272 56)⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z3542,(R Z6855 u68 68),(R u98 (R u65 Z68 65) 98)⟩,⟨(R u93 Z1083 93),Z4618,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z1655 u80 80),Z5293,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2603 113),(R Z6000 u68 68),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R (R Z322 u8 8) u39 39),Z3773,Z7510,(R (R Z322 u8 8) u39 39)⟩,⟨Z1199,(R Z4964 u12 12),Z1199,Z1199⟩,⟨(R u98 Z1957 98),Z5508,(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨(R u56 Z2853 56),Z6210,(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨(R Z537 u12 12),(R Z4119 u12 12),Z7770,(R Z537 u12 12)⟩,⟨Z1369,Z5060,Z1369,Z1369⟩,⟨Z2253,Z5624,Z2253,Z2253⟩,⟨(R u124 Z3093 124),Z6438,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4378,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1492 93),Z5163,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2421 109),Z5756,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨(R u124 Z3309 124),(R Z6630 u108 108),(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3591,Z6947,(R u65 Z126 65)⟩,⟨Z1121,Z4667,Z1121,Z1121⟩,⟨(R u98 (R Z1762 u97 97) 98),Z5429,(R u98 (R Z1762 u97 97) 98),(R u98 (R Z1762 u97 97) 98)⟩,⟨Z2705,(R Z6028 u68 68),Z2705,Z2705⟩⟩,⟨⟨(R u72 (R Z402 u68 68) 72),Z3854,Z7557,(R u72 (R Z402 u68 68) 72)⟩,⟨(R u72 Z1241 72),(R (R (R Z4983 u12 12) u39 39) u103 103),(R u72 Z1241 72),(R u72 Z1241 72)⟩,⟨Z2067,Z5536,Z2067,Z2067⟩,⟨(R u113 Z2928 113),Z6262,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z560,Z4186,Z7807,Z560⟩,⟨Z1406,Z5097,Z1406,Z1406⟩,⟨(R u109 Z2313 109),Z5658,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3169,Z6472,Z3169,Z3169⟩⟩,⟨⟨(R u84 Z922 84),Z4446,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u29 Z1508 29),Z5208,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u49 Z2490 49),(R (R Z5789 u39 39) u103 103),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3352,Z6662,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3671,Z7207,(R u65 Z227 65)⟩,⟨Z1145,(R Z4910 u12 12),Z1145,Z1145⟩,⟨Z1824,Z5453,Z1824,Z1824⟩,⟨Z2770,Z6082,Z2770,Z2770⟩⟩,⟨⟨(R Z482 u12 12),Z3882,Z7640,(R Z482 u12 12)⟩,⟨Z1311,(R Z5003 u12 12),Z1311,Z1311⟩,⟨Z2159,(R (R Z5560 u39 39) u103 103),Z2159,Z2159⟩,⟨(R u124 Z2986 124),Z6366,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R (R Z4223 u39 39) u103 103),Z7836,(R u45 (R u29 Z638 29) 45)⟩,⟨(R u84 Z1444 84),Z5118,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u45 Z2330 45),Z5687,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3234,Z6514,Z3234,Z3234⟩⟩,⟨⟨(R u84 Z969 84),Z4494,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨(R u29 Z1555 29),Z5233,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2517 113),(R (R Z5822 u39 39) u103 103),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3452,Z6687,Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3503,(R Z6817 u68 68),(R u65 Z31 65)⟩,⟨(R u84 (R Z1040 u68 68) 84),(R (R Z4559 u39 39) u103 103),(R u84 (R Z1040 u68 68) 84),(R u84 (R Z1040 u68 68) 84)⟩,⟨Z1606,(R (R Z5277 u39 39) u103 103),Z1606,Z1606⟩,⟨Z2575,(R Z5968 u68 68),Z2575,Z2575⟩⟩,⟨⟨(R u72 Z287 72),Z3733,Z7391,(R u72 Z287 72)⟩,⟨Z1181,(R Z4935 u12 12),Z1181,Z1181⟩,⟨Z1928,(R (R Z5481 u39 39) u103 103),Z1928,Z1928⟩,⟨(R (R Z2837 u103 103) u120 120),Z6166,(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩⟩,⟨⟨Z509,(R Z4086 u12 12),Z7682,Z509⟩,⟨Z1353,(R (R (R Z5031 u12 12) u39 39) u103 103),Z1353,Z1353⟩,⟨Z2233,Z5602,Z2233,Z2233⟩,⟨Z3038,Z6414,Z3038,Z3038⟩⟩,⟨⟨(R Z771 u80 80),Z4335,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u29 Z1474 29),Z5146,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2381,(R (R Z5730 u39 39) u103 103),Z2381,Z2381⟩,⟨(R u56 Z3279 56),Z6594,(R u56 Z3279 56),(R u56 Z3279 56)⟩⟩⟩,⟨⟨⟨Z88,Z3566,(R (R Z6863 u68 68) u108 108),Z88⟩,⟨Z1101,(R (R Z4626 u39 39) u103 103),Z1101,Z1101⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5301,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2613 113),(R Z6008 u68 68),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u72 Z331 72),Z3799,Z7531,(R u72 Z331 72)⟩,⟨(R u56 Z1205 56),(R Z4969 u12 12),(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨(R u98 Z1963 98),Z5520,(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨(R u56 Z2858 56),Z6224,(R u56 Z2858 56),(R u56 Z2858 56)⟩⟩,⟨⟨Z543,Z4134,(R Z7781 u108 108),Z543⟩,⟨Z1380,Z5067,Z1380,Z1380⟩,⟨(R (R Z2267 u12 12) u60 60),(R (R Z5630 u39 39) u103 103),(R (R Z2267 u12 12) u60 60),(R (R Z2267 u12 12) u60 60)⟩,⟨(R u124 (R Z3101 u108 108) 124),Z6446,(R u124 (R Z3101 u108 108) 124),(R u124 (R Z3101 u108 108) 124)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4402,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1496 93),(R (R Z5167 u39 39) u103 103),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u16 Z2442 16),(R (R Z5762 u39 39) u103 103),(R u16 Z2442 16),(R u16 Z2442 16)⟩,⟨Z3319,(R Z6637 u108 108),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3613,Z6981,(R u65 Z130 65)⟩,⟨Z1132,Z4691,Z1132,Z1132⟩,⟨(R Z1787 u39 39),Z5434,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2719 113),Z6038,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3861,Z7577,(R u1 Z408 1)⟩,⟨(R u29 Z1266 29),(R Z4989 u12 12),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R (R Z2077 u103 103) u120 120),Z5542,(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨Z2946,Z6276,Z2946,Z2946⟩⟩,⟨⟨Z564,Z4198,Z7814,Z564⟩,⟨Z1410,Z5103,Z1410,Z1410⟩,⟨(R u109 Z2317 109),Z5667,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3182,Z6478,Z3182,Z3182⟩⟩,⟨⟨Z926,Z4462,Z926,Z926⟩,⟨(R u93 Z1528 93),(R (R Z5214 u39 39) u103 103),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2496 49),(R (R Z5795 u39 39) u103 103),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3359,Z6670,Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z244,Z3689,Z7247,Z244⟩,⟨Z1149,(R Z4914 u12 12),Z1149,Z1149⟩,⟨Z1828,Z5457,Z1828,Z1828⟩,⟨Z2780,Z6092,Z2780,Z2780⟩⟩,⟨⟨Z488,Z3886,Z7654,Z488⟩,⟨Z1322,(R Z5007 u12 12),Z1322,Z1322⟩,⟨(R u98 Z2180 98),Z5566,(R u98 Z2180 98),(R u98 Z2180 98)⟩,⟨Z2997,(R Z6374 u108 108),Z2997,Z2997⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4231,Z7845,(R u109 (R u93 Z664 93) 109)⟩,⟨(R u124 (R u84 Z1448 84) 124),Z5125,(R u124 (R u84 Z1448 84) 124),(R u124 (R u84 Z1448 84) 124)⟩,⟨(R u45 Z2334 45),Z5700,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3245,Z6524,Z3245,Z3245⟩⟩,⟨⟨Z979,Z4510,Z979,Z979⟩,⟨(R u29 Z1565 29),Z5240,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2523 49),(R (R Z5830 u39 39) u103 103),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3458,Z6696,Z3458,Z3458⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35234 ok35234)

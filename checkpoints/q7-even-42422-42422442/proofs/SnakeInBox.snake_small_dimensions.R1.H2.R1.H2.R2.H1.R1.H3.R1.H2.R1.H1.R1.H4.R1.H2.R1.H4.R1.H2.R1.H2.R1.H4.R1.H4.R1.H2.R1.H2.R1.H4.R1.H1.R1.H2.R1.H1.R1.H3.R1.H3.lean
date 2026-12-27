import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s37305 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1693417238545760312) (lf 1130538762238869612) (lf 57349)) (node (lf 1368103) (lf 109955994902544) (lf 1153056758496673872) (lf 1368103)) (node (lf 581699) (lf 11543085072) (lf 581699) (lf 581699)) (node (lf 17114587351) (lf 7896026214343152943150) (lf 17114587351) (lf 17114587351))) (node (node (lf 13355901063) (lf 3350935) (lf 9003074034455920082956) (lf 13355901063)) (node (lf 11142112669538808283150) (lf 16107044899) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 119311039013061) (lf 138546787221520) (lf 119311039013061) (lf 119311039013061)) (node (lf 16443547813) (lf 1080973869248512072) (lf 16443547813) (lf 16443547813))) (node (node (lf 9346855575561) (lf 3408183) (lf 1153035863748902932) (lf 9346855575561)) (node (lf 9002857885867424759956) (lf 1144003926154002462) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 62128917192777) (lf 138550545711156) (lf 62128917192777) (lf 62128917192777)) (node (lf 132507057873069) (lf 1130485979371716622) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 221203) (lf 3228003) (lf 7674728341350577111096) (lf 221203)) (node (lf 2056383) (lf 105564055633984) (lf 2056383) (lf 2056383)) (node (lf 6510288981) (lf 900805692481929244) (lf 6510288981) (lf 6510288981)) (node (lf 7986913395) (lf 1130531062167699512) (lf 7986913395) (lf 7986913395)))) (node (node (node (lf 1597575) (lf 141304224719069) (lf 7969741112153366380552) (lf 1597575)) (node (lf 1515687) (lf 131948912074768) (lf 1515687) (lf 1515687)) (node (lf 1026930679425286276) (lf 1080949679992307728) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 141302345474265) (lf 8265105211006091182126) (lf 141302345474265) (lf 141302345474265))) (node (node (lf 2885804043) (lf 3244303) (lf 9076473702282449567758) (lf 2885804043)) (node (lf 8781505959233624260750) (lf 783715955829489692) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 5167996939) (lf 123155772080156) (lf 5167996939) (lf 5167996939)) (node (lf 15638257831) (lf 1144037459110920276) (lf 15638257831) (lf 15638257831))) (node (node (lf 14161191059) (lf 3178821) (lf 8707754997987748134934) (lf 14161191059)) (node (lf 101717107957911) (lf 1008900880973979692) (lf 101717107957911) (lf 101717107957911)) (node (lf 16309182611) (lf 131954281152576) (lf 16309182611) (lf 16309182611)) (node (lf 62129856897071) (lf 1130531059751780372) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 12684861581) (lf 3375473) (lf 1153040264211398712) (lf 12684861581)) (node (lf 4094009373) (lf 1080973869248479299) (lf 4094009373) (lf 4094009373)) (node (lf 778323) (lf 9371720695450234617886) (lf 778323) (lf 778323)) (node (lf 7852433461) (lf 1130522266879852612) (lf 7852433461) (lf 7852433461)))) (node (node (node (lf 4630683653) (lf 141304358953199) (lf 1153035862943596552) (lf 4630683653)) (node (lf 7181017131) (lf 11543273516) (lf 7181017131) (lf 7181017131)) (node (lf 44535120453701) (lf 1144008871808172048) (lf 44535120453701) (lf 44535120453701)) (node (lf 1990885) (lf 1008905279020564532) (lf 1990885) (lf 1990885))) (node (node (lf 24740957921293) (lf 3490077) (lf 7674674275065304383502) (lf 24740957921293)) (node (lf 7717969971) (lf 1080971123422527516) (lf 7717969971) (lf 7717969971)) (node (lf 100344827885064449117683724) (lf 139648580960286) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16175145191) (lf 1130485978969063432) (lf 16175145191) (lf 16175145191))) (node (node (lf 810733704834072708) (lf 3391821) (lf 7674674287159932289060) (lf 810733704834072708)) (node (lf 9076653869361651826838) (lf 963865983540813870) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 65426781003799) (lf 14362001492) (lf 65426781003799) (lf 65426781003799)) (node (lf 16040943791) (lf 1130504672546062372) (lf 16040943791) (lf 16040943791))) (node (node (lf 12953313437) (lf 3391869) (lf 9076734940747651481668) (lf 12953313437)) (node (lf 4362592287) (lf 131948912214083) (lf 4362592287) (lf 4362592287)) (node (lf 2056403) (lf 8265105202209998159902) (lf 2056403) (lf 2056403)) (node (lf 8523800663) (lf 1130537660177088582) (lf 8523800663) (lf 8523800663)))) (node (node (node (lf 2617319431) (lf 141304224555201) (lf 7674674273965792755724) (lf 2617319431)) (node (lf 11068532865973856010252) (lf 13423370312) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 57730333810761) (lf 1080963973643681808) (lf 57730333810761) (lf 57730333810761)) (node (lf 7852597349) (lf 8265105215404137693238) (lf 7852597349) (lf 7852597349))) (node (node (lf 17043571204107) (lf 3260711) (lf 8560226076996030562318) (lf 17043571204107)) (node (lf 64324987297813) (lf 900806791725080606) (lf 64324987297813) (lf 64324987297813)) (node (lf 16040845511) (lf 109962840309806) (lf 16040845511) (lf 16040845511)) (node (lf 68727060930667) (lf 698136016963354636) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 100615985488019) (lf 3277145) (lf 7674674288259443916838) (lf 100615985488019)) (node (lf 499739) (lf 963869282075697204) (lf 499739) (lf 499739)) (node (lf 135804653068487) (lf 8264852999531353325596) (lf 135804653068487) (lf 135804653068487)) (node (lf 132507192107241) (lf 1130512369261789222) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1466531) (lf 1597456) (lf 1153040265150922822) (lf 1466531)) (node (lf 17114325151) (lf 1080987066810892384) (lf 17114325151) (lf 17114325151)) (node (lf 16980386013) (lf 9297969755648862617644) (lf 16980386013) (lf 16980386013)) (node (lf 1144050110474928310) (lf 1130538760896692312) (lf 1144050110474928310) (lf 1144050110474928310))))) (node (node (node (node (lf 286727) (lf 1007731) (lf 140754334613612) (lf 286727)) (node (lf 10847144907794593103878) (lf 10939367440) (lf 1153051261475323992) (lf 10847144907794593103878)) (node (lf 1630403) (lf 12885426192) (lf 1630403) (lf 1630403)) (node (lf 17114587295) (lf 864786791604420654) (lf 17114587295) (lf 17114587295))) (node (node (lf 40133315338247) (lf 3514795) (lf 1153052355886694412) (lf 40133315338247)) (node (lf 11142328850567594819598) (lf 16912449571) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 119310502109321) (lf 1144046255204073488) (lf 119310502109321) (lf 119310502109321)) (node (lf 7449944167) (lf 9372026963314640552008) (lf 7449944167) (lf 7449944167))) (node (node (lf 1224988445433233416) (lf 3391803) (lf 1153055654958497812) (lf 1224988445433233416)) (node (lf 1499191) (lf 878297596391964716) (lf 1499191) (lf 1499191)) (node (lf 12396644407632368042000) (lf 12214435894) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 139104396091565) (lf 1130511268139532302) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 1269907) (lf 3211625) (lf 7969885253729721565240) (lf 1269907)) (node (lf 1400987) (lf 963875879145463872) (lf 1400987) (lf 1400987)) (node (lf 123709622509769) (lf 963856087936237596) (lf 123709622509769) (lf 123709622509769)) (node (lf 16443662547) (lf 1130537659237564472) (lf 16443662547) (lf 16443662547)))) (node (node (node (lf 1335443) (lf 9445872513900345131228) (lf 7305793433487435923464) (lf 1335443)) (node (lf 1515685) (lf 138551552344080) (lf 1515685) (lf 1515685)) (node (lf 12027736542807803314182) (lf 864777994168942608) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 141302345441489) (lf 9298167915131978907694) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 13624254603) (lf 3490065) (lf 8560027918612425900046) (lf 13624254603)) (node (lf 1581231) (lf 878307490923020316) (lf 1581231) (lf 1581231)) (node (lf 44535388921925) (lf 94568603549726) (lf 44535388921925) (lf 44535388921925)) (node (lf 16577781959) (lf 9371954913417183887446) (lf 16577781959) (lf 16577781959))) (node (node (lf 7748434236364146507923) (lf 3293509) (lf 1153030366324899862) (lf 7748434236364146507923)) (node (lf 135802102669479) (lf 1135001675037114412) (lf 135802102669479) (lf 135802102669479)) (node (lf 64327403610181) (lf 13422461000) (lf 64327403610181) (lf 64327403610181)) (node (lf 13503584177088541573222) (lf 140754333892628) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 1302559) (lf 3482023) (lf 9076861034940148318264) (lf 1302559)) (node (lf 12953559213) (lf 13086916684) (lf 12953559213) (lf 12953559213)) (node (lf 614427) (lf 8855220868584682405918) (lf 614427) (lf 614427)) (node (lf 139104664576181) (lf 1130537660042870852) (lf 139104664576181) (lf 139104664576181)))) (node (node (node (lf 11074084997) (lf 9445881521099734106302) (lf 1153049057083326472) (lf 11074084997)) (node (lf 15772000427) (lf 13087653934) (lf 15772000427) (lf 15772000427)) (node (lf 48933703852103) (lf 1080959575597105168) (lf 48933703852103) (lf 48933703852103)) (node (lf 1990887) (lf 9298167918430513791028) (lf 1990887) (lf 1990887))) (node (node (lf 80999653353768227677749252) (lf 3440927) (lf 1153022669206519822) (lf 80999653353768227677749252)) (node (lf 12282388627) (lf 1144003926019784732) (lf 12282388627) (lf 12282388627)) (node (lf 14027415751) (lf 105564659515436) (lf 14027415751) (lf 14027415751)) (node (lf 16175145161) (lf 1130511267736879112) (lf 16175145161) (lf 16175145161))) (node (node (lf 810733704834072708) (lf 3539277) (lf 7674737337554715590692) (lf 810733704834072708)) (node (lf 3825655861) (lf 1135002774548742190) (lf 3825655861) (lf 3825655861)) (node (lf 103367511432038939215151126) (lf 17046683732) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 17114718383) (lf 1130522264732368932) (lf 17114718383) (lf 17114718383))) (node (node (lf 12886196380) (lf 3506557) (lf 1153049061109858372) (lf 12886196380)) (node (lf 8523341879) (lf 138551552344148) (lf 8523341879) (lf 8523341879)) (node (lf 9224371956932425629850) (lf 8855446048566051340318) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 69826975162455) (lf 140754334302278) (lf 69826975162455) (lf 69826975162455)))) (node (node (node (lf 4764852231) (lf 1157564759124213952) (lf 1153022669072302092) (lf 4764852231)) (node (lf 130303739125901) (lf 1597516) (lf 130303739125901) (lf 130303739125901)) (node (lf 99135754527527676485877828) (lf 105558217064464) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7315693605) (lf 900825483691229248) (lf 7315693605) (lf 7315693605))) (node (node (lf 25840603766799) (lf 3391789) (lf 8560262105793049591822) (lf 25840603766799)) (node (lf 101716973740181) (lf 107212987531294) (lf 101716973740181) (lf 101716973740181)) (node (lf 999913480043151502) (lf 123156980039726) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 68727060930661) (lf 882790748511567884) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 118208171532423) (lf 3473755) (lf 1153022670817132582) (lf 118208171532423)) (node (lf 516123) (lf 1144013272338382900) (lf 516123) (lf 516123)) (node (lf 9076798002144061571222) (lf 774704902915325980) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16175194345) (lf 1130531060959739942) (lf 16175194345) (lf 16175194345))) (node (node (lf 10773348927598900822020) (lf 89620801110032) (lf 8560262142076933308496) (lf 10773348927598900822020)) (node (lf 1441187619047702584) (lf 1144037461594194016) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1826911) (lf 900814489111822380) (lf 1826911) (lf 1826911)) (node (lf 7986913337) (lf 140754334449752) (lf 7986913337) (lf 7986913337))))) (node (node (node (node (lf 1106053) (lf 2056427) (lf 140753864188020) (lf 1106053)) (node (lf 15503581351) (lf 5637693456) (lf 1153055660595642472) (lf 15503581351)) (node (lf 46734412161093) (lf 14362001424) (lf 46734412161093) (lf 46734412161093)) (node (lf 12986944728738600517712) (lf 9371846805035894243374) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 1188989884648439812) (lf 3211529) (lf 8559955861018387841038) (lf 1188989884648439812)) (node (lf 12819226791) (lf 17046683683) (lf 12819226791) (lf 12819226791)) (node (lf 128107668906121) (lf 95667980976156) (lf 128107668906121) (lf 128107668906121)) (node (lf 7449927751) (lf 139646433132620) (lf 7449927751) (lf 7449927751))) (node (node (lf 1225023080250834952) (lf 3350935) (lf 7305739397988488773654) (lf 1225023080250834952)) (node (lf 65424767508503) (lf 878307491996762156) (lf 65424767508503) (lf 65424767508503)) (node (lf 132506252353737) (lf 131953610063926) (lf 132506252353737) (lf 132506252353737)) (node (lf 1080994218402152620) (lf 1062934733740933134) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 10478020865789331144716) (lf 3195245) (lf 8560226100085774745656) (lf 10478020865789331144716)) (node (lf 1548349) (lf 1135012670153392192) (lf 1548349) (lf 1548349)) (node (lf 14564376776) (lf 1008892084881096732) (lf 14564376776) (lf 14564376776)) (node (lf 16309182643) (lf 140754334187576) (lf 16309182643) (lf 16309182643)))) (node (node (node (lf 872488965) (lf 9335178535360133824700) (lf 1153029265873731592) (lf 872488965)) (node (lf 1515657) (lf 10940022812) (lf 1515657) (lf 1515657)) (node (lf 15503794375) (lf 1080950779503951888) (lf 15503794375) (lf 15503794375)) (node (lf 9445746397716005191888) (lf 7084369478396991160372) (lf 9445746397716005191888) (lf 9445746397716005191888))) (node (node (lf 7453250302387237781643) (lf 3277077) (lf 7674593210272011567118) (lf 7453250302387237781643)) (node (lf 1974445) (lf 85767007789084) (lf 1974445) (lf 1974445)) (node (lf 42336231399437) (lf 105563719991326) (lf 42336231399437) (lf 42336231399437)) (node (lf 1908841) (lf 9372081019704308629600) (lf 1908841) (lf 1908841))) (node (node (lf 46732801122323) (lf 3260743) (lf 9076734915458884042774) (lf 46732801122323)) (node (lf 135801968418967) (lf 1144021519279570988) (lf 135801968418967) (lf 135801968418967)) (node (lf 102762974726248130400632900) (lf 138551887888456) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 140203907735787) (lf 1130522263792844822) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 10551960982613777399822) (lf 3252619) (lf 1153055657374416952) (lf 10551960982613777399822)) (node (lf 12685058205) (lf 131948912148547) (lf 12685058205) (lf 12685058205)) (node (lf 1810635) (lf 8264961087021922041886) (lf 1810635) (lf 1810635)) (node (lf 138554908754100) (lf 140750642700356) (lf 138554908754100) (lf 138554908754100)))) (node (node (node (lf 13221601413) (lf 141304359002353) (lf 1152999579327774732) (lf 13221601413)) (node (lf 1417261) (lf 12215148598) (lf 1417261) (lf 1417261)) (node (lf 48933166964745) (lf 864790088797028368) (lf 48933166964745) (lf 48933166964745)) (node (lf 1925315) (lf 864791189650931766) (lf 1925315) (lf 1925315))) (node (node (lf 95118293049483) (lf 3178789) (lf 8560172033800502018062) (lf 95118293049483)) (node (lf 31339638579237) (lf 878296495940796446) (lf 31339638579237) (lf 31339638579237)) (node (lf 16040730823) (lf 117659287601196) (lf 16040730823) (lf 16040730823)) (node (lf 109412288176133265261412394) (lf 1130522262853320712) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 47830836371475) (lf 3424597) (lf 8781587017975575740452) (lf 47830836371475)) (node (lf 106115288719541) (lf 864790095440904244) (lf 106115288719541) (lf 106115288719541)) (node (lf 122610110881991) (lf 139652339056726) (lf 122610110881991) (lf 122610110881991)) (node (lf 62129856946257) (lf 1130534359360454692) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 15033958558) (lf 3408255) (lf 1153055658179723332) (lf 15033958558)) (node (lf 12953575607) (lf 1008923970718318659) (lf 12953575607) (lf 12953575607)) (node (lf 8389402717) (lf 9372080983420424912926) (lf 8389402717) (lf 8389402717)) (node (lf 140204310323415) (lf 1062963871671484496) (lf 140204310323415) (lf 140204310323415)))) (node (node (node (lf 9597689991) (lf 3162371) (lf 8707800028486463782924) (lf 9597689991)) (node (lf 15906218125) (lf 14362001443) (lf 15906218125) (lf 15906218125)) (node (lf 128106595147973) (lf 1144019866924613648) (lf 128106595147973) (lf 128106595147973)) (node (lf 15906709733) (lf 1135012667535753280) (lf 15906709733) (lf 15906709733))) (node (node (lf 9961448974183116652550) (lf 3522861) (lf 1153049057485979662) (lf 9961448974183116652550)) (node (lf 103916265447573) (lf 963857187447791646) (lf 103916265447573) (lf 103916265447573)) (node (lf 1071978770662473870) (lf 100067638165556) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 62129722466349) (lf 972854493581082636) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 963857191810515078) (lf 3408225) (lf 7969930279830390702118) (lf 963857191810515078)) (node (lf 1564861) (lf 963870386754863158) (lf 1564861) (lf 1564861)) (node (lf 1777753) (lf 9297933718055750565916) (lf 1777753) (lf 1777753)) (node (lf 17248952557) (lf 1130537658029604902) (lf 17248952557) (lf 17248952557))) (node (node (lf 15369347237) (lf 94562496643088) (lf 1153040265822011472) (lf 15369347237)) (node (lf 175926223011896) (lf 1144046257687216240) (lf 175926223011896) (lf 175926223011896)) (node (lf 8523604055) (lf 1008900880974118956) (lf 8523604055) (lf 8523604055)) (node (lf 7852597337) (lf 1130537662458789992) (lf 7852597337) (lf 7852597337))))) (node (node (node (node (lf 1597573) (lf 14020088513050675216444) (lf 7305586267904576503816) (lf 1597573)) (node (lf 100617059360903) (lf 117660831105040) (lf 1153056760375722092) (lf 100617059360903)) (node (lf 125907571875973) (lf 17046683664) (lf 125907571875973) (lf 125907571875973)) (node (lf 1585320401323098192) (lf 1144009971320061998) (lf 1585320401323098192) (lf 1585320401323098192))) (node (node (lf 13490004101) (lf 3457291) (lf 7305586271203111387150) (lf 13490004101)) (node (lf 16040452239) (lf 734173611149213724) (lf 16040452239) (lf 16040452239)) (node (lf 8560262138234951729288) (lf 109961632350236) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 6912794663) (lf 1135030259721961548) (lf 6912794663) (lf 6912794663))) (node (node (lf 5570224147) (lf 3473729) (lf 1153029266813255702) (lf 5570224147)) (node (lf 65425170161703) (lf 107213927055404) (lf 65425170161703) (lf 65425170161703)) (node (lf 5704933395) (lf 12885524544) (lf 5704933395) (lf 5704933395)) (node (lf 1957999) (lf 140754333843470) (lf 1957999) (lf 1957999))) (node (node (lf 85837127663780156267462668) (lf 3244399) (lf 9076734934150581715000) (lf 85837127663780156267462668)) (node (lf 8389140541) (lf 109964249628744) (lf 8389140541) (lf 8389140541)) (node (lf 761939) (lf 9371954881531346681884) (lf 761939) (lf 761939)) (node (lf 68727329415253) (lf 1130517868833275972) (lf 68727329415253) (lf 68727329415253)))) (node (node (node (lf 1409392645) (lf 14093884496544902529086) (lf 9002902895471056437256) (lf 1409392645)) (node (lf 1044936279761125512) (lf 10603749406) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 14430036103) (lf 900814488306286608) (lf 14430036103) (lf 14430036103)) (node (lf 843843) (lf 8855301945472603127860) (lf 843843) (lf 843843))) (node (node (lf 42332338626571) (lf 3375389) (lf 9076545759876487626766) (lf 42332338626571)) (node (lf 1466419) (lf 963856087935901724) (lf 1466419) (lf 1466419)) (node (lf 59928820162573) (lf 117658348077086) (lf 59928820162573) (lf 59928820162573)) (node (lf 7047258185) (lf 698134917183275016) (lf 7047258185) (lf 7047258185))) (node (node (lf 10182981046450943836164) (lf 3408201) (lf 1153055655092715542) (lf 10182981046450943836164)) (node (lf 7010591510958326464662) (lf 95668450983982) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 102762974726248130400518164) (lf 15033172044) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 17114734831) (lf 1130538756467507222) (lf 17114734831) (lf 17114734831))) (node (node (lf 14966579351) (lf 3539321) (lf 8560181070686570725444) (lf 14966579351)) (node (lf 16980091037) (lf 138551552344140) (lf 16980091037) (lf 16980091037)) (node (lf 1827019) (lf 963857187447865374) (lf 1827019) (lf 1827019)) (node (lf 8523800691) (lf 972886381565771846) (lf 8523800691) (lf 8523800691)))) (node (node (node (lf 7231862348606289805445) (lf 141304358904001) (lf 7969660049559096819724) (lf 7231862348606289805445)) (node (lf 11068316684945203691532) (lf 12886237248) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 44535120437257) (lf 864791188308672528) (lf 44535120437257) (lf 44535120437257)) (node (lf 1597603) (lf 7896107283534492270646) (lf 1597603) (lf 1597603))) (node (node (lf 94567463469188) (lf 3326245) (lf 8707754993589701623822) (lf 94567463469188)) (node (lf 31339638464533) (lf 878300893987373086) (lf 31339638464533) (lf 31339638464533)) (node (lf 16040730767) (lf 139649520484396) (lf 16040730767) (lf 16040730767)) (node (lf 16040943819) (lf 1130534357481406472) (lf 16040943819) (lf 16040943819))) (node (node (lf 10256777031044682629126) (lf 3359063) (lf 1153040262869221412) (lf 10256777031044682629126)) (node (lf 105565532897460) (lf 98966985932852) (lf 105565532897460) (lf 105565532897460)) (node (lf 135804250415255) (lf 138554572243056) (lf 135804250415255) (lf 135804250415255)) (node (lf 1657386792662171752) (lf 140754334023716) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 319523) (lf 3539327) (lf 8781587036667273412678) (lf 319523)) (node (lf 12819292319) (lf 1135024764781297750) (lf 12819292319) (lf 12819292319)) (node (lf 6241820701) (lf 9297942734051098345516) (lf 6241820701) (lf 6241820701)) (node (lf 1144050111280365782) (lf 1130531064315183192) (lf 1144050111280365782) (lf 1144050111280365782)))) (node (node (node (lf 10134610055) (lf 3260675) (lf 9002983962463372509196) (lf 10134610055)) (node (lf 25841409253391) (lf 15033172003) (lf 25841409253391) (lf 25841409253391)) (node (lf 114912455614601) (lf 1080973869248479248) (lf 114912455614601) (lf 114912455614601)) (node (lf 16443613413) (lf 9371909865326282195008) (lf 16443613413) (lf 16443613413))) (node (node (lf 96217938911367) (lf 3506479) (lf 7305658332095684329492) (lf 96217938911367)) (node (lf 134702591025301) (lf 1080971123556745246) (lf 134702591025301) (lf 134702591025301)) (node (lf 44535388905489) (lf 12080283700) (lf 44535388905489) (lf 44535388905489)) (node (lf 110016824881924623630630988) (lf 1130538755796418572) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 7896026205551422750854) (lf 3514795) (lf 1153035864956862502) (lf 7896026205551422750854)) (node (lf 2056381) (lf 1135007172595253302) (lf 2056381) (lf 2056381)) (node (lf 53332287348809) (lf 9371729701549977747484) (lf 53332287348809) (lf 53332287348809)) (node (lf 16175145169) (lf 1130511270958104632) (lf 16175145169) (lf 16175145169))) (node (node (lf 99517413499013) (lf 98966985670672) (lf 9076861048134287851600) (lf 99517413499013)) (node (lf 17248559289) (lf 1144052852273938499) (lf 17248559289) (lf 17248559289)) (node (lf 1843423) (lf 9372080991117006307372) (lf 1843423) (lf 1843423)) (node (lf 1693418338862825560) (lf 1099008061853302892) (lf 1693418338862825560) (lf 1693418338862825560)))))) (node (node (node (node (node (lf 155653) (lf 2056315) (lf 140753326931995) (lf 155653)) (node (lf 30239724199943) (lf 109962102112272) (lf 1153049062452035672) (lf 30239724199943)) (node (lf 614467) (lf 11677319184) (lf 614467) (lf 614467)) (node (lf 14967038111) (lf 8264961095818015064110) (lf 14967038111) (lf 14967038111))) (node (node (lf 13356032135) (lf 3416479) (lf 9076861010750892507148) (lf 13356032135)) (node (lf 11142328850567594852390) (lf 16107462768) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 128107132035269) (lf 139646433067024) (lf 128107132035269) (lf 128107132035269)) (node (lf 15369543845) (lf 1135017065582264392) (lf 15369543845) (lf 15369543845))) (node (node (lf 44531361898509) (lf 3424567) (lf 1153040261795479572) (lf 44531361898509)) (node (lf 9002839869819446395028) (lf 1144001175226966046) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 53331750363153) (lf 139650057355316) (lf 53331750363153) (lf 53331750363153)) (node (lf 139104127639725) (lf 747682759824424974) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 221195) (lf 3309923) (lf 7969876246530466807864) (lf 221195)) (node (lf 1466539) (lf 107215269232704) (lf 1466539) (lf 1466539)) (node (lf 5973385289) (lf 900805693018800156) (lf 5973385289) (lf 5973385289)) (node (lf 7986896947) (lf 1062950677531951160) (lf 7986896947) (lf 7986896947)))) (node (node (node (lf 1204363) (lf 141304224653501) (lf 7674674271766769500168) (lf 1204363)) (node (lf 1368201) (lf 131954482479120) (lf 1368201) (lf 1368201)) (node (lf 125357547602052) (lf 1144000075715018768) (lf 125357547602052) (lf 125357547602052)) (node (lf 15101305049) (lf 9298122879135705120814) (lf 15101305049) (lf 15101305049))) (node (node (lf 80396297311661228071944203) (lf 3375377) (lf 6125057700878335901710) (lf 80396297311661228071944203)) (node (lf 1433773) (lf 878297595318222876) (lf 1433773) (lf 1433773)) (node (lf 12175328511995280900106) (lf 131951865233436) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 16577847527) (lf 1144052852273938516) (lf 16577847527) (lf 16577847527))) (node (node (lf 12013723795) (lf 3195205) (lf 8781541974282720559126) (lf 12013723795)) (node (lf 135802102669491) (lf 1008913530458210348) (lf 135802102669491) (lf 135802102669491)) (node (lf 1089988771729391762) (lf 138551351017536) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 69826572574767) (lf 1062934734143586324) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 14832345229) (lf 3408241) (lf 9003056044246666379320) (lf 14832345229)) (node (lf 8389107757) (lf 1135017065582231619) (lf 8389107757) (lf 8389107757)) (node (lf 778315) (lf 6715398556030482104350) (lf 778315) (lf 778315)) (node (lf 68727329300565) (lf 1130531062973005892) (lf 68727329300565) (lf 68727329300565)))) (node (node (node (lf 4630814725) (lf 141304358887647) (lf 8560262102494514708488) (lf 4630814725)) (node (lf 7181033515) (lf 13087637548) (lf 7181033515) (lf 7181033515)) (node (lf 48933166964805) (lf 819750793317302288) (lf 48933166964805) (lf 48933166964805)) (node (lf 1876163) (lf 1008905279020630068) (lf 1876163) (lf 1876163))) (node (node (lf 42333143965709) (lf 3522845) (lf 7969822180245194080270) (lf 42333143965709)) (node (lf 12282405043) (lf 1134996726765027356) (lf 12282405043) (lf 12282405043)) (node (lf 100344827939109294114947084) (lf 95669054717996) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15638257865) (lf 1130493675550572552) (lf 15638257865) (lf 15638257865))) (node (node (lf 85771907383428) (lf 3440973) (lf 7969822192339821985828) (lf 85771907383428)) (node (lf 9076653868811560468630) (lf 1008901984982138926) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 65426780905495) (lf 15033172052) (lf 65426780905495) (lf 65426780905495)) (node (lf 17114718439) (lf 1130512369127571492) (lf 17114718439) (lf 17114718439))) (node (node (lf 15100797085) (lf 3416479) (lf 1153035866970128452) (lf 15100797085)) (node (lf 8523358271) (lf 131954482479188) (lf 8523358271) (lf 8523358271)) (node (lf 1728667) (lf 8855401012569777553438) (lf 1728667) (lf 1728667)) (node (lf 8523800631) (lf 1130538759688732742) (lf 8523800631) (lf 8523800631)))) (node (node (node (lf 4764803079) (lf 141303419248833) (lf 7969822179145682452492) (lf 4764803079)) (node (lf 11611234469) (lf 622627) (lf 11611234469) (lf 11611234469)) (node (lf 48933703852041) (lf 1135007169977434128) (lf 48933703852041) (lf 48933703852041)) (node (lf 7047258181) (lf 8855446061760190873654) (lf 7047258181) (lf 7047258181))) (node (node (lf 25839664226315) (lf 3309863) (lf 9002947934765865107470) (lf 25839664226315)) (node (lf 93091568025198314593337380) (lf 900827138461597726) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14966907023) (lf 11677564974) (lf 14966907023) (lf 14966907023)) (node (lf 62129722712141) (lf 1130493675819008012) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 118208171532435) (lf 3359067) (lf 7969822193439333613606) (lf 118208171532435)) (node (lf 1007677) (lf 1008905283517022260) (lf 1007677) (lf 1007677)) (node (lf 135804116066455) (lf 6420241642551826022428) (lf 135804116066455) (lf 135804116066455)) (node (lf 141303419363565) (lf 936839992360697894) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 1351717) (lf 89620666875920) (lf 1153049061244076102) (lf 1351717)) (node (lf 9371810785588483047582) (lf 1080987063388209219) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 15101304989) (lf 8264961094718503436332) (lf 15101304989) (lf 15101304989)) (node (lf 9372058511608756486326) (lf 140751984590875) (lf 9372058511608756486326) (lf 9372058511608756486326))))) (node (node (node (node (lf 548871) (lf 2072827) (lf 1130537662861443182) (lf 548871)) (node (lf 10847144912192639614982) (lf 5100822544) (lf 1153055659521900632) (lf 10847144912192639614982)) (node (lf 1663171) (lf 13422362640) (lf 1663171) (lf 1663171)) (node (lf 1843297) (lf 9298023799943902789678) (lf 1843297) (lf 1843297))) (node (node (lf 1188959098322862084) (lf 3547567) (lf 1153056753933271052) (lf 1188959098322862084)) (node (lf 11745452199) (lf 16912769148) (lf 11745452199) (lf 11745452199)) (node (lf 128107668971721) (lf 1144052852273938448) (lf 128107668971721) (lf 128107668971721)) (node (lf 7047274567) (lf 9372081006510169096264) (lf 7047274567) (lf 7047274567))) (node (node (lf 10035389073414974177288) (lf 3473723) (lf 7674584207470803320854) (lf 10035389073414974177288)) (node (lf 31339772796967) (lf 810742501865848876) (lf 31339772796967) (lf 31339772796967)) (node (lf 15101206729) (lf 12214501430) (lf 15101206729) (lf 15101206729)) (node (lf 139104127590573) (lf 891797947900542990) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1269899) (lf 3309929) (lf 9002902921859335503928) (lf 1269899)) (node (lf 2056363) (lf 1008911880586788928) (lf 2056363) (lf 2056363)) (node (lf 123159866687688) (lf 1008892084881031196) (lf 123159866687688) (lf 123159866687688)) (node (lf 16443662515) (lf 1130538758749208632) (lf 16443662515) (lf 16443662515)))) (node (node (node (lf 1597587) (lf 9445872513900345131196) (lf 7674728314962298044424) (lf 1597587)) (node (lf 1351817) (lf 139648916504592) (lf 1351817) (lf 1351817)) (node (lf 98531217821732469624815622) (lf 900806791724777488) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15101272273) (lf 9371954891426951331886) (lf 15101272273) (lf 15101272273))) (node (node (lf 11476787339) (lf 3522833) (lf 6789149494732342476814) (lf 11476787339)) (node (lf 1974447) (lf 900805692213452828) (lf 1974447) (lf 1974447)) (node (lf 59928820162635) (lf 95668115193886) (lf 59928820162635) (lf 59928820162635)) (node (lf 16577781927) (lf 9298239994716249522262) (lf 16577781927) (lf 16577781927))) (node (node (lf 1220629) (lf 3342661) (lf 7969930271034297679894) (lf 1220629)) (node (lf 135802102669463) (lf 1135014320024813612) (lf 135802102669463) (lf 135802102669463)) (node (lf 48933972254741) (lf 117661166649416) (lf 48933972254741) (lf 48933972254741)) (node (lf 110621361578709332567834670) (lf 1130494776001740822) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 10551816850382935736334) (lf 3539313) (lf 1153051259327840312) (lf 10551816850382935736334)) (node (lf 12953559197) (lf 117658683621452) (lf 12953559197) (lf 12953559197)) (node (lf 104576584825608356753915930) (lf 9371729702649489375262) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 139104664461493) (lf 1130538759554515012) (lf 139104664461493) (lf 139104664461493)))) (node (node (node (lf 13221568645) (lf 9445881521099733975230) (lf 9076861008551869251592) (lf 13221568645)) (node (lf 11745452171) (lf 12080930868) (lf 11745452171) (lf 11745452171)) (node (lf 57729796874311) (lf 1135002771930857488) (lf 57729796874311) (lf 57729796874311)) (node (lf 1892547) (lf 9371954894725486215220) (lf 1892547) (lf 1892547))) (node (node (lf 81000833945388945089052676) (lf 3473695) (lf 7305793436785970806798) (lf 81000833945388945089052676)) (node (lf 16308953267) (lf 1144000075715338268) (lf 16308953267) (lf 16308953267)) (node (lf 16040730827) (lf 109962706092076) (lf 16040730827) (lf 16040730827)) (node (lf 1080992019110461640) (lf 1130512367248523272) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 98966516703364) (lf 3244369) (lf 7969930278730879074340) (lf 98966516703364)) (node (lf 4362543159) (lf 1135014320159031342) (lf 4362543159) (lf 4362543159)) (node (lf 119311441748167) (lf 123159664394326) (lf 119311441748167) (lf 119311441748167)) (node (lf 9372026984762366017710) (lf 1130531060825522212) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 15033680028) (lf 3539325) (lf 9003074065242245660740) (lf 15033680028)) (node (lf 4228243487) (lf 139648916504660) (lf 4228243487) (lf 4228243487)) (node (lf 1810525) (lf 9298167906335885885470) (lf 1810525) (lf 1810525)) (node (lf 69826975031351) (lf 972891879123910736) (lf 69826975031351) (lf 69826975031351)))) (node (node (node (lf 2617434119) (lf 9482770506746634698944) (lf 7969876222341210996748) (lf 2617434119)) (node (lf 11611185293) (lf 1335380) (lf 11611185293) (lf 11611185293)) (node (lf 99135754527527676485877768) (lf 105558753935376) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 7852564549) (lf 900825484228100160) (lf 7852564549) (lf 7852564549))) (node (node (lf 25840603750407) (lf 3440941) (lf 9076770939857856561166) (lf 25840603750407)) (node (lf 134702591025331) (lf 89620801552414) (lf 134702591025331) (lf 134702591025331)) (node (lf 1071971074081079438) (lf 131953073193006) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 62129722662989) (lf 1130511268005314572) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 118209782210711) (lf 3539291) (lf 7674737338654227218470) (lf 118209782210711)) (node (lf 1007679) (lf 864791194952532022) (lf 1007679) (lf 1007679)) (node (lf 9076770979996205891734) (lf 7895981168451274506268) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 17248952559) (lf 1062940781927301158) (lf 17248952559) (lf 17248952559))) (node (node (lf 88255274414894044026257412) (lf 86865915133968) (lf 8781623070961850581072) (lf 88255274414894044026257412)) (node (lf 1441187619047702584) (lf 1135039058432458864) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 6510338135) (lf 9371846803936382615596) (lf 6510338135) (lf 6510338135)) (node (lf 7986815065) (lf 1062977065811017832) (lf 7986815065) (lf 7986815065))))) (node (node (node (node (lf 1138821) (lf 2072701) (lf 140754334679156) (lf 1138821)) (node (lf 12282290311) (lf 13086916624) (lf 9076870070726705397868) (lf 12282290311)) (node (lf 55530505183301) (lf 15033171984) (lf 55530505183301) (lf 55530505183301)) (node (lf 1585320401457348696) (lf 95663149383726) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 1188989885118226438) (lf 3260681) (lf 6124994650483552600078) (lf 1188989885118226438)) (node (lf 11745419407) (lf 17046986878) (lf 11745419407) (lf 11745419407)) (node (lf 8560262142083443769540) (lf 98966515908636) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7449927719) (lf 1008923970718318668) (lf 7449927719) (lf 7449927719))) (node (node (lf 1543675923) (lf 3375425) (lf 7674674279463350894614) (lf 1543675923)) (node (lf 30239992635415) (lf 900814488306475052) (lf 30239992635415) (lf 30239992635415)) (node (lf 131956429430984) (lf 138550679928886) (lf 131956429430984) (lf 131956429430984)) (node (lf 1135039063399415980) (lf 1107970730014720014) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 10478164980977407000588) (lf 3244397) (lf 8707800052675719594040) (lf 10478164980977407000588)) (node (lf 4362575925) (lf 1135014321366990912) (lf 4362575925) (lf 4362575925)) (node (lf 123159866687688) (lf 1134992876326518812) (lf 123159866687688) (lf 123159866687688)) (node (lf 9224480056519836713138) (lf 891820488761327684) (lf 9224480056519836713138) (lf 9224480056519836713138)))) (node (node (node (lf 1409359877) (lf 2089087) (lf 7674737322161552801800) (lf 1409359877)) (node (lf 1908921) (lf 10469531676) (lf 1908921) (lf 1908921)) (node (lf 127008023060679) (lf 1134993975837704208) (lf 127008023060679) (lf 127008023060679)) (node (lf 843877) (lf 8264961099116549947444) (lf 843877) (lf 843877))) (node (node (lf 1155085) (lf 3211543) (lf 7969741115451901263886) (lf 1155085)) (node (lf 16174817453) (lf 107212853313564) (lf 16174817453) (lf 16174817453)) (node (lf 59928820162629) (lf 109961766567966) (lf 59928820162629) (lf 59928820162629)) (node (lf 7584161895) (lf 137997836312584) (lf 7584161895) (lf 7584161895))) (node (node (lf 46732801187861) (lf 3293511) (lf 1153035863883120662) (lf 46732801187861)) (node (lf 105015642742935) (lf 819750800632234030) (lf 105015642742935) (lf 105015642742935)) (node (lf 102762089264516544363790356) (lf 139651399532616) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16175194347) (lf 1130531059885998102) (lf 16175194347) (lf 16175194347))) (node (node (lf 86441664369572064459407374) (lf 3375481) (lf 1153056756886061112) (lf 86441664369572064459407374)) (node (lf 16980091061) (lf 131954482479180) (lf 16980091061) (lf 16980091061)) (node (lf 2056413) (lf 7896107270340352737310) (lf 2056413) (lf 2056413)) (node (lf 134706416615604) (lf 140754334285892) (lf 134706416615604) (lf 134706416615604)))) (node (node (node (lf 11074183301) (lf 141304359002337) (lf 6789068428839538032652) (lf 11074183301)) (node (lf 24741897609229) (lf 12214362166) (lf 24741897609229) (lf 24741897609229)) (node (lf 57729259986953) (lf 900818886352863248) (lf 57729259986953) (lf 57729259986953)) (node (lf 1925283) (lf 9298023804341949300790) (lf 1925283) (lf 1925283))) (node (node (lf 95118293049477) (lf 3195173) (lf 7674737325460087685134) (lf 95118293049477)) (node (lf 31339638579221) (lf 783713201077731358) (lf 31339638579221) (lf 31339638579221)) (node (lf 14027382927) (lf 123156845821996) (lf 14027382927) (lf 14027382927)) (node (lf 16040960235) (lf 1130531058946473992) (lf 16040960235) (lf 16040960235))) (node (node (lf 30238650327047) (lf 3473749) (lf 9002947946860493013028) (lf 30238650327047)) (node (lf 12416639157) (lf 878307492533633076) (lf 12416639157) (lf 12416639157)) (node (lf 122610110881943) (lf 131956428636256) (lf 122610110881943) (lf 122610110881943)) (node (lf 62129856913489) (lf 1130537657895387172) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 15033958556) (lf 3441023) (lf 7969930297422576746566) (lf 15033958556)) (node (lf 12953575583) (lf 1008923977362178134) (lf 12953575583) (lf 12953575583)) (node (lf 6510321693) (lf 6641611587432091074604) (lf 6510321693) (lf 6510321693)) (node (lf 140204310323383) (lf 1130537660848177232) (lf 140204310323383) (lf 140204310323383)))) (node (node (node (lf 10134560903) (lf 3187075) (lf 1153035863212032012) (lf 10134560903)) (node (lf 130303739076749) (lf 14362632278) (lf 130303739076749) (lf 130303739076749)) (node (lf 110514274869385) (lf 109956263641104) (lf 110514274869385) (lf 110514274869385)) (node (lf 16443580645) (lf 963875879145603136) (lf 16443580645) (lf 16443580645))) (node (node (lf 9961448981879698046982) (lf 3359023) (lf 9076861011850404134926) (lf 9961448981879698046982)) (node (lf 134702859493557) (lf 1008893184392585246) (lf 134702859493557) (lf 134702859493557)) (node (lf 1712209) (lf 105565196386356) (lf 1712209) (lf 1712209)) (node (lf 68726792429645) (lf 1130531059214909452) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 963870386419851410) (lf 3440993) (lf 8560226090190170095654) (lf 963870386419851410)) (node (lf 1548467) (lf 1008906383028650038) (lf 1548467) (lf 1548467)) (node (lf 53332287348821) (lf 9371720694350722990108) (lf 53332287348821) (lf 53332287348821)) (node (lf 16175177937) (lf 1130538757541249062) (lf 16175177937) (lf 16175177937))) (node (node (lf 12148056197) (lf 107213926793232) (lf 9003056057440805912656) (lf 12148056197)) (node (lf 1581247) (lf 1144046255204073539) (lf 1581247) (lf 1581247)) (node (lf 6376054815) (lf 8855446056262632734764) (lf 6376054815) (lf 6376054815)) (node (lf 7852597305) (lf 1130538761970434152) (lf 7852597305) (lf 7852597305))))) (node (node (node (node (lf 1138823) (lf 14020088513050138345532) (lf 1153003977105915912) (lf 1138823)) (node (lf 8486322024707295297670) (lf 123156241842192) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 125357748953282) (lf 711654505045000208) (lf 125357748953282) (lf 125357748953282)) (node (lf 15101321433) (lf 963865983540953134) (lf 15101321433) (lf 15101321433))) (node (node (lf 109960357789828) (lf 3195149) (lf 7674521152677973508110) (lf 109960357789828)) (node (lf 96218744414351) (lf 711654507528044572) (lf 96218744414351) (lf 96218744414351)) (node (lf 8560262142083443769480) (lf 10469605404) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16040927463) (lf 1144037459110920268) (lf 16040927463) (lf 16040927463))) (node (node (lf 82814444134824463330082835) (lf 3506497) (lf 7674737329858134196246) (lf 82814444134824463330082835)) (node (lf 65424633159703) (lf 963864889196724268) (lf 65424633159703) (lf 65424633159703)) (node (lf 7718232147) (lf 12885590080) (lf 7718232147) (lf 7718232147)) (node (lf 69826572574827) (lf 1130493676355878932) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 10537312397) (lf 3285391) (lf 1153035866164822072) (lf 10537312397)) (node (lf 4094074925) (lf 109956800512067) (lf 4094074925) (lf 4094074925)) (node (lf 761931) (lf 9372080982320913285148) (lf 761931) (lf 761931)) (node (lf 68727329415221) (lf 972885277557686299) (lf 68727329415221) (lf 68727329415221)))) (node (node (node (lf 2483134469) (lf 14093884496544902398014) (lf 1153030365385375752) (lf 2483134469)) (node (lf 1400875) (lf 13087522846) (lf 1400875) (lf 1400875)) (node (lf 127008023044231) (lf 94563100622864) (lf 127008023044231) (lf 127008023044231)) (node (lf 106994141370981130044981282) (lf 9298023803242437673012) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 42334217674763) (lf 3391773) (lf 1153012773601722382) (lf 42334217674763)) (node (lf 3691421747) (lf 1008895937198424092) (lf 3691421747) (lf 3691421747)) (node (lf 59928551661581) (lf 123155906297886) (lf 59928551661581) (lf 59928551661581)) (node (lf 7584161865) (lf 1130480481410842632) (lf 7584161865) (lf 7584161865))) (node (node (lf 10182981059645083369476) (lf 3424585) (lf 6789149506826970382372) (lf 10182981059645083369476)) (node (lf 9076653869361651925158) (lf 107214061273134) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1761367) (lf 16107044940) (lf 1761367) (lf 1761367)) (node (lf 140203907735727) (lf 140747891458070) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 12819095695) (lf 3187075) (lf 1153030369411907652) (lf 12819095695)) (node (lf 1564735) (lf 139648916504652) (lf 1564735) (lf 1564735)) (node (lf 2056415) (lf 1008893184392658974) (lf 2056415) (lf 2056415)) (node (lf 7986896983) (lf 1130522267014070342) (lf 7986896983) (lf 7986896983)))) (node (node (node (lf 1105927) (lf 141304358772929) (lf 9002677717688710758412) (lf 1105927)) (node (lf 11068532865973856059428) (lf 12885450816) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 57730333745221) (lf 900819985864507408) (lf 57730333745221) (lf 57730333745221)) (node (lf 8929278100447367282850) (lf 9298059833138968330294) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 94568470126730) (lf 3162407) (lf 8781541969884674048014) (lf 94568470126730)) (node (lf 64325255864357) (lf 819744752982736926) (lf 64325255864357) (lf 64325255864357)) (node (lf 16040681671) (lf 98967723868206) (lf 16040681671) (lf 16040681671)) (node (lf 16040943787) (lf 1130537656016338952) (lf 16040943787) (lf 16040943787))) (node (node (lf 10256777044239291965458) (lf 3408215) (lf 9076861023945032040484) (lf 10256777044239291965458)) (node (lf 516157) (lf 98961684193332) (lf 516157) (lf 516157)) (node (lf 135804116164807) (lf 139654083887216) (lf 135804116164807) (lf 135804116164807)) (node (lf 1657386792662171728) (lf 1130504672680280102) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 1351843) (lf 1335363) (lf 9076734941847163109446) (lf 1351843)) (node (lf 17114325175) (lf 1135024766928781398) (lf 17114325175) (lf 17114325175)) (node (lf 8389369933) (lf 9371729710346070769708) (lf 8389369933) (lf 8389369933)) (node (lf 1144050111280365750) (lf 1062968269717995608) (lf 1144050111280365750) (lf 1144050111280365750)))) (node (node (node (lf 11208351879) (lf 3285391) (lf 1153040261258608652) (lf 11208351879)) (node (lf 61026049810471) (lf 15033720928) (lf 61026049810471) (lf 61026049810471)) (node (lf 128107668906183) (lf 1144024264971190288) (lf 128107668906183) (lf 128107668906183)) (node (lf 15906676933) (lf 8855446067257749012544) (lf 15906676933) (lf 15906676933))) (node (node (lf 10671480967) (lf 3391797) (lf 1153022669609173012) (lf 10671480967)) (node (lf 134702322458773) (lf 1134996726899245086) (lf 134702322458773) (lf 134702322458773)) (node (lf 62128917192781) (lf 117659824472116) (lf 62128917192781) (lf 62128917192781)) (node (lf 110016824881924623630630956) (lf 140747891376140) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 1269787) (lf 3539297) (lf 1153040263003439142) (lf 1269787)) (node (lf 1564851) (lf 1135014320695902262) (lf 1564851) (lf 1564851)) (node (lf 6510288983) (lf 8264952078723155656732) (lf 6510288983) (lf 6510288983)) (node (lf 17248952529) (lf 1130512370469748792) (lf 17248952529) (lf 17248952529))) (node (node (lf 125906229502117) (lf 100066497314832) (lf 1153051260938453072) (lf 125906229502117)) (node (lf 17248559289) (lf 1144052856904466556) (lf 17248559289) (lf 17248559289)) (node (lf 17114603743) (lf 7084360467899201519662) (lf 17114603743) (lf 17114603743)) (node (lf 1693418338862825528) (lf 1108015258624950299) (lf 1693418338862825528) (lf 1693418338862825528)))))) (node (node (node (node (node (lf 548869) (lf 1024123) (lf 140753327317100) (lf 548869)) (node (lf 10846928735012479320070) (lf 109955995164688) (lf 9003074076237361938520) (lf 10846928735012479320070)) (node (lf 680003) (lf 12080021520) (lf 680003) (lf 680003)) (node (lf 2089183) (lf 9371765740242601426990) (lf 2089183) (lf 2089183))) (node (node (lf 7305658333200028598407) (lf 3449251) (lf 1153051256375050252) (lf 7305658333200028598407)) (node (lf 11142328842320922066958) (lf 16107044931) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 114912455598217) (lf 138546787287056) (lf 114912455598217) (lf 114912455598217)) (node (lf 9003074085041038983332) (lf 1144024264971223112) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 44531361898505) (lf 3277113) (lf 9076861015148939018260) (lf 44531361898505)) (node (lf 9002857884217955877012) (lf 1144021518340046878) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 62127843385361) (lf 105565330604086) (lf 62127843385361) (lf 62127843385361)) (node (lf 139104396091621) (lf 1130494775464869902) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 1286299) (lf 3342691) (lf 1153029269094957112) (lf 1286299)) (node (lf 1466523) (lf 105564055699520) (lf 1466523) (lf 1466523)) (node (lf 6510288969) (lf 9298059818845317169180) (lf 6510288969) (lf 6510288969)) (node (lf 111830139851395719213236274) (lf 1130533261190987832) (lf 111830139851395719213236274) (lf 111830139851395719213236274)))) (node (node (node (lf 1335435) (lf 139104664527069) (lf 7969822176946659196936) (lf 1335435)) (node (lf 1908903) (lf 138549404860432) (lf 1908903) (lf 1908903)) (node (lf 1630279) (lf 774706000279355408) (lf 1630279) (lf 1630279)) (node (lf 15101305041) (lf 9371909855430677545006) (lf 15101305041) (lf 15101305041))) (node (node (lf 9597722763) (lf 3408145) (lf 7674584203072756809742) (lf 9597722763)) (node (lf 12953444525) (lf 810737553593761820) (lf 12953444525) (lf 12953444525)) (node (lf 1925323) (lf 138548935098396) (lf 1925323) (lf 1925323)) (node (lf 16040911047) (lf 8855446079352376918102) (lf 16040911047) (lf 16040911047))) (node (node (lf 14161207443) (lf 3227973) (lf 9002902903167637831702) (lf 14161207443)) (node (lf 135802505339063) (lf 1080958479508570156) (lf 135802505339063) (lf 135802505339063)) (node (lf 64327135158341) (lf 139650862661696) (lf 64327135158341) (lf 64327135158341)) (node (lf 69826438324271) (lf 1130537656821645332) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 14832607389) (lf 3441009) (lf 1153049060304551992) (lf 14832607389)) (node (lf 8389107741) (lf 1135017070347386952) (lf 8389107741) (lf 8389107741)) (node (lf 1007711) (lf 7895990176750040891422) (lf 1007711) (lf 1007711)) (node (lf 68727329300533) (lf 1062957274601717828) (lf 68727329300533) (lf 68727329300533)))) (node (node (node (lf 9463472261) (lf 140204310388959) (lf 8781623031379431981064) (lf 9463472261)) (node (lf 11745468587) (lf 11678277678) (lf 11745468587) (lf 11745468587)) (node (lf 57729259987013) (lf 864786790262095888) (lf 57729259987013) (lf 57729259987013)) (node (lf 1876131) (lf 8265105214304626065460) (lf 1876131) (lf 1876131))) (node (node (lf 42334217707533) (lf 3359007) (lf 8560117990604973473806) (lf 42334217707533)) (node (lf 12148170899) (lf 1134992876326379548) (lf 12148170899) (lf 12148170899)) (node (lf 100344827939107644646129676) (lf 98967589650476) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 132506789388489) (lf 1130494775062216712) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 98966516703378) (lf 3457357) (lf 1153022670682914852) (lf 98966516703378)) (node (lf 1515577) (lf 1008913530592428078) (lf 1515577) (lf 1515577)) (node (lf 103367511432038939215151174) (lf 16107044948) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 140203773452463) (lf 936838892849070116) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 15101075615) (lf 3441021) (lf 8560262135479863541828) (lf 15101075615)) (node (lf 4228309039) (lf 138549404860500) (lf 4228309039) (lf 4228309039)) (node (lf 2056395) (lf 9298122870339612098590) (lf 2056395) (lf 2056395)) (node (lf 7986667575) (lf 140750777180230) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 1543626759) (lf 1157564759124345056) (lf 8707691942095406694412) (lf 1543626759)) (node (lf 11611234445) (lf 1335372) (lf 11611234445) (lf 11611234445)) (node (lf 57729796874249) (lf 1144014369366392848) (lf 57729796874249) (lf 57729796874249)) (node (lf 7047258149) (lf 9298167919530025418806) (lf 7047258149) (lf 7047258149))) (node (node (lf 17043571204103) (lf 3326247) (lf 9076734911060837531662) (lf 17043571204103)) (node (lf 93091568025198314593337364) (lf 89620801486878) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 16040648847) (lf 11677630510) (lf 16040648847) (lf 16040648847)) (node (lf 68726792478797) (lf 1130494775330652172) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 118209782145171) (lf 3391835) (lf 8707691956389057855526) (lf 118209782145171)) (node (lf 516147) (lf 1008913530995081268) (lf 516147) (lf 516147)) (node (lf 9076798002144061571270) (lf 6641602571436743295004) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16175194349) (lf 1130517866820010022) (lf 16175194349) (lf 16175194349))) (node (node (lf 10773132750418740527108) (lf 85766403489808) (lf 9076861042636729712710) (lf 10773132750418740527108)) (node (lf 1581121) (lf 1135030262339436640) (lf 1581121) (lf 1581121)) (node (lf 16980353181) (lf 9297978762848117375020) (lf 16980353181) (lf 16980353181)) (node (lf 7986913385) (lf 140751985139800) (lf 7986913385) (lf 7986913385))))) (node (node (node (node (lf 548883) (lf 2089211) (lf 140754334629998) (lf 548883)) (node (lf 12282355879) (lf 13086851088) (lf 1153056759033544792) (lf 12282355879)) (node (lf 1728707) (lf 622608) (lf 1728707) (lf 1728707)) (node (lf 53332690018385) (lf 900815588086579246) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 9740205138888510980100) (lf 3383707) (lf 6124985643284297842702) (lf 9740205138888510980100)) (node (lf 11745452175) (lf 16912449603) (lf 11745452175) (lf 11745452175)) (node (lf 119311039013001) (lf 86871887822876) (lf 119311039013001) (lf 119311039013001)) (node (lf 7047274535) (lf 123151745450060) (lf 7047274535) (lf 7047274535))) (node (node (lf 1225023080250851340) (lf 3506491) (lf 7305658333195195957270) (lf 1225023080250851340)) (node (lf 31339772698647) (lf 819749701120606252) (lf 31339772698647) (lf 31339772698647)) (node (lf 16174948553) (lf 117659958689846) (lf 16174948553) (lf 16174948553)) (node (lf 1135039063399416036) (lf 936833944174329870) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 1286173) (lf 3342697) (lf 1153030368606601272) (lf 1286173)) (node (lf 2056347) (lf 1080969474624847936) (lf 2056347) (lf 2056347)) (node (lf 123159866687688) (lf 1144000075715411996) (lf 123159866687688) (lf 123159866687688)) (node (lf 16577880275) (lf 140749836845083) (lf 16577880275) (lf 16577880275)))) (node (node (node (lf 7158066364012550996100) (lf 9445872513900345000124) (lf 7969876220142187741192) (lf 7158066364012550996100)) (node (lf 1908901) (lf 139646432993296) (lf 1908901) (lf 1908901)) (node (lf 12027736550504384708614) (lf 86866519113744) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 17248821465) (lf 9372026949020989390894) (lf 17248821465) (lf 17248821465))) (node (node (lf 13624270987) (lf 3424531) (lf 7231871352502177021966) (lf 13624270987)) (node (lf 16174817455) (lf 900827138327379996) (lf 16174817455) (lf 16174817455)) (node (lf 44535388921869) (lf 98966650126366) (lf 44535388921869) (lf 44535388921869)) (node (lf 15503777959) (lf 9298240000213807661152) (lf 15503777959) (lf 15503777959))) (node (node (lf 29139004465171) (lf 3162439) (lf 8560226081394077073430) (lf 29139004465171)) (node (lf 100617327796375) (lf 1144008874291871788) (lf 100617327796375) (lf 100617327796375)) (node (lf 64327672045637) (lf 123158724870216) (lf 64327672045637) (lf 64327672045637)) (node (lf 13503521126143666995246) (lf 1130504671606538262) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 10551960965571011592206) (lf 3359091) (lf 9003083065844430651448) (lf 10551960965571011592206)) (node (lf 16980123837) (lf 123156241842252) (lf 16980123837) (lf 16980123837)) (node (lf 1827037) (lf 8264952079822667284510) (lf 1827037) (lf 1827037)) (node (lf 138554908754148) (lf 140750642249755) (lf 138554908754148) (lf 138554908754148)))) (node (node (node (lf 10000375941) (lf 9445881521099197104318) (lf 1153051256106614792) (lf 10000375941)) (node (lf 15772016811) (lf 12080144436) (lf 15772016811) (lf 15772016811)) (node (lf 44535120453641) (lf 1144009971319816208) (lf 44535120453641) (lf 44535120453641)) (node (lf 1892515) (lf 7379562420672666271798) (lf 1892515) (lf 1892515))) (node (node (lf 81000834017446539126980612) (lf 3490079) (lf 7674728318260832927758) (lf 81000834017446539126980612)) (node (lf 8929043885775664726162) (lf 1144021518205829148) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 14027415695) (lf 11543347244) (lf 14027415695) (lf 14027415695)) (node (lf 7449976939) (lf 936833943771676680) (lf 7449976939) (lf 7449976939))) (node (node (lf 1237015) (lf 3375445) (lf 8560226089090658467876) (lf 1237015)) (node (lf 4362543157) (lf 1144009973803499566) (lf 4362543157) (lf 4362543157)) (node (lf 135804250415315) (lf 131955757547606) (lf 135804250415315) (lf 135804250415315)) (node (lf 1974385) (lf 1062939682415673380) (lf 1974385) (lf 1974385))) (node (node (lf 123158188507292) (lf 3359103) (lf 9076861041537218084932) (lf 123158188507292)) (node (lf 8523341871) (lf 139646433132611) (lf 8523341871) (lf 8523341871)) (node (lf 6510321749) (lf 9371954882630858309662) (lf 6510321749) (lf 6510321749)) (node (lf 140204310421719) (lf 1130522267685158992) (lf 140204310421719) (lf 140204310421719)))) (node (node (node (lf 4764917767) (lf 1157564758318907584) (lf 1153029266142167052) (lf 4764917767)) (node (lf 15906218149) (lf 688195) (lf 15906218149) (lf 15906218149)) (node (lf 114912455614661) (lf 1080969471201902608) (lf 114912455614661) (lf 114912455614661)) (node (lf 7852564517) (lf 9371846814931498893376) (lf 7852564517) (lf 7852564517))) (node (node (lf 81604190059559036492267526) (lf 3457325) (lf 1153040261392826382) (lf 81604190059559036492267526)) (node (lf 134702322573477) (lf 86867056287774) (lf 134702322573477) (lf 134702322573477)) (node (lf 1071978771065159822) (lf 138550143057966) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 68727060930637) (lf 936833944040112140) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 118209782145159) (lf 3318163) (lf 7969885243834116915238) (lf 118209782145159)) (node (lf 417835) (lf 900819985864613942) (lf 417835) (lf 417835)) (node (lf 9076798002144061472918) (lf 8264916049926136627228) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16175194321) (lf 1130533259983028262) (lf 16175194321) (lf 16175194321))) (node (node (lf 12148121765) (lf 107212987154448) (lf 9002983999846767853648) (lf 12148121765)) (node (lf 175926223028284) (lf 1135039055815114819) (lf 175926223028284) (lf 175926223028284)) (node (lf 8523620447) (lf 963864884029259820) (lf 8523620447) (lf 8523620447)) (node (lf 7986815033) (lf 1130533264412213352) (lf 7986815033) (lf 7986815033))))) (node (node (node (node (lf 1204357) (lf 14020088513050675347548) (lf 140754334695542) (lf 1204357)) (node (lf 15503646887) (lf 117658683621392) (lf 9076897092324469669996) (lf 15503646887)) (node (lf 97926681079912863791333380) (lf 16107044880) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1585320401457348688) (lf 1008901980485681198) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 1188989885118226436) (lf 3293449) (lf 6789077437138304417806) (lf 1188989885118226436)) (node (lf 16040452263) (lf 17046683715) (lf 16040452263) (lf 16040452263)) (node (lf 7969930299079227113608) (lf 100066027552796) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 7986798663) (lf 1144031961552699468) (lf 7986798663) (lf 7986798663))) (node (node (lf 5570207763) (lf 3408193) (lf 7969822184643240591382) (lf 5570207763)) (node (lf 65424633258023) (lf 900827139401121836) (lf 65424633258023) (lf 65424633258023)) (node (lf 1728595) (lf 139650191573046) (lf 1728595) (lf 1728595)) (node (lf 1135037413930598572) (lf 1130538755930636302) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 10478164998020038606868) (lf 3162479) (lf 8781587028970692018232) (lf 10478164998020038606868)) (node (lf 4362575917) (lf 1144019869408149568) (lf 4362575917) (lf 4362575917)) (node (lf 15034163400) (lf 9371909845535072895004) (lf 15034163400) (lf 15034163400)) (node (lf 2007157) (lf 1130512371275055172) (lf 2007157) (lf 2007157)))) (node (node (node (lf 2483101701) (lf 69826975227967) (lf 7969885227341442498568) (lf 2483101701)) (node (lf 1908873) (lf 13087506460) (lf 1908873) (lf 1908873)) (node (lf 118210990497927) (lf 1144001175226662928) (lf 118210990497927) (lf 118210990497927)) (node (lf 827459) (lf 864790089602433076) (lf 827459) (lf 827459))) (node (node (lf 15944059559947) (lf 3277079) (lf 8560036925811680657422) (lf 15944059559947)) (node (lf 1974465) (lf 85767544659996) (lf 1974465) (lf 1974465)) (node (lf 44535388872717) (lf 10603823134) (lf 44535388872717) (lf 44535388872717)) (node (lf 7047274569) (lf 129752774959212) (lf 7047274569) (lf 7047274569))) (node (node (lf 46732801122309) (lf 3342663) (lf 1153040261929697302) (lf 46732801122309)) (node (lf 135802505322663) (lf 819750794189783086) (lf 135802505322663) (lf 135802505322663)) (node (lf 102762974726248130400632852) (lf 688204) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 140203907735783) (lf 1062934734277804054) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 10671546511) (lf 3424633) (lf 7674737355146901635140) (lf 10671546511)) (node (lf 12684992669) (lf 138549404860492) (lf 12684992669) (lf 12684992669)) (node (lf 1810587) (lf 8265042151815214858270) (lf 1810587) (lf 1810587)) (node (lf 138554908639412) (lf 936857584546742342) (lf 138554908639412) (lf 138554908639412)))) (node (node (node (lf 13221666949) (lf 141304359002305) (lf 7231790286609372577804) (lf 13221666949)) (node (lf 59926403964965) (lf 13087719478) (lf 59926403964965) (lf 59926403964965)) (node (lf 48933703852101) (lf 98961684070416) (lf 48933703852101) (lf 48933703852101)) (node (lf 1990851) (lf 9371810780636921724982) (lf 1990851) (lf 1990851))) (node (node (lf 774704907278172292) (lf 3227941) (lf 7969885230639977381902) (lf 774704907278172292)) (node (lf 29140480991253) (lf 810737553727979550) (lf 29140480991253) (lf 29140480991253)) (node (lf 16040845521) (lf 131952938975276) (lf 16040845521) (lf 16040845521)) (node (lf 15906726091) (lf 1062934733338279944) (lf 15906726091) (lf 15906726091))) (node (node (lf 47830836371463) (lf 3490133) (lf 9076734923155465437220) (lf 47830836371463)) (node (lf 12953526455) (lf 900827139937992756) (lf 12953526455) (lf 12953526455)) (node (lf 135804250415303) (lf 138553498501216) (lf 135804250415303) (lf 135804250415303)) (node (lf 62129722695761) (lf 1130538757407031332) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1335331) (lf 3473791) (lf 8560226107782356140102) (lf 1335331)) (node (lf 17114341567) (lf 1080981565829988419) (lf 17114341567) (lf 17114341567)) (node (lf 6241820749) (lf 6715398563727063498796) (lf 6241820749) (lf 6241820749)) (node (lf 140204310192311) (lf 140751448268880) (lf 140204310192311) (lf 140204310192311)))) (node (node (node (lf 11208302727) (lf 3195139) (lf 8560262104693537964044) (lf 11208302727)) (node (lf 8707709974640019669132) (lf 14362001475) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 119311039013063) (lf 109956800512016) (lf 119311039013063) (lf 119311039013063)) (node (lf 15638241477) (lf 1135012667535818816) (lf 15638241477) (lf 15638241477))) (node (node (lf 96217938911371) (lf 3408175) (lf 1153055654555844622) (lf 96217938911371)) (node (lf 101716973625493) (lf 1080953531370700830) (lf 101716973625493) (lf 101716973625493)) (node (lf 53331750395977) (lf 109963242962996) (lf 53331750395977) (lf 53331750395977)) (node (lf 68726792429613) (lf 1062934733606715404) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 963870385950048390) (lf 3473761) (lf 8707800042780114944038) (lf 963870385950048390)) (node (lf 1548459) (lf 1080963977066709046) (lf 1548459) (lf 1548459)) (node (lf 48934106603593) (lf 7895990175650529263644) (lf 48934106603593) (lf 48934106603593)) (node (lf 141303419314385) (lf 140748629696550) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 15369412773) (lf 95668450738192) (lf 9076843033735778336848) (lf 15369412773)) (node (lf 1581245) (lf 1144046259834699888) (lf 1581245) (lf 1581245)) (node (lf 8523603999) (lf 9298167914032467279916) (lf 8523603999) (lf 8523603999)) (node (lf 7852466233) (lf 140754334580840) (lf 7852466233) (lf 7852466233))))) (node (node (node (node (lf 1204359) (lf 114852565098911132447113276) (lf 7674584199774221926408) (lf 1204359)) (node (lf 1368229) (lf 123158389325840) (lf 1368229) (lf 1368229)) (node (lf 109964384813188) (lf 783712100156669968) (lf 109964384813188) (lf 109964384813188)) (node (lf 15101321425) (lf 1008901980485746734) (lf 15101321425) (lf 15101321425))) (node (node (lf 1138699) (lf 3244301) (lf 7969669057857863204878) (lf 1138699)) (node (lf 131403384971407) (lf 774708756574732316) (lf 131403384971407) (lf 131403384971407)) (node (lf 8560262142083443753096) (lf 10469670940) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16577798375) (lf 1144031961552699476) (lf 16577798375) (lf 16577798375))) (node (node (lf 10134659219) (lf 3522881) (lf 7969885235038023893014) (lf 10134659219)) (node (lf 93696104730989123407855654) (lf 963864884029186092) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 16309215443) (lf 117660629778496) (lf 16309215443) (lf 16309215443)) (node (lf 62129856929839) (lf 1130494775867523092) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 12684861589) (lf 3309935) (lf 9002983986652628320312) (lf 12684861589)) (node (lf 4094074909) (lf 109964249694280) (lf 4094074909) (lf 4094074909)) (node (lf 1007709) (lf 6420241643651337650206) (lf 1007709) (lf 1007709)) (node (lf 8389566549) (lf 972885282054144068) (lf 8389566549) (lf 8389566549)))) (node (node (node (lf 4630618117) (lf 14093884496544365527102) (lf 7969930263337716285448) (lf 4630618117)) (node (lf 3154485291) (lf 11543085091) (lf 3154485291) (lf 3154485291)) (node (lf 8486466154191170060422) (lf 1080958476085461008) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1892581) (lf 9371810779537410097204) (lf 1892581) (lf 1892581))) (node (node (lf 15944059559941) (lf 3440925) (lf 7231952417295469838350) (lf 15944059559941)) (node (lf 3557187603) (lf 1080953531236483100) (lf 3557187603) (lf 3557187603)) (node (lf 100344827939109294114947140) (lf 131951999451166) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 13282160193960349040712) (lf 698136016694919176) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 99516339626131) (lf 3293515) (lf 7305658340891777351716) (lf 99516339626131)) (node (lf 9076653869361651925142) (lf 95668451049518) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 65426915254343) (lf 16912449612) (lf 65426915254343) (lf 65426915254343)) (node (lf 16175194287) (lf 140754333909014) (lf 16175194287) (lf 16175194287))) (node (node (lf 14966579343) (lf 3219847) (lf 7969930296323065118788) (lf 14966579343)) (node (lf 4362592311) (lf 139651063988300) (lf 4362592311) (lf 4362592311)) (node (lf 1826971) (lf 1008893184392724510) (lf 1826971) (lf 1826971)) (node (lf 7986896951) (lf 1130531063107223622) (lf 7986896951) (lf 7986896951)))) (node (node (node (lf 1006706695) (lf 141304224686305) (lf 7674584201973245181964) (lf 1006706695)) (node (lf 11068532857727317475340) (lf 13087801408) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 48933166948361) (lf 100060658843664) (lf 48933166948361) (lf 48933166948361)) (node (lf 1876069) (lf 9371846809433940754486) (lf 1876069) (lf 1876069))) (node (node (lf 94568470126724) (lf 3211559) (lf 9076689875064563744782) (lf 94568470126724)) (node (lf 64325255864341) (lf 864780749256523806) (lf 64325255864341) (lf 64325255864341)) (node (lf 13624729743) (lf 100067235512366) (lf 13624729743) (lf 13624729743)) (node (lf 9224444023324234301610) (lf 1130538755527983112) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 10256777044238822162438) (lf 3424599) (lf 1153051257985663012) (lf 10256777044238822162438)) (node (lf 499763) (lf 107214463991860) (lf 499763) (lf 499763)) (node (lf 118211661586583) (lf 139654889193596) (lf 118211661586583) (lf 118211661586583)) (node (lf 1657386792662138960) (lf 1130511269750145062) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 1368227) (lf 1335312) (lf 1153035867104346182) (lf 1368227)) (node (lf 12819226783) (lf 1144031961552699459) (lf 12819226783) (lf 12819226783)) (node (lf 6241755165) (lf 7084360466799689891884) (lf 6241755165) (lf 6241755165)) (node (lf 1144050111280234678) (lf 1130533263338471512) (lf 1144050111280234678) (lf 1144050111280234678)))) (node (node (node (lf 13355835527) (lf 3293443) (lf 9003056020057410568204) (lf 13355835527)) (node (lf 34637770711055) (lf 15033172035) (lf 34637770711055) (lf 34637770711055)) (node (lf 119310502125705) (lf 5637767184) (lf 119310502125705) (lf 119310502125705)) (node (lf 15906676901) (lf 9298239982621621616704) (lf 15906676901) (lf 15906676901))) (node (node (lf 11745353871) (lf 3424565) (lf 7969930269934786052116) (lf 11745353871)) (node (lf 6936804533563976614036) (lf 1134993975838007326) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 53331750395921) (lf 123157382692916) (lf 53331750395921) (lf 53331750395921)) (node (lf 110016382146554406048989228) (lf 140754333827084) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 237595) (lf 3162467) (lf 9076861025044543668262) (lf 237595)) (node (lf 1564843) (lf 1144014371850010678) (lf 1564843) (lf 1564843)) (node (lf 5973401673) (lf 7896026204447548293148) (lf 5973401673) (lf 5973401673)) (node (lf 9445818464107210014928) (lf 1130517868027969592) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 125905692565637) (lf 105564055535632) (lf 9076870055333542608976) (lf 125905692565637)) (node (lf 2105537) (lf 10469212176) (lf 2105537) (lf 2105537)) (node (lf 15101321375) (lf 8264952088618760306734) (lf 15101321375) (lf 15101321375)) (node (lf 1693418338862694456) (lf 1108015261108060268) (lf 1693418338862694456) (lf 1693418338862694456)))))) (node (node (node (node (node (lf 155655) (lf 1040507) (lf 140753327054956) (lf 155655)) (node (lf 10847144912193109418018) (lf 109964249595920) (lf 9076861052532334362712) (lf 10847144912193109418018)) (node (lf 1614019) (lf 12214255632) (lf 1614019) (lf 1614019)) (node (lf 1826975) (lf 864786791067549742) (lf 1826975) (lf 1826975))) (node (node (lf 1122313) (lf 3482023) (lf 9076870017950147264524) (lf 1122313)) (node (lf 11142328850567594852366) (lf 16107724912) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 128107668906181) (lf 1135039055815114768) (lf 128107668906181) (lf 128107668906181)) (node (lf 1892455) (lf 9298239987019668127816) (lf 1892455) (lf 1892455))) (node (node (lf 44531361882121) (lf 3359035) (lf 1153051256911921172) (lf 44531361882121)) (node (lf 9002857885867424645268) (lf 783720904101576748) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 62128917192721) (lf 109963377180726) (lf 62128917192721) (lf 62128917192721)) (node (lf 132507057823917) (lf 1130504671069667342) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 1302683) (lf 3178857) (lf 7674737348549831868472) (lf 1302683)) (node (lf 2056371) (lf 107215269298240) (lf 2056371) (lf 2056371)) (node (lf 12691792317210438565960) (lf 85767544733724) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 16577896691) (lf 1130534360702631992) (lf 16577896691) (lf 16577896691)))) (node (node (node (lf 1597579) (lf 139104664527037) (lf 1153022668803866632) (lf 1597579)) (node (lf 15637880999) (lf 138546787147792) (lf 15637880999) (lf 15637880999)) (node (lf 12027664485213765386246) (lf 783713199668314128) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 17248821469) (lf 8855446057362144362542) (lf 17248821469) (lf 17248821469))) (node (node (lf 11476770955) (lf 3457297) (lf 7969732108252646506510) (lf 11476770955)) (node (lf 16174669997) (lf 864780749122306076) (lf 16174669997) (lf 16174669997)) (node (lf 1663115) (lf 139648446742556) (lf 1663115) (lf 1663115)) (node (lf 16040911015) (lf 9298167937122211463254) (lf 16040911015) (lf 16040911015))) (node (node (lf 14161436819) (lf 3260741) (lf 9076689879462610255894) (lf 14161436819)) (node (lf 101717107859607) (lf 1080971124496269356) (lf 101717107859607) (lf 101717107859607)) (node (lf 46734814781461) (lf 13422395464) (lf 46734814781461) (lf 46734814781461)) (node (lf 69826438291503) (lf 1130538756333289492) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 8117414155484147122316) (lf 3457393) (lf 9003074058645175894072) (lf 8117414155484147122316)) (node (lf 12953559221) (lf 1144024264971190339) (lf 12953559221) (lf 12953559221)) (node (lf 778267) (lf 8264925058224903012382) (lf 778267) (lf 778267)) (node (lf 68727329169461) (lf 1130533261996294212) (lf 68727329169461) (lf 68727329169461)))) (node (node (node (lf 10000343173) (lf 9445881521099734106334) (lf 1153040260990173192) (lf 10000343173)) (node (lf 11611234443) (lf 11677491246) (lf 11611234443) (lf 11611234443)) (node (lf 40136939708425) (lf 95662612267024) (lf 40136939708425) (lf 40136939708425)) (node (lf 1925351) (lf 8855446060660679245876) (lf 1925351) (lf 1925351))) (node (node (lf 42334217805837) (lf 3408159) (lf 9076626824669780443150) (lf 42334217805837)) (node (lf 16308936883) (lf 1135014318951071772) (lf 16308936883) (lf 16308936883)) (node (lf 100344827939109294114897932) (lf 100067101294636) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 15638241481) (lf 1130504670667014152) (lf 15638241481) (lf 15638241481))) (node (node (lf 98966046916740) (lf 3490125) (lf 7674728330355460833316) (lf 98966046916740)) (node (lf 35737953558581) (lf 1080959579020197934) (lf 35737953558581) (lf 35737953558581)) (node (lf 103366625961301253300994070) (lf 16912449620) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16040911023) (lf 1130517866685792292) (lf 16040911023) (lf 16040911023))) (node (node (lf 15101075613) (lf 3473789) (lf 1153040265016705092) (lf 15101075613)) (node (lf 4228309023) (lf 138546787287107) (lf 4228309023) (lf 4228309023)) (node (lf 1663131) (lf 9371909846634584522782) (lf 1663131) (lf 1663131)) (node (lf 69826975260727) (lf 140750776918086) (lf 69826975260727) (lf 69826975260727)))) (node (node (node (lf 2617368583) (lf 1157564759124345024) (lf 9076626823570268815372) (lf 2617368583)) (node (lf 15906218155) (lf 622659) (lf 15906218155) (lf 15906218155)) (node (lf 57730333745161) (lf 900825483422728208) (lf 57730333745161) (lf 57730333745161)) (node (lf 7315693637) (lf 9371954895824997842998) (lf 7315693637) (lf 7315693637))) (node (node (lf 25839664226311) (lf 3375405) (lf 1153035863346249742) (lf 25839664226311)) (node (lf 101716973740197) (lf 86866519416862) (lf 101716973740197) (lf 101716973740197)) (node (lf 1071978771065159878) (lf 117659421818926) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 68726792478765) (lf 1130504670935449612) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 100615985488007) (lf 3440987) (lf 9002839861568947552294) (lf 100615985488007)) (node (lf 516139) (lf 1080962877555081268) (lf 516139) (lf 516139)) (node (lf 8191327264458147414166) (lf 6715389547731715719196) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 141303419363561) (lf 1130522264866586662) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 10773348923200854310916) (lf 107212852920336) (lf 1153055658313941062) (lf 10773348923200854310916)) (node (lf 1441187619047702584) (lf 1135030264486920288) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 138553499295900) (lf 900814488574951468) (lf 138553499295900) (lf 138553499295900)) (node (lf 7986913369) (lf 140751984877656) (lf 7986913369) (lf 7986913369))))) (node (node (node (node (lf 77978150488493595035746308) (lf 2056435) (lf 1130538762775740532) (lf 77978150488493595035746308)) (node (lf 11745419399) (lf 10939432976) (lf 9076861061328427384936) (lf 11745419399)) (node (lf 1613893) (lf 688144) (lf 1613893) (lf 1613893)) (node (lf 12986944728738600517712) (lf 8265042160611307880494) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 9740205138888510980100) (lf 3178761) (lf 7969660050658608447502) (lf 9740205138888510980100)) (node (lf 16040452267) (lf 16913031292) (lf 16040452267) (lf 16040452267)) (node (lf 128107132035209) (lf 94568469331996) (lf 128107132035209) (lf 128107132035209)) (node (lf 7986864231) (lf 138546787287116) (lf 7986864231) (lf 7986864231))) (node (node (lf 1225023080250851336) (lf 3522875) (lf 7674593214670058078230) (lf 1225023080250851336)) (node (lf 65424767508519) (lf 864785697394393132) (lf 65424767508519) (lf 65424767508519)) (node (lf 16175079633) (lf 123157516910646) (lf 16175079633) (lf 16175079633)) (node (lf 9298240007368016167084) (lf 1130531059349127182) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 33537050976269) (lf 3359083) (lf 7969930289725995352120) (lf 33537050976269)) (node (lf 9224227824150015983770) (lf 1080971125838446656) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 15034163414) (lf 963856087936303132) (lf 15034163414) (lf 15034163414)) (node (lf 16577880243) (lf 140749837656120) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 1089541) (lf 9445872513899808129212) (lf 8560172030501967134728) (lf 1089541)) (node (lf 12416491657) (lf 139651063988240) (lf 12416491657) (lf 12416491657)) (node (lf 14430052551) (lf 86867055984656) (lf 14430052551) (lf 14430052551)) (node (lf 17248821457) (lf 9372080992216517935150) (lf 17248821457) (lf 17248821457))) (node (node (lf 13624500363) (lf 3195157) (lf 7305658328797149446158) (lf 13624500363)) (node (lf 1581229) (lf 89620667269148) (lf 1581229) (lf 1581229)) (node (lf 59928551710789) (lf 100066161770526) (lf 59928551710789) (lf 59928551710789)) (node (lf 9076870068535266164902) (lf 9372026976508780085344) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 46731190509587) (lf 3211591) (lf 8707800033984021921814) (lf 46731190509587)) (node (lf 135801968418983) (lf 1144008871808360492) (lf 135801968418983) (lf 135801968418983)) (node (lf 64327135043605) (lf 131954818023496) (lf 64327135043605) (lf 64327135043605)) (node (lf 13503584176538450182190) (lf 1130512368188047382) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 10551960982613777399830) (lf 3391859) (lf 1153052358839484472) (lf 10551960982613777399830)) (node (lf 12685058221) (lf 131952334995532) (lf 12685058221) (lf 12685058221)) (node (lf 1810643) (lf 7896026205547059920926) (lf 1810643) (lf 1810643)) (node (lf 1135041812513980596) (lf 140750642962500) (lf 1135041812513980596) (lf 1135041812513980596)))) (node (node (node (lf 11074117765) (lf 9408965512754617893054) (lf 1153055654153191432) (lf 11074117765)) (node (lf 8633859947400709554314) (lf 13087703092) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 57730333745223) (lf 819754091852234768) (lf 57730333745223) (lf 57730333745223)) (node (lf 1990891) (lf 864791189114060854) (lf 1990891) (lf 1990891))) (node (node (lf 81000834017453136196747268) (lf 3522847) (lf 7969876223440722624526) (lf 81000834017453136196747268)) (node (lf 1482805) (lf 774708756708950046) (lf 1482805) (lf 1482805)) (node (lf 14966988999) (lf 11543412780) (lf 14966988999) (lf 14966988999)) (node (lf 7449960491) (lf 1130517864806744072) (lf 7449960491) (lf 7449960491))) (node (node (lf 30238650327059) (lf 3391829) (lf 8707800041680603316260) (lf 30238650327059)) (node (lf 1405158271937331252) (lf 819754092724666420) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 119311441748119) (lf 138552827412566) (lf 119311441748119) (lf 119311441748119)) (node (lf 62129856946281) (lf 1130533259848810532) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 123158188507292) (lf 3383707) (lf 1153051260133146692) (lf 123158188507292)) (node (lf 8523341855) (lf 139651063988308) (lf 8523341855) (lf 8523341855)) (node (lf 6510321741) (lf 9372026940224896368670) (lf 6510321741) (lf 6510321741)) (node (lf 140204310421687) (lf 1130531063778312272) (lf 140204310421687) (lf 140204310421687)))) (node (node (node (lf 4765048839) (lf 1157563658807279808) (lf 1153030365653811212) (lf 4765048839)) (node (lf 12684992653) (lf 1597524) (lf 12684992653) (lf 12684992653)) (node (lf 119310502125765) (lf 1135012667535654928) (lf 119310502125765) (lf 119310502125765)) (node (lf 6778560549) (lf 1080969471202000960) (lf 6778560549) (lf 6778560549))) (node (node (lf 9961376916589078724614) (lf 3506477) (lf 9076842997451894620174) (lf 9961376916589078724614)) (node (lf 134702322573461) (lf 107212987596830) (lf 134702322573461) (lf 134702322573461)) (node (lf 1071978771065127054) (lf 139649654702126) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 68727060930605) (lf 1130517865075179532) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 819742003734659206) (lf 3375457) (lf 1153030367398641702) (lf 819742003734659206)) (node (lf 94905178124558540946620442) (lf 100066497495094) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 9076798001593970114710) (lf 8855211860285916020764) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16175177961) (lf 1130534359494672422) (lf 16175177961) (lf 16175177961))) (node (node (lf 11611185285) (lf 94568939094032) (lf 9076770976141740277840) (lf 11611185285)) (node (lf 175926223028280) (lf 1135039060579942512) (lf 175926223028280) (lf 175926223028280)) (node (lf 6510338079) (lf 1008900880974053420) (lf 6510338079) (lf 6510338079)) (node (lf 7986683961) (lf 1130534363923857512) (lf 7986683961) (lf 7986683961))))) (node (node (node (node (lf 1335429) (lf 14020088513050675347516) (lf 6124994647185017716744) (lf 1335429)) (node (lf 15503515783) (lf 117653516083216) (lf 1153055660864077932) (lf 15503515783)) (node (lf 97926681115941660810297348) (lf 16912449552) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1585320401457315920) (lf 1135002771931103278) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 13490004103) (lf 3326217) (lf 7231799294908138962958) (lf 13490004103)) (node (lf 12819226767) (lf 17047249022) (lf 12819226767) (lf 12819226767)) (node (lf 8560226109437932765320) (lf 105563585773596) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7986798631) (lf 1080987063388209228) (lf 7986798631) (lf 7986798631))) (node (node (lf 3422740499) (lf 3440961) (lf 7305793441184017317910) (lf 3422740499)) (node (lf 65424633258007) (lf 94568939356204) (lf 65424633258007) (lf 65424633258007)) (node (lf 5839167571) (lf 109964048269376) (lf 5839167571) (lf 5839167571)) (node (lf 1135039063399366828) (lf 140747891392526) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 10478164998020038606860) (lf 3211631) (lf 9002947957855609290808) (lf 10478164998020038606860)) (node (lf 4362575901) (lf 109962102145096) (lf 4362575901) (lf 4362575901)) (node (lf 778333) (lf 8855446047466539712540) (lf 778333) (lf 778333)) (node (lf 7852679253) (lf 936856485035114564) (lf 7852679253) (lf 7852679253)))) (node (node (node (lf 4630585349) (lf 14093884496544902529118) (lf 8560181037701221892104) (lf 4630585349)) (node (lf 15637880969) (lf 10940039198) (lf 15637880969) (lf 15637880969)) (node (lf 15503909063) (lf 783720896249823248) (lf 15503909063) (lf 15503909063)) (node (lf 827427) (lf 864790090139303988) (lf 827427) (lf 827427))) (node (node (lf 24740152582155) (lf 3293463) (lf 9002758783581515202574) (lf 24740152582155)) (node (lf 131954281660588) (lf 107212853379100) (lf 131954281660588) (lf 131954281660588)) (node (lf 51132727140365) (lf 10603888670) (lf 51132727140365) (lf 51132727140365)) (node (lf 7584161893) (lf 138004682096667) (lf 7584161893) (lf 7584161893))) (node (node (lf 10182836931262867980292) (lf 3375433) (lf 9076861016248450646038) (lf 10182836931262867980292)) (node (lf 135801968320663) (lf 864786796906020910) (lf 135801968320663) (lf 135801968320663)) (node (lf 102762974708232082422267924) (lf 14362001484) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 16175194343) (lf 1130537656955863062) (lf 16175194343) (lf 16175194343))) (node (node (lf 12819095703) (lf 3449251) (lf 7969885260326791331908) (lf 12819095703)) (node (lf 16980091053) (lf 138546787221571) (lf 16980091053) (lf 16980091053)) (node (lf 1827027) (lf 86867056361502) (lf 1827027) (lf 1827027)) (node (lf 2023543) (lf 1130517868967493702) (lf 2023543) (lf 2023543)))) (node (node (node (lf 13221798021) (lf 141304358904033) (lf 7674512144379207122956) (lf 13221798021)) (node (lf 59926403915789) (lf 12885426211) (lf 59926403915789) (lf 59926403915789)) (node (lf 57729796874309) (lf 1135006070465789968) (lf 57729796874309) (lf 57729796874309)) (node (lf 1990819) (lf 900819986133090358) (lf 1990819) (lf 1990819))) (node (node (lf 85771370446980) (lf 3309861) (lf 8560181040999756775438) (lf 85771370446980)) (node (lf 64324987412517) (lf 810734798842003486) (lf 64324987412517) (lf 64324987412517)) (node (lf 14966988943) (lf 138550008840236) (lf 14966988943) (lf 14966988943)) (node (lf 15906726059) (lf 1130533257969762312) (lf 15906726059) (lf 15906726059))) (node (node (lf 47832447049751) (lf 3539285) (lf 1153035864822644772) (lf 47832447049751)) (node (lf 12953526453) (lf 98966985867316) (lf 12953526453) (lf 12953526453)) (node (lf 119311441649815) (lf 139653010145376) (lf 119311441649815) (lf 119311441649815)) (node (lf 13577312605488510992464) (lf 140748495478820) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 303139) (lf 3506559) (lf 8707800060372300988486) (lf 303139)) (node (lf 12819292335) (lf 1080981571400237142) (lf 12819292335) (lf 12819292335)) (node (lf 8389369941) (lf 8264925065921484406828) (lf 8389369941) (lf 8389369941)) (node (lf 135805189939383) (lf 140754334384208) (lf 135805189939383) (lf 135805189939383)))) (node (node (node (lf 13355786375) (lf 3219847) (lf 8707836057283482812428) (lf 13355786375)) (node (lf 1433647) (lf 14362894422) (lf 1433647) (lf 1433647)) (node (lf 128107132035271) (lf 963880277192015888) (lf 128107132035271) (lf 128107132035271)) (node (lf 15638241445) (lf 1144019866924777536) (lf 15638241445) (lf 15638241445))) (node (node (lf 10671480971) (lf 3457327) (lf 7674584206371291693076) (lf 10671480971)) (node (lf 134702591025317) (lf 1080950779504255006) (lf 134702591025317) (lf 134702591025317)) (node (lf 62127843418185) (lf 12080218164) (lf 62127843418185) (lf 62127843418185)) (node (lf 68726792233005) (lf 1130533258238197772) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 963870386419851398) (lf 3490145) (lf 9076734924254977064998) (lf 963870386419851398)) (node (lf 1548443) (lf 1080963973643788342) (lf 1548443) (lf 1548443)) (node (lf 5973401685) (lf 8264925057125391384604) (lf 5973401685) (lf 5973401685)) (node (lf 17248952553) (lf 140754334040102) (lf 17248952553) (lf 17248952553))) (node (node (lf 15369281669) (lf 107214061027344) (lf 1153049061915164752) (lf 15369281669)) (node (lf 1581241) (lf 1144052854756982908) (lf 1581241) (lf 1581241)) (node (lf 15101321431) (lf 9371954890327439704108) (lf 15101321431) (lf 15101321431)) (node (lf 7047159865) (lf 1071986464089030764) (lf 7047159865) (lf 7047159865))))) (node (node (node (node (lf 1335431) (lf 141304224719085) (lf 7305658325498614562824) (lf 1335431)) (node (lf 15637733541) (lf 131952334995472) (lf 15637733541) (lf 15637733541)) (node (lf 1026930679425286276) (lf 900805692213133328) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 17248821471) (lf 1144009971320127534) (lf 17248821471) (lf 17248821471))) (node (node (lf 1006739467) (lf 3162383) (lf 8559964868217642598414) (lf 1006739467)) (node (lf 131403384938639) (lf 878296495806578716) (lf 131403384938639) (lf 131403384938639)) (node (lf 1663051) (lf 117658213859356) (lf 1663051) (lf 1663051)) (node (lf 15638257863) (lf 1080987063388209236) (lf 15638257863) (lf 15638257863))) (node (node (lf 12013707411) (lf 3547567) (lf 8560181045397803286550) (lf 12013707411)) (node (lf 93696104730989123407855638) (lf 1008900885470511148) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14430134419) (lf 123158187999296) (lf 14430134419) (lf 14430134419)) (node (lf 69826572574823) (lf 1130504671472320532) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 14832345237) (lf 3342703) (lf 9076770962947600744504) (lf 14832345237)) (node (lf 8389107765) (lf 963880284506996808) (lf 8389107765) (lf 8389107765)) (node (lf 761883) (lf 8264916051025648255006) (lf 761883) (lf 761883)) (node (lf 8389566517) (lf 972885279906660420) (lf 8389566517) (lf 8389566517)))) (node (node (node (lf 2483200005) (lf 115457101795695841518534718) (lf 8560226073697495678984) (lf 2483200005)) (node (lf 3020251147) (lf 11544059948) (lf 3020251147) (lf 3020251147)) (node (lf 1646665) (lf 1135001672419213328) (lf 1646665) (lf 1646665)) (node (lf 1925349) (lf 900818886621462580) (lf 1925349) (lf 1925349))) (node (node (lf 42332338626565) (lf 3473693) (lf 7305739393590442262542) (lf 42332338626565)) (node (lf 7717953587) (lf 1080949679992627228) (lf 7717953587) (lf 7717953587)) (node (lf 100344237589254090412032012) (lf 138549069316126) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 132506789404873) (lf 1130481580922486792) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 99516339626117) (lf 3375437) (lf 7674593222366639472676) (lf 99516339626117)) (node (lf 9076626847213796245654) (lf 107214061338670) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 48934106488855) (lf 17046683724) (lf 48934106488855) (lf 48934106488855)) (node (lf 17114718443) (lf 1130494776941264932) (lf 17114718443) (lf 17114718443))) (node (node (lf 8191210140077751713934) (lf 3375485) (lf 8560226106682844512324) (lf 8191210140077751713934)) (node (lf 4362592303) (lf 117660831105108) (lf 4362592303) (lf 4362592303)) (node (lf 1728715) (lf 1144001175227105310) (lf 1728715) (lf 1728715)) (node (lf 8523800679) (lf 1062958374113345606) (lf 8523800679) (lf 8523800679)))) (node (node (node (lf 1543577607) (lf 141304224686273) (lf 1153012773467504652) (lf 1543577607)) (node (lf 11068532865973856059404) (lf 13422362691) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 57729259970569) (lf 100061195714576) (lf 57729259970569) (lf 57729259970569)) (node (lf 7315726437) (lf 1008906378532192310) (lf 7315726437) (lf 7315726437))) (node (node (lf 1171471) (lf 3227943) (lf 7969930266636251168782) (lf 1171471)) (node (lf 33538661720085) (lf 878307491057238046) (lf 33538661720085) (lf 33538661720085)) (node (lf 16040681615) (lf 105564793733166) (lf 16040681615) (lf 16040681615)) (node (lf 1941613) (lf 140754333794312) (lf 1941613) (lf 1941613))) (node (node (lf 10256777044239291965446) (lf 3490135) (lf 1153055656032239652) (lf 10256777044239291965446)) (node (lf 499755) (lf 963869287243235380) (lf 499755) (lf 499755)) (node (lf 135804116164759) (lf 7895918118056491204636) (lf 135804116164759) (lf 135804116164759)) (node (lf 1657386792527921232) (lf 891803996086911014) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 1400995) (lf 548880) (lf 8560262136579375169606) (lf 1400995)) (node (lf 17114325167) (lf 1144031966183538774) (lf 17114325167) (lf 17114325167)) (node (lf 8389369885) (lf 8264952087519248678956) (lf 8389369885) (lf 8389369885)) (node (lf 1112522164304265398) (lf 1130537661385048152) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 11208417415) (lf 3326211) (lf 1153049057351761932) (lf 11208417415)) (node (lf 61026049777679) (lf 15033983072) (lf 61026049777679) (lf 61026049777679)) (node (lf 128106595147913) (lf 131948912148496) (lf 128106595147913) (lf 128106595147913)) (node (lf 16443547845) (lf 109956800544840) (lf 16443547845) (lf 16443547845))) (node (node (lf 783713206178758790) (lf 3359031) (lf 8707800032884510294036) (lf 783713206178758790)) (node (lf 9002857885867424759972) (lf 1135014319085289502) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 62127843418129) (lf 131953475846196) (lf 62127843418129) (lf 62127843418129)) (node (lf 139104396091627) (lf 698140415144149006) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 253979) (lf 3195235) (lf 1153055656166457382) (lf 253979)) (node (lf 1564827) (lf 900827140743299136) (lf 1564827) (lf 1564827)) (node (lf 53332287332425) (lf 9297978754052024352796) (lf 53332287332425) (lf 53332287332425)) (node (lf 1990771) (lf 1130522266074546232) (lf 1990771) (lf 1990771))) (node (node (lf 8412526040113556504708) (lf 105557613084688) (lf 1153055658985029712) (lf 8412526040113556504708)) (node (lf 565315) (lf 10603446288) (lf 565315) (lf 565315)) (node (lf 1827031) (lf 7084369475098456277038) (lf 1827031) (lf 1827031)) (node (lf 1693418338057388088) (lf 1108015258960576620) (lf 1693418338057388088) (lf 1693418338057388088)))))))
set_option maxRecDepth 524288 in
private def p37305 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xa4c15182250442433486090e1255210f423787f721bd0696184805b0012022402e80b183ba0a8c14584d3081202cc26484cf034a4a7408e818702ea02c42ae842f005a332c02a80c11e12436464c41a5899e132435682a30552134c20480b3255205dc0ba843d030e048c092850b08da074c7849281034a42a2954c42f22db332c0628d26a1c726f445750db93762652853d08f131104e63418057083d0026184805f00c2018c02d80090272429c083805f00c2017402d92892122443a494c96d125143660cf85c882730024184806100c6017402d8291027242bc85dc1dd04361aac350908d8442437486b87ed217d04e602d830900120a44083806100ba4a2409c90b0852306d40b7802301fd04e602d830900124a24204808900c201742698f050272155c23a81771a5610f40db81b909a21aa442790b90f9634ca09cc05b09a60174030928905220fdc8598233216a04e4846811d02ea158c3f590b8a14f4434849c1dd04361aac3508221224e447c3f69110a123134c849508f937a234a148c06100ba016c20492890992134c26790b31e0a3c0c85587f7216a1de423b916c8013041c02f806100c6017415480092136424426984cf21263bfc14881bf03a20894110862b213e425443dc7f72139002618482a9020e0184031805d0012429c08380b300c2017402d88b105261ab443d8557044a088487090c10fda1fcc87290e31e171e1c3ef48b19ec64aa4858487b820e017414990df044a088487087f72181002618482a901660184031805d00b6002426b81dd052a0a4c43d90db1e1618ac0e981d10c0e13c420585b1094a129c851848b21ae423c0d3811d02ea00b4458813f06b242fa847c3b9076a423a851c2ab0a25423e286848b0e26435c86c84bb0e9e34ea26bcf5f09ae42ba43dc29310f50026004862b0aae163623a858c8013133c26984c906120aa4030805d00b6423c8598f051e060024846811d02ea15742e48625033e074a004c08900c2017409c90b508ee0a8c11682331996428c85580c50011423e26784d30992102418482a9011202cc02e805b03ba0a2c151822102f24a7408e818702ea02c4217855d005a345c66580c11932067c09f85c919ea0d1c783417980b60224110822505461ab4269840900ba05e421e8ccb0ac60314847417980b608841458291099e1324059850b02f210bc0e9818702ea048c09292810b6606941c74927859e0d62458c06300ba15643f690dc90f70184031805d215e4354112822121ae1fdc85f41398a560224030805d0016001c0008663082e249c43d88b1027206340e9862f21754aa60da84e309ba07440e48177253a178c2ae928089af06d426684d703a207240b7929d0bc6049494052a78aae11d421e52a580a60bec0a348d98aaa1f7a440c88111b145b634f843d0aba172489ec6250a2543e60c580b082f3142c20780890166018403180870016001c00081cf031a05e424c822521f245b42958139116221ec49384170cde44f20bcc18500c2017402d84c909a6133c217847702f2048c09292810b66069485490ab21661fdc85a50a985220a2c1c750a7a1a60a4c8b54d6f818603146b75091a1320a4c886508f843a424495290c3211e00248535091a15243140049090a54b1fac863c7f7218d25864cd8960a50317241bc81a6918b4a04462509ba1360a4c887513d88ee08b489e50a98526087411290a880130b640045299a5322312446c8c5111a25bc30a50978526425a951c80d04361a9c355884ea543077410d529f824605ba94ec11d02dd4a6e65881c3192d4a664e7896ea52f193c3d75295838a071c6465293a50a1852948c80d0c0a1d24426528983ba1ab410d489d9362227237cc99b1161199e00580010cce105494486f8932726c44c9528f87664a36405882ea51726f44915289932626c44924959939e2562943c8bb12e123a64e188e8a50b48bc4b8528392b24a064e789be92bf25e44af495d910a257293fccc11a4a0704653400980160024000866f082a07a493ec92912da235a424c80d109149ee49189bd131149e63cf839f103149de369870ea4eb269c3ad527391fa26dc4e252718ce61ebc32486caa4df18f43ed526da43a27224e6c6a30fb5269e4e689cf1341221e44389a6a4a70e84929526ba44a26fa931c39d24c549a63cf8cf4a4cf0d0c1c182a0a4cb077c0f0838ea48720149215263900a177c3cf8818a48b0ef49225261910e229c086525f922a22ee4e188baa4bb49241f448a992360434444c889115123ee4e188faa4b7102c20685c89407281c501802ca4b315dc28b8534a4af145c2a45231a4621d7a92ac6ef04bd494e2ef86ef10354946161924f848a0ebc1c7524d82fa177c0ca524b900a0d343cf83e9102e49269178914a48f0db418f524585760c7a921c5df1031490633f8420a47f234491ec9bb11b548ee91083ee92fb276448ec3e91117222c48e487390e625f431d5239907a275447bc9a911ed48de14389a111e7273c479523583e608e2919c75b103648c64d1922f93862702916c17f07820fb40d8922b922648a64e788c4a44f275c466c979119948964e789cca4470fb4910c9cd139e244a90fc3bf072e05f41f680c11236065c90ec889118118660be80c1032e04341f8c8bb138622921f7c3f106b60fba30bc6190b2e185a90dc4a509cd) (ReplayFast.packedGroup 6 0x79a898d13123da1fcc8c751318fee1fc48cb512d814a03fa894c0a501b1449e406880b10d14496932838f0f1e0b323f0c7870f651f763ee86490fc1448e0ee821b8d56086a890c9d9121f0dbc48f890e920726dc481511f8d4621043ed511d901a499288dc7db0fb20cdc2b351178316061406b511183be091c01650d580c64352887c30f041543be00f865aa1d71a64874c40108514396200806f08554386161838ea1bf082c62bd23d111d315686f8c570f3a315286fc79f0f42321286ec08f11a7234c86cc9bd1121435e91e8986a1ab100421490d3811e434649690cf9376223a866c46508963b2a792cf8905b23c924e2c531138a25464db8950a197201491950c78e9203fc27450c5880e12240258420a17f196c407878d0b9142f602a8420a1770dbc48989cf120d27061df83e89107270444189710c2526d64e287fd110b22144da50b98ba2205285bc3ff0829415601d804320a942d646890b3937624b2858c1d703cd205e4028816a15f01cc04d4815900a2052856c805073e205a3c4c80f0f1142ae1ff866308ae1052851c267071d1e263c485c8a1430b64332803f03d1427e08e814281bb18241f0884c81b7036c00980dca13b13f40865091a122184a84dc80d0c021f544255099877e3c4a41bc8070f8220da84bc3a30dee206a84ac61521230fb4417c97712f2246a2cdc80d07aa17ec42d884b0d460eb42f0882f0da6052a263c5fb21211306260859b098d424e2ed86ed24654246406885b211b0f544264f638a922574464414b901620b441787870cf2196a0a2c145002a052a78ac055083921de448855f801e21dc43a40a9804602a40ba855f0b91199e30a883d0b1b48944b744cf87be0a5a193c6750835049633281e6811310249534009820e017c031805d0012049488d90990112136489140898012017c092806300b60184886805d21320a4c112911f03ba041c88d8089044244443fb87ed064e447489491270c560ff43bd886d0d56086c3ea858a864f017c0318061221a089488f87f70fe6447489291290c5612041fe877b10de445c409881f224212ec366874f0ccd0a6e1ed8848824b0024083805f00c204948878225225a088488987f70fda44ac89991310c5a15542c741258012017c030805d21221ab4004805f00ba016c112822109a6427c84a84090fee1fb484e90a108ea02c62aa843c8013041c030806300ba016c058800921a645ac0da829303ba03fc1128023094e475409291d90d4e086c1938337230e1fb48ed412580b61c6427385ff02e1002603080630162002402e90af036a135c8b740098162018c02e812500120c9c19b90bf21ba1fb411290d6801302c4031805d024a002402d84cf2175049602d81b5024a02c4031829301fe062c26b829106660cb414d8fc9071d0a6e1fa81d10392143c1da82b6824b02ac14d80fe8163041c030805d00b602c42c68f6321623d9409285570ac645c48bb87ef0fd645841199172824b06d40bc817702e20f5c1468123024a0e3c26e84e307ea1724458c1d10bc607222c6c0b100c2017402d84d31e2a22c485a908d216618ac2c6508d8fd61fdc3f890b9215642dc7afc6a90f0e0cac3ef4f158aae158c85990b90fde1fac855823321693c062e481250a450b2e165838e9163102423b869f08791576161833a8163041c02e805b0162157419383371e020894458855702f2430487287ed21c105e60da817901fd22c6112855d066e0c9c058810711613c4e1cc83ec9e0308342ae4eff80aa051a458c8b1231e46443f59198916322c48f487ef23e922c63fb87ed23dd1a8616e91528abb002402d9289099f0a8c66380c51a1105e6011817081631ab4204808900ba016c269817901624a241938337044a13242678eff087a155c2ae86a11e2a3c4c45885c89dff11d423690bd21a21fdc867487b84a20ada058c20d02f2022402e805b0161213e0c2928082f3134c356840900ba016c427843d08ea11dc0bc9289064e0cdc43d4179841a1ab402d8409109e10f423a82a902f2241608e8174909f134c004805d00b6155c2b1884f25120c9c112887b8d4243bc86390ea909f10bc10680891a0d1a8635090e90fda430a350c7ef0fd6431226bc3fd0c5e074214bc80d109d06964cd890480130c24083805f00c2018c02e805b0012069414b9099221a0a4c84942978612017c030805d00b60a5c887909b25110a5e184805f00c20174848840900be017402d86ad2512425c236843d0992134c2678f011dfe089411082ab213e425489e85c90a9621ea0d2c309020e0184031805d00b6069414b90d322d60a4c1484297834a0c24030806300ba016c35090af0522018403181a50d42017418480b300b642bc1468297036a3d847af929f09ae0fd41c74f03880e076c02b802c8d430694184806300ba016c0ee8f0304361aac350908d00b60a42781c1a50012018c02e829321963c0c240862b21453c0e02e806321aa088485f806300ba08943fb90d6834b002418481070112018402e805b034a4a24781829121613c0e184928909a642b47828f0308da132426788b10b9215740928174916344f469382b1018a332a0d2c0090612041c04480b300c2017402d81a5219a42c40da817711620a9495450cd89a642b423682a322d93c2633d841a834b102400481070112017402d86ad034a)) (q (ReplayFast.packedGroup 6 0x11c04d534fa03a08d48a6534da56203c29a5d0f72282454c18182dd19e915b68a6856d269308d480e5347880e10829a2d2f308554d0e2df85b90ac94d0698d914ea657248c4de806f26554cc689690a4a633011404d456d8ada453231bc6370c664c4e186820a883f101c028841e85e30bc4174838ea21f0764887432586460c9413752a9822605722b6c56d00c24c2a2b6c225227e4c4c8a4856d22aa4c64954869703b24cc299fc69f081211ec957531380c615b48aa8225227e4afc88592e526254afe200831b257e4c3c979d2f312654c4e2b6915500c6024444b8911126a1a54874456d844a44fc2b6914926264c66204802f006e451c33a8471083d4c4e98c80b1229601849898090a64319d499052bb8ab617222b6c225227e0184119914125764cfc8a58091000615b4972910a8adb0184186853f02ba22d44cd856ca67f089489f8061267b4c1c980d30121d502c6204869d08f602c299dc69121d1433e0cd804d01ad26568678994a6730a3413380ab049d14f6031853ca66f1e2c1c753358c0a0a5a999c32f066a0e3a998c20b061e4c62193c407064d4cbe29d859092ff26f44bf863a904f1c34388882721454cb617c87b2a65724bc87553298eee455a993c04d0336029c13280d4a64b0ff40e8532383b20184887c697221d025636987108127024c0008094a64311c43654423880e108a98fc53b061205d298ec22522994c162039304a5bf4b7c386531b8f0e207c3d6531984664502989c891137a248c44a896d11c601843f787f522ae45548a987870ce64c5c184830d2626158c885531783b21a7c105869322a21d9c42086cb085e1f6298ac24d071d4c4e34f8409087a1f7c2388787228e4c448a950d9a1b2248a988c03725b94c1602a9304a61f076434c820aa61b4b648a8530b844a44fa984c9c312e21842983c02f006e451c2038675260b121c21050df83b20c3486f8092a5ef00cc86a52e392664bcc10452bb912e244449a90eaa27b066c026909e8a7b100434a853d08551dfe3bf805b2576407403b807300ea01c48a4910b227e44f485292e3089e4bda971d2e325ef452c96891530fe64bc61189140a5c70764200853f085624cc4b688e31316082435e827f0e9a4bc295dc77f257610fc22984672292452c92091530fca45548ab85550c5a164a920c0110042490295dd14f00b64aec041808100fa44fc88590a50d1a040482e92e321ee00cc97b52f1a2a24bc48ab52bba5764524345805b26074b6c0485301925a26ec4478090a57700cc96192e321ed1dfe8a7877f228e407422f803700b64aec0418081227e4bec88551f3a3e6163a97dc68d25ef02448ab8897112a24444b6898d11c61af43a6874f25e24542137c26f04ca0e3a95dc6b10efe125c8a792f72282451c80e845f257601fc03c913f214a4bec8a592ffa2ae18b42ca52fda3e6164a97dc7eb0fe245548a9915706561e1c88f915104fe1d3c67092f9855634ba95dd1490d161dfc8a792f72282451c80e845f006e016c8858221227e4aec20a52f7a28e407422f803700b61fdc3f687f32296455c8aa91530c5a1e1c97b808300fa1554354913f214a1f643468841255609fc8a852f7a03a451c22f80370d62452424b868b01220ffc44b8911126a10ac29d858a8eff451c3bf8041007a43dc971905ca5eb0be40a352e380220074971477fa28e01dc8a48075227e01cc885913d229e016c3bf52f392da238a8f9c62d22ad1dfe22291f3082b076422283ff0d7a1d343a7915122ae4bc446e88e5137a24444bf8923126a105421592bf0dc614ec8aa863b0d4621043bf87d8a5e3076410592c904120c248aa827725df1a8c420911f25db193c3a552eb8022006c32f914f0aa709c406c454f8aa6153c2e452e9a1d24b9e8598986a5cb00cc87b811d258600bc971c19b02854b8640f870f25bf193c3d652dd87fe19ac2948416a5b7225c488893521d14b664209156884f1004213456d880224c4213456b8ad616dc2b652d78f0e19fc32d52d58a56105a969c595085e163a968c67f21894b3e2039240a59b017c0ae800301214b2e01b8090a5930c6c95352c787ee0722962c7f70fe2450417c9152a58700d4018905c82b310042158159060e24c2960c53f1a554afe34a854308554af60dc9172a577262c95cc091256f25b444a43418d5201dc21e433f867e0dec1a052b5808a44a2850c1d721414a9e0ec92a6a56705d400a809aa563237c450c9b111414abe2ab843ca55b0054008816ea557076410492a998ae0242953c68d00d6082a1b9c1d902260c34105815d11c20c1e4cd88b486070c1c1b98302a52317fc2178564a503181439c88469bbb0f7c94847b58f6238ec1d18ddc8f630e641c983951bc105de2d985ad07b6212a0b9c177003a05ca38bc7b50c821ec2389c7170c7e1c4a91cc8050bb6031484b86f704be48ce4e388ed935223b273ac79f0f4239d28fac4ef09ce02b407f48f1923e23c28f9c987137624b487551ed8d0607fa8edc0a501a947663c387aea3331e1c8c8c67f0f5d45de37884ff018a41c28b7c4070d06108a8b6c3d7067144c6898916f22da47a28b9c11d02e145be8989190a2db1fd48f9516b850e201c91c4d8b818a362a83ec911131905061778140a0eb41f483c87f320e941f63fb87f520f944f6345868d22d5079e0eb803b04ae) (q (ReplayFast.packedGroup 6 0x4524233842922953c2e298894f92e2248e4e1894e8853101c21087f30fda454c8aa92410aaa1aa421e4003a03a437c89f806121be44fc78591f30852000c8a5901d0a7610843f587f122aa454c8ab85630f0e442c49190f7258a4c1c8a38663006e4bec8a78679103e1eba86fc22123e5248e3c3842100664ca486f8891112e0c244de8911223e248c4c691510d124b548a39305229e197c98dc74f0d794c1633f931aa5ab0ffc33192d49e1747cc214853b0006452c80e8421229210043458063085624b44dd888f0fe23c2c8a950bd880e42f2785d32921ee10843f59155260e4b2c8a3489583ba08e2214d1f30006452c80e84210fd61fc48aa915322ae1e1c982913f0d1a018444a910b06563c2c88f86a922a245249708401214a01e448290f708524ca244ac4210fd645543f89153260a44fc03088952652024487b8037260e451a44ac421260a44fc3468897112a24444b6893511c64a9c1848f0b0d524524989c40126394c1635583291e153c063c48f00a5cb0ff40e952c381aa008c0a451f380063d1e8a591410fee10827a2c31b0aa5000e210901d23e614ec001855522aa155c88587ed2282088489f92c90636236c47089bb1336223c45a92cc882f0ffc20b42f383b2082a10dc1d90d1a4c4a001d01d2292018c10d84210d1610048f9853b085624b44dd888f126625b44718f471e8a000c2ac91550fca454c8ab83f9044244fc0ec820b04120c2413b835905e60bac31681d1036a06dc852838f04fe4cbc13291510ed60ada2a9c221227d000e885901d2292018c10d84210d1610048f9853b085624cc4b688e3044244fc0ec80030411056636b9338800709dc210868b08024074031842b125a26ec4478093012200bc00192c302b2154c0d480e926614b8e1d9838ea5c3076499d827f25c510a644b891108510cbe42087d88437450480e806308421a2c20086b104720cbc29d842b125a26ec447821b25ca442a10dc4210d16100480e8063085624c44cd88b5125a26ec447893312da262c0ee809301224b34017803725860c2418891470aa6455410d82ab05460a543f99151260a454c8ab874f0cfe4b848a7532fa0ba4b0c975c101011d4b9603192e4885324d4214433580fe077419b821a865f1084358823922824074031932f012200dc9619147065e1fb48aa432f8d560cbc19a45538842006c97585530efd0cd621087f30fbe1e1c8a9432f8d563d1c7a2820d066a0cbc13784210fe6454c8ab87870cfe1f643d688552683214415b533f8cf24c6a997d01d00c6225c488893508424aa634590e8a1bf017c99490df25514ca60198090a5cb4b94048531d8a7e10aa984d309129d4c5e34592e8a60f1e1c33f932ca60b108435e87f30cba197c8a9934122ad41f644b907d0d794aee21087e522a619fc20d44cf8e92133a2b0c56125754536472863b122226124c8c081267d10868a68233084122be27185c88adb1024040856308790dce03583728843453411a9141203a10848a68991010201f4982867322a615b43f491548adb15b48a68675228e11748a58671229e19048a0910b263a44fc18690a500c2108434f85550fb220cc98681d90d2609fc366820b115e1cba982d141203a10844c8808122164c7489f830d00fa429403081d9229a1a7c2b6843f0d961d343b4876f22a2453c349827f0d9a4c141054991a28240748a684210ada26448a987e922aa02c48a5845d228e4ca49904991884215b421f914d0d3e19cc99486ca8ccf17b433346a187a20cf2210d34f0d42004401091490ada10fc8a68447228e19d421044ef937a2642275c4eb0b7213ba350d3070d41227e4dd889ea60f08cc8a6499993622662350d1490ada4534350914b08a24d22350d14d2692452498e913f0d3201bc8a084010ada10fc8a68447228e19d435090a5260e1b2c34e9155221e23944888935265e10b2983c69900de07643a687690ede45448a7827f0d9a0824982c72d115f2394488899e90eb19d498246a1a2924c7489f86a1221645342b68447228e19d4203914100de10fc43a869d22aa443c4728911126a06d42108015262d21d68a4931d227e1a84885914d0ada111c8a38675087e1b2c1558769036a05e42ff91f48d4345342b68447228e19d42039141260e1a6403781d9080210fc9a988dd11b626f44dd8875115e223c0458421260a014487b905d06e6044c29d8543001e455405a869d26b21a8409b53178d3201bc20081710a7610b2985c04b01354b66302925a920f273c483836ea1bf22d44cd88928adb45342b6930b0466020c03e90a500ee4074040805b0022006c89f914122160c3486f86970d2645548a8876925b2452c9909147006e02444488895137a25b449188e325ba454c8ab86730f0e4c5a990c69f26414b6634f847b0aaa1b2c32092d90fb1437e18681d90d3e437c105810111b641744dd888f012200dc019914721ee19d4238819b0d960ac406a535da18a451a985d14d261615b29aac3af06094c2e119930aa68b17e4318533d8f0e1f62985c2352292089402d9141203a4c2c8a5913f267a442c9729300a67b14fc9a2530b80b64c2c03f933d227d4c2e983914100b6442c9aa930aa6b719c436987610e214d162009344a6b319cc3c387b30f5a1f7c161935787660bf29aac09118ae4d4a9a2c699268a4d4e186930ea6a3) (ReplayFast.packedGroup 6 0x240418f52f380c24ca214fc29f0d4e4a82978c02d02c203fa8a3d14722154ba6290878f02514b9e1fe81cea5c30b3c0a2426980da4c4a053c2690dae029a96bc8ed11314b5630988ad12e14b1616182fca587093432d52bf8b6e16fc27652bb8b7a171c27452b38c0e06fa958c6db014f029c12752af87b20742855c4b321554aae1ed838ea547063494dc60b03954a5644583ef18114a260c681d2a50301ac10d52798a7e3042933c57b18211ad687487530d6949563c3832ea4a74cac8855251a1664232922c65f0eaa1af2885c03d2215490e30383d9037d48e639e84eaa3e7012c7a351ed861a447a8abc2c50251438e87188b2a2ab1a7499e5153859204a28a8c609037d453e1eb9266a29712d485b514990e224828a3d27b228134ae2bd8d2aa283198c35e513f8d4a10f288fd08d22374bcc86f510b896a42aa87bc67b268d425e2db85bf09d1424e13f8f0181e24ac410449cf926a26ee46d82088df316b44dd400f8df2003a4e1c6ad087926f634f843c937716c427448278cf2209a054c01b015126de92d8f0093631aac88d49af80f24aca4d6c061255526a640290928c330e8430c498d809a26324cdc69125c1263e1d19238852301e4148417980f205e24c2c1dd2545260e1d192548c6f01ac31b4981880e4b5a4bcc06f257d25de03793528283047c0a0412583ae04922cdc805212d131e2cd84c6906f17c441b496da52a4a6a0cac17d032906ae0bf81aa836305fc0d8481d900a20720f5c1d703d507960eb81e483d3075c0f4419782fa065a0ccc17d033106460be8190832705f40c9496b868e49120d9c17f036506be0bf81ae835b05fc0d6420583b20812215c401085508260ec8208840f07641034839900e20e241fc807107d20ee403883a92d320149294967900a49e240cc805103110b6200842c9037201440d483d900e20f248fc45b1335233e48f88ce9187247c46148ab923e22aa4aac97912ed251e4bc8954922325e44a3487f922221fa44bc911112d128e4b684a290fb25b443e493392da24ca45bc96d116d028e4d480a2928b26a44a248a79352229a08dc9b7023524ee4db893a91fb26dc47e496593862592456c9c3115921e64e188789283270c4a04785939e1e12368c9cf0da124264e7890891ff273c47f494b9362252a44dc9bd113521c64dd88708f0b26b43c24965935e1e12368c98f0da118ee4c2863a92c7260c31d493d930218ea2d5c96b0b5524364b385aa921725a42d5490992c616aa456c9650b55128e49e84a286df24341b7489992160dba43cc90906dd046e456811a81472264051400f90f2003a438c871001d21f643e800e90ff21fc00750eb80d24cea86fc06f261d14f6228853ca14b076c8f641e78cd2079a84dc80d2501423603790eaa0ab00fc82a4f15880e3c527afc80d21193c262038f08811302040444129831204a23c9c80f0f25093e0ef824e908f2034423484b901a212a426c80d1099069e0c281a683ff076c0ff441d880e107236ec8110db920b6405882c9057202c4154829901620a221ec40908790b360f082cc8a47103429141bf830e06fa418c80b106122d61d292428837101c20d44cf8c0a133a2b6c6a90ad905660ef81588aa70f6c84d40dd901a0372210c083251104e6203813884170e0c1be833a8007000c8a4820b00de4292001c8b5000610842a9914a925b067c84f4003800611f48a58421916a10843fb87eb0fe245048aa91530ac63d7a45ac8b51259435e2d884ec925b000c118892ca03b116c96a4f4780ee026a496d10b227e01ac4968f469337010496a498d83364b0a496c00304621084001820b068245543f69140868311f42048555068123961eb9250918323041b78979121910560da80fe84171084105914b0fee266a105c20b087e4bfa105c4150006452445a913f04164bc246dc91111c9082e80e84210d1610043f987ed22a645548ab8787267e453c105910b043623944888935131a10ac35e853b0e9e0cbc8a8420ba03a000c210868b00e604742ac820b065e26ec8a889872635082e0ec840111b624b4105931f0855429645a913ea0bb011c857499b9336450280ec00308421974331935c865f1a8c1974f45a1ae1af220ac415133708c40014415882a3d1a3bfc6a30da6196a20ac4152282000c2109149088a451c96887f322a510568a0842122921054885877f228e198c45a913f08421a2c3f6915513361af43a691570c5a0ff40e8886d036a210485292e122a1266e98b8420916b088c001477f80064b44244934a8d734ba435e4415a1ee45048a48003082a088c89f46b5a5ce1af220ac4210d16000c95f821b0fe64554472915312224b444c691470cc6010420a914f267e455a214c5bf0add000e80e8421000610fc22f845308ce451c8a4914b080e10a402d806100be44fc88586ad255d10a680e84210006117c8a38407087e3c5480e84210006119c8a58453229210fc21485538aae4bf2214d01d21ee00cc21484210006119c8a584532292442c08986b50a7615548aa8f4502ba22d44cd88e1254e154a35ad01d0006108422f9147080e114c8a4843f0d721ad43bf92bb22a91dfe20384210d5210f403e8083214a44fc86f88db1376223c045877f020219ec20f905ca1bf07641058209061209fc98687dc8853450480e8003087e108422f914708a6)))) (q (q (ReplayFast.packedGroup 6 0x1a482591db82024cf2853c415241e01a482590a7087e117c8e680510839429e034904b26f201848be8221235201a4825937900ba43cc052806122fa077402f913700b61054907937322b619948ed91e50812484c344829308424bc42698051009a47e48e691050ea645048538040a6f31054907937322b6199499f91db23ca484c344806920960244448888f256e423c91e898b024a07a435e82510e9a1d4c8fc921926f245f411091a90fee481c97e86290a254de69098415241e1a2497d82f304ee0d2415b83f923514dde1fb81d2a6e74cfc034904b26ea43cc02e809126ea4dcc8795375809e09ac894537380d2412c02e8415241e484c447923d043a45f49b8c27f25f54cfe034904b005e4dc28edc0692096018c9098415241e1a248ed802f00a2013c02691cd22b6441433186b92426105490780692096018c344933f082a483c90c874d0cc6238c46b8041024a46a412883f9056e088413b92fb22f9476e034904b00c6484c8ed90f321d624d444b809100d2412c9b8c035006e456c8b791cca3b701a48259371006a00cc8ad9105033609ac8ed46b58d121ad29b8c415241e01a4825806324261a24981536d89ae48629b5c6750906107a9b3c03521a94b3e02a92cea6c7130c9a7c94512154c7e034904b08c6116498f9206915f1374457530785b64daa849c6730d9526f6034808b20951056909806920964d3c20a9083046608948d4917d0d264d8c4de90f3013e040484949bd887e01a4825936723ca01f44de84d30a7647e422c8463239a481c43a8991260e44129b3c43f00d2412c223936ca6c7484c112917d0d2601a48258415210600c49a7936323f24d2487984d326cd4dbe33790b6a6931a4c018810126914d8e116915b00d2412c20a908300624d3c0839363011e2244945936526db0c9c8e6536b8cda07a29b4c44721d14d9e98191e4a6c710fc034904b082a420c018934f2426041c047889125164d949b191cca6cb19bc8a5536388e247949b0c69126bf00c408390d4a6bb0b0c19e5359a67a47929a7c06920960184112917c882b484c112917d0d2601a48258061045a456c01a84150ef24d3c104827f21e6134c8f291f326014d4e928888ea69f01a4825803511c64adc048843f26a6481c22e934ea3e701a482591f3088e01448e653538c56144a20ac069209647e49a99213044a45f4349806920960184116915b006a08cc8d491f9269643cc05293590122223c91e9305226e01e420a487b90f607929acc069209609dc4d65353887e11649a7d1cd00a244829a5c69300c204149a4c27f011e315c104533f926643a299ec4d321e54cee4c89206a67311c49a351f380d2412c21f844723e54cc629d93138c56164a93dd0b724f61af2020c04105b207a2982c06b061a0bca97fc04126094b46495888103d149f62958416a4a7494446851f3a39a448633a9346892301c498c44898cde42c493e8416813b448441c4069a62601a497f920680d347cc92990f300ce0764034910525a2122423e848d092247348f291f9241e0ffc0208663211a24bc945908f2216105c84180452656036404e855f026208ac997c1e922b54cae128826b024a456a968c231235247cc92990f300ce01a488282350456483c8ad868d2142199401f88d111ae423c91e892913124cbc35e91cd216e4864605859509fe18a48fc51f3a4a643cc0338069220a47cc8fc932b046246a496891cd008208ac8ad866f05b207a4468923d046a483c346821b088a082489b91e504fe02243529212a5a34b44115915aa5a301a4882843f265608c48d492d1242a0b7492990f300ce00fc33681e911a248f49978235241d4cbe985821b00e644da995d1f323f2494c879806700d244149038235241e113c34691e5046208ac8d4915b2142234491e820904fe134490951f3887e08d4907844b08ae47948f991cc80d301a48f2807725fe481c23e9350a63f21d48e64069808e088c8be806926a208c4039823523520cfc89b920f263e111420e91cca63f0c34683531d87fa4862034d2ff240e12248e68491241e494c87980690d1610fc874892f126a236c8478663046208ac8d490df22b60d2402181e8a5ff08d411892ff241d4c6e2ff8564a61f1dac90c53058a564cac20b5253846a483c98791cd24a6115c2229304a60f0dcc89b5253a61e4734115915b046a483c11891a9044645f49299307008e47e488290a111a2494498f530f846a483c987804b261b01c404d5305a63e47e2929c071013608d4111920f22fa4c348419305091a11f48fc925323c94c36022931b23f24c34111822b22fa456c346932f239a115c98e532f80e24cbc21f809aa65f199434680710d7a261c92891e508e6026a98dc071008a4c6c04d531f89a6479298ec0430cca1af44c4908f2162094495a531b891a4c12989c22322f94c36022807101364c348e6930f89124c12986c7532426088c8be84e523ca112c05280450cc64c348fc8479091a479490392510fee23448d4822f22b6010c858825101b14c363318753242608c411591a922b6139402191e5223e49441a488d103d14c1e0248047008a456c8829083221624ac44090a1046246a2982d20704624bfe3fb91a8a5fb10fc2378475239a47e43a99140a5f71a3410449019122223c847923d03d242c410482f307360b5411e83c510f2) (ReplayFast.packedGroup 6 0x43cc368920f124e2244447822d211e48f48ad890105b209dc43d46d1887e19743318665239a4d348ad4089a20a01a4825803321e6017436891f910e626cc90780890122119c22f9207239a18ac20a4089824245f44d9920f0d1a1b448fc910510e601a482582df235200cc879805d01e21c647fd8fff1122223c95b889b211e48f44c590a125f6086c179915b04ee09e413e913706160adc128826b2106027c08080c9031e2264443808923ca114c3ad86bc811303c43528089214d26ce36891f9220a21cc034904b006643cc4938891111e423c91e878504ee2402493c0692096017407889bd0122040484191f324252406090917d00d2412c879805d01e2082434c921290e71db407846d1a20a01a4825812122fa00cc879805d01e2041404592b713161b443a68769241e1a3423286bc8da31b44907806920964414019812122fa0b7c8d490f300ba0414045888f247a2244847878504ee0824102830d226e21cc34c846326764792439c2df235204848be80692096441401990f300ba0414045888f247a224484786d1241e1e1413b8205061a44dc859928b211a47944c8920724fa47342388c67045a0d1c9974785856e08b412890b122b51b46034904b220a00cc090917d05be46a4879805d020a022c447923d1122423c34690a125f60bcc8ad8277056e0d241a581ed18a10b7e8828233241e1b4490c83f90466483c090917d21e601a4825805d05be481c23392f300664e0c346888f247a0bcc1848891211e12a649381e885bf08cc9078069209600cc090917d21e6017407882df0202041484191f907ee18ac3b68415239a117c289847523ca42344978935211e236c99592fb04ee0ada20ac4810a250b7e2b88233241e04848be868d00d2412c1a2803303b243cc02e80f10e323ffc20a808f1122223c945908f247a4bec179827904fa4bdc8f2937f23f2240418984a9239a11bc16f86d18cca4e0a16fc34505be1b4417093828da301a4825803303d204e48ad42df8ae201a482580331ff63ffc90a87fd0cfe26cc9a3890700ae456c16f81e889530ffc3318417216e14bc29384a90ffa26cc368878510e524068798233241e01a4825803300ba04848be8415011e0d1434692f723ca03c47fd8fff226e02042ab913f08de4734331890127054dfe26880f0a6f742348f25379871e1e2e3c582cca67b01a4825805d08e210fc99e441580d2412c229841523c94dce4ad8544a6db11bc9a3535f80d2024c825441581e201a420a904aa6b31a0c02b8422a0fb199483e52fd849e0e3a875c6db049d04860908225241d048607890f300d2412c09090eb08ca114c954d1f9242713448f250eb80d2412c02e821d22b6138601a80908243048410e915a882b119426891f8824303c498780f1052a01a482590f300ba1a9c33280351122423c0f482cf044246a498392152142441420a91e5084240047fe84e109b6135c3a583db1096429c38b88210b92152c3c48120a14f1fdc903455180aa108a090c1210a45105644790b300d2105482544d78c9e18fc3d9441588a64aa2078c4d722fa03c487990eb044246a2078c0f124261054907855125fa456c85386650d121af43a991f900d2412c02e806326b1429e2a890a7210601a4825898b256e4df4034904b214e420c2a8898b256e4bac87989872426105490792fd22b619948ed937323f1135e034904b242601842a890a721064d2487980f1a43201a48259213082a483c85390830aa24bf48ad866523b647e40789137036a135a875c415241e4bf48ad866501e244dc2a890a72106484c034904b00ba4bac8ed888f23f242cc87591e50fee1ab40449206a5d700c402e92eaa5fb4dec9098415241e4bf43a991f926da1544853908300d2412c030934926f243ca97ed381240e4db495b898b0aa2429c8419213082a483c34480692096450435e937f239a19748fc805726be4bf48f2536d8aa2429c841806920964db49bec00901254db607891370aa201a482590a7210600c40478107020247e487981b526d903c62a880692096429c841803100be0244078915b00d2412c02f8551214e420c9098415241e1a2444892b72516262c9be91f926be476c88591e50cba473402b938523521fdc90392fda5fa4d1a9c2c0f1270708a48ad5381882a483c3fb822923514dfe2a89213082a483c34486bd228219748e6848126994df6078915b00d2412c02f8551214e420c909937921e64d249bdc21d22f94de64479373a16615449098415241e1a24269933da1d24792078c0692096017c2a890a72106484c20a920f0d1219948ed91f901e2479496d855100d2412c853908300be00c404851db80621a24083875320fb41f404740f180d2412c853908323b61054907866500d2412c02f8551214e420c01892130d12023c448888f256e423c44f898b024a1af4128874d2432134c879809f01e209dc1fe82b68aa31054907933d226e4dcc8ad86650aa14dce034904b087e1054907845f027247329a6c057268d4cf68539083082a483c034904b08ca47e422991e508ce481c99e921301121ab4269917d21e6018413f809f269a4dc22a8d0a7210610549078069209611948fc845323ca4cf4018805f011601a48258415241e117c8e6843f214e420c0188891211e07a420d8f150cfe441417092148a9715442a585c8a67b)) (q (ReplayFast.packedGroup 6 0x1c6441e4219843245b2971c87d12c54b8638387010cb5472e2f891caa5bb0f0c41d50818f3e420296dc39f0f4e2062868d0d30eb6168c86889a2a40f17841db85fb10a60f6c946884b109a1c0c90351cd876e4732954c723107949d624f8908a4e7497440c526b8f6e053419f521984260ce290ac5f518cd484e924881aa41f240425e508185760e7c840881883670f1c2f981570f8a06cc18f8903119147362f091cca40f1a8c0a551f9a44a20f28f9c8c312ad479644589b8a39b217488251cb8f8220ea8d4d231102945f60f682fea2b710dc32d513f82560c0a89bc72321a5443627f89a8a20b1c2494650f39392255430750d3a4ea20f2868c941098542f62bd8616a14f0f3c41d92270361420e3c487b2a10349cc172506593a2412e9178966a03f175c3ce8818a033168c26150178f3a22d2800d26b10313ffe4a885309ff71f2c41d4c67879226f63e1883a93670aec48349ada69e12f24afc95f097d25861cd85d5018e04cc0cc495f928a22fa493c95f13ad240648889c891331e749024893938e2514261487b829a1edc19e4873a0ca41dc3fa90808f0b031407481b1213a1b4645388ca8437086c368806f00da405a368c21b203e01ac80c421b80be0184031910c81e3018422886990122434421540ef8ce619d48e540898082234c04940698da2086c034904b011200bc01a803722b6473433b9346811303c404484e523ca01a482584d923f2113407746d1887e4cfc07746378d32082220ac7b30f5a0b0c97140ef84360224112917d01de03c4034904b09ca4c048f240ef81e2022403480ef2095086e04480f100d2412c10d80ef80c603ba10dc08901e203bc034904b082a00bc01b91cd043645bc8ad441580d2412c90784530d164b6c20a44ada1d60e3a14fc07b053d105603480912095050633280351122223c847923d024a07a497d839b047a050210dc0692096483c10d91e508a61a2c03180352605086e04484e501e1063e9be809082831a3403092fb05e60aec1e2828711ee2262090c69926cd03be27291e4819700cc99490d920390226065841500d2412c879805d031e473401b8141011e223c91e812122fa03bc17983090436483c331808907ee0d62044c0cb082a01a482590f300ba063c8e680370282023c448908f01120b3c17a932e843708cc06540ef819604848be868d0466483a065c41500d2412c879805d031e473401b8141011e223c91e8891211e04848be80f1019603bc18482f3040a18cc34686d081df1054034904b21e601740c791cd006e0504047888f113e022410d84ad035244f4841809f01dd086e06591a9082a01a482590f300ba063c8e680370282023c447923d1122423c090917d01e244dc186821b0c6e0814368d20f04ee1da43c246358c9e1eca256c089023a1054034904b21e601740c791cd006e0504047888f216604848be816f02e6020429d91e50d3210aa065c3e5235212b420a8069209643cc02e818f239a00dc0a0808f111e42cc448889b011204848be818d0336420c04f80cb096a47e407884d126f512b620a8069209643cc02e818f239a00dc0a0808f1122423c04484ad00a6456c3378587a5c207a2256c41500d2412c879805d031e473401b8141011e224c0d28089024245f425682cf0b0e427c89b4587861a0d3a256c145011105068798069209604148fc81410c5e48620a0c4ad240e01a482590f30202420c04493270336013420a818f239a00dc02e90011ffa0244448928b25ba48540e983f507e605041c744ada1e601a4825810121060224993819b009a04148fc90011ffa18ac0e581d307a60fd41c7811f028510560c791cd01e201a48258459088e4aa20c7c089024245f4034904b21e601747fd8fff031e12b49038875241e4d648ad803504fa1054047843f1e2910560788069209604148fc862b0eda105213ec665006a1a3402e8891111e423c91e812503d24bec17982bb073609e413e84b7920e239c12f44ad831e420c04490f300d2412c256920f26d647e4082931f26be12dc256920e896f223c859818f2106022402a812122fa19d49b591f9263e423499c91e4895b022402a87f1242a0b7e33f8422831f022402a841d024245f4034904b21e610fc975888f2166063c903846f26f5063e0c7920f087e1fdc8d4812122fa01a482590f300ba063c907868d25d6223c91e82f3061202241fb87f106b20be490a418fa1e601a4825810100620224090917d00ba21d4903818f23ca1a6422882df21a64cf216fc0890cea42f20c7c0890cea045602a9338819b00cc22e927c81134c74882806920960b7c8d4812122fa00cc879805d011218cc31a86d123f204140458891111e423c91e820905e609dc13c827d0616045415b8251019a21ec8ad4115a61e03c2066c06920964414019812122fa43cc02e81050116224c4b0888f113e42cc448889b03b23fec7ff825104d6420c04f80cd0192157c25a84ad096e063c08a812f239a243c09c85ab087e423407791e50be617bc2378587240d1b4604486350c664414034904b05be46a4090917d00660764879805d1ff63ffc43986d1012226b4448888f04ee09e413e889b211e48f415b82f304a20c2c43d915b04d607b4841809f020203242af818f025a241c628891307d921ee16c81e48da34414439808900d2412c16f91a90066) (q (ReplayFast.packedGroup 6 0x3bd40c58187044a3dac037869908e6423449a88db112e082413b80ff1e224bac0bd4473846a3b54228827d82823f6a0bdc2351da9050607793d2822b3d341bb83851f060bf40458891111e423c91e9307221e3fe43f08ffc81df171c2de84f30c6613a40a080ef1dea014408a84731e8d04560778ef50282014420386331e2204547a68eb502f63b5401a810500ba24944a58f6b172e023c9a5827d1fee3fac3b49320972f05040778ef500a2249476a846508c63fac7ed867526d9252e0c4818b03ba020c01649258c6616f42e384f309d105067d286331e2204547a680ef1dea050488b8251008a3b54082845900ba18e6337804321ba42c2319c6330c71227e9f490b08c7313cc31c807b1ed63efc279863900e23b5422680791e6a06140c391ed258e3e0a31cc5c70b7a062c0c380ff0532139a319c0ef1dea05040c5818700fa0a8c07f4141830a036a08ac0ef1dea013c0c2818b04d60352077c0ef022a050410e8f6a822b03bc08a8ed5087e116409c8fa48a130fdc9fb414181de0504193c22d1fd5050608a8ed5020e00c4030808f11224a2c077910b0c6503be08a8ed50062041c0778eb502f63d341938feb08ca19942848f6b00c2476c0a0808e8a1303bc788818b030e01ec14980fe864f0c9c238c2251ed50c9e7a685091f4a0c9c1c480b306ee09d42384327887e0c9a238c1151daa01840188107030a023c44790b3187211c48468fbe8a13045476a8031020e11649b2892b044a225c7b58061011d04560778f1109e6171c2de93fd05320a4c7fb8f6b09ce04547d28b970d261d4c22b914688ff06240c593ec81df03bc76a80df09e6171c059838903120ddc2de818b09d2102403b81151f4a12d423f8639113e00b4024827488ff13cc2e380ef1daa16f406f84e9022a3e9425a8103030a061c21f847f1fd6442c492894b0a12182c9739004913f13cc2e380ef1daa16f406f84e9022a3e940818185113e2e5e11a8fea913f115c61c4639972e08d422b8fea822b01dc02593ef08e619149a340ef8c723e0c07780310312061408a821d044a4bac7a68feb11221994945908f03d24d9485082cf1f4a3c8c02a81488c7308840774633a6b23e92077c11525d6315c0774115887e119422c8feb064e3e92077c09f020601747b582051fee18cc79a81d900624bac448888f2516423c85980ed211a3efc44f82f3254e18e47f5855f022608cc7918f8301de08b47a640efa6ca4c1c7d280ef0229227e13b803106120c3418d8f8300d208cc7f5910b1f4a4d647a6907d0e9a4bbc80246339ed600c402e8f0125d62244447928b216642347df8633247a0bcc184889e8c6718cc34686971fd63ff42b6847122963e92780c44d08ca118c7df8feb13223f6a44fc88f216606240c3908d1f7e02040b7420584fe1a4c780408d887e0232076c1d9113e48f4104820501da18e40a78870a0fb1194346907ca7ff17d40d853fd8316061c03880fea7f7197c35e4f0d8bbe0e9440d4ee1a4560faa766c4650cca476a75ec8ed12313ae675e8eb90202040c7664eb99d7204147764ebd9d7a3b840838f0ca7f306140c381cea7ef06140c381c8a6c311349b0413b830a061c31781ce801f003c09d53f5830a061c0e553f38a7e03c29f8c40909cd4fbe0c4818b080e012c0164c3998e6307c0638c38a7db076c024802c8b0f22448478586a14f17d485353eb85b233d294bd2970e1d4fa691f8208a773014c9dc53e7818e30da0c7c031031d4f96195816ea7c7018c21553e185f605229efc189030a050a9eec6d310994f6e33d8481268d4f660318090a7af4f447ed53d589a63c429e9cfd127a306140c3862b039542de25d845f216d2676499899ca79f17bc9d353cd881213c29e5c3c107d54f269e484b909663ba29e4ceed09763e5a9e3c44721a94f160638196a78710342048566a783174492e881aa473143421780fd2471240e1f58903122d1b6640886d90b914efe0b1816900594ef62f6880702fa174c45653bb8b2a15aa9dcc2fb21e54ede38286ff0cb54ed63d487ab0cb54ece2f689bd0b1a184a73cc5eb0bda39e2324c6490c7a1eca9d8c5d3273d26f61e489bca75f174c9cf92870c254eb62e9939f250e18529d5c617021a22ae455897aa75316fc2dc8568a74f06c4130d2990c250976130835f04b94e969129229079e4d7c0d887192747037c27853a18bfe10a4278539f874203040cb539d87a60f84436539b88b2115c8245399a38640c423291c88a97152c2745397877220b247ec5e511f94e561ca930ea1e71a040ff459b8b9e43cc2cd53938a4e13129c8c20d067d4e3e3c48522a71b215c9c4c73b27114e2e3db833aa7130f7c4265387a44220ea9c2c22105414d362f0934ca70717444b35381847a263a9bfc51f02514df61d6928ca6f708f437880c704bd4d9e391935f879e17d441e534f894e43e231ac6790c6a1c429a6c86125194bb632492eca67f176c40d48f991f20a1a99ec6051ebd4cee40388051d1523e646688f8a673165c40d532f86da0b8a995c72310714c9e4798286a63f17342c0860e937b17b44de531d8b0214d2987c23d04bd4bde37b85db103923f61dc928c91d7176c2cd4365872a4bdc48a83e906ce0d9412f82e511fa23aa97bc8e911f64bda980c12b0a654bee28b85770a914bde12f836d05c9025633c8094a5e7) (ReplayFast.packedGroup 6 0xddc2da8891111e4a2c85993110a7a09a47fc8ffd0d2219cc3c391551fee1eb4420928c812700f4043808d01da15c424c8fbf00923d3421f8093024211c2049c03d010e023407685710932032c78880790125032e0808ef5011a3efc03180ed1f4a01247a6866f008600f421f913d1e4649f486c9328812702347df8063007a10fc1128f6b0d3211ca046c0ed1f4a01247a68043007a10fc046809101263c8c0248f4d01da3e943378043030a161a046c0ef011a3f42049c0ef1fa200f423b8feb08ea3f6c0768fa5087e032c046c05d27a901260768fa5007a10fc0778fd1019a01240298ed51e4602347df847508ee3f6c7f5891f025a24ac44b8092811b03340248ed501da3e9401e80ef1fa2018c08a8fdb09163fac345808d02f6223a046c03d01de3f4408a8fdb09163fac09680cd00923b54031802f011904b606680491daa00440278ef501da3e94080889f1e2104560668049084a03b401e8571045a1262066c0ed1f4a00f421f80ef1fa203347f5848f08ee3b547df803700c6087c04893531ed5033601e80ef1fa2033476a848d1fb608bc3fb8f82819b03b47d281db007a10fc0778fd1031206140c58037022a3efc2048475005a3f6c02d80cb1e460244448928b2622033208ac03d010e1ac4076842502821262076c27d01de3f4401e84851daa00c42368fbf00c6120c7f5868b087e4c0a066d3e11ff100f601e8011019a3e9409680ed1e2201f40388fbf1daa114c8908fea81db04ec7b5812d019a3e9401e805b01de3f440768f3500e6020476a8fbf08a611447f58fdb26d619d443a8ef5006204041168233022903b601e80ed019a3e9400882051dea00e49ef8f2281db04b40668fa5007a03bc7e880ed040a3bd40808ed500ee4f4411a8fbf1fb6113c7f540ed829a00f40778fd10b7a170c076807727a23efc7ed856724f103b60778fd1019a3e941028ef5013e053406f813b1ed600f402d8ed5010a0c9c44781cf01d90c9e01e805b011509f61028ef4839f09fc0e7413b825a00f404180751f7e3b54229813a825b00f413e80831f7e100403f8f3500f63c440968ed5019a3e9402d8187040a3bd4018810125d6027c6158a011122084c2af814f18b509f60968ed5019a3e9401e8f6b064e3c4403e8079040a3efc79a8ef500624fcc13e43279ed604b476a80cd1f4a00f41938f3501023efc34c82051dea00c408090d4864f037c7b5812d007a0534042812d1daa03347d2803d00b603bc7e882051dea4d240e7c4d11fed04b60c3803d00b603bc7e885bd0b8601c403a807700e64f447888f6b1f7e3cd47ed85670d3214fc1348db318ee24d407489ba819b033401e80ef1fa216f42e1812d1daa01dc03993d11f7e3cd47ed8567258104ee1128fea825b04b4077813b1fa104b60a08fdb025a3e0c3fb8326825b033401e8f4d0cde00dc02d8011031206140a08fdb01222244945908f24fa07a479182cf0291033601e8011004203bc7e8837f070a033476a845f088e11747f58fbf1fb61a7c4a580810ef208cc8498f8306723fe43f486cb1ffa190446c40cd807a01dc7df844304f900f60778fd1019a3fac3198fa5007a116c9eb403d839e3bd40668feb0c663e9423f889f1e22027c331803d07fe0e241bb8185124a3b540808c39183e280413a805303f23c8c6298133025a105c02e9148924b11fc3198fa5039e3bd40778fd107120ddc0c293d1008e01247ed8f2304ea14ac6c18e7f018e37a244fc0ef1fa2062c0c3889e88ff18cc7d280cd1fd603bc7e8818b030e11fc44fc4d301fe3efc149868b088a3dac037847288ff18cc7d281cf1dea03347f580ef1fa20e240c4837703163c44492844508be3efc76a840909a200b423f8275113d24960e78ef50312062c501810101363b5244fcf1103ba3dac1c4818506fe3fdc150827f13ea220655080c1160d18ce4408ed50c66026a440c0cd1fd6062c0c484070c6600b40ee8f6b0d1a03bc7e8806111023c442698fbf08a611ca440c18b0312101c319802d03ba3dac0e78ef5019a3fac0778fd107120dfc06f81011406114c7df84d11fee0a8413f89f48c67073c77a818b03123c0c7a680cd1fd603bc7e881850096015476a8f2311023efc2698f110c66119c13e463380ba040404f803b03ae4bac5028632910303347f581cf1dea00ec0eb818508021a2c229806308e63c4404f810125d618ce60f8c75112204bc2af44738316061c07f8277052643a44e78f6a839f03347f580ef1fa206140c382051f4a18cc017804f009a3d347918473203a3f6c06d862b0a260acc0e7447381de3f441028fa5125622042398f8302770fdc09d90048c6703347f580ef1fa218cc7df84d11fee1a2420482051f4a198c0c48185031603544a5802d09a609447b581db1e223d34033827f0086227a3f0d23f216118ce06686331fd51da6021936f1256220485846338d1608147d28663030a062c06b80db005e011402782511daa3d3403190b102f62342102c051222d05ee8599368819b05ec10280ef1fa24dac7d28037044a08b41198f6b1e9a3e0c030866f08e6234446b923d256e24a48878ffd019a3c8c0269116819b00dc0668091088e3f6c0588fbe88e719bc0c2818b216201041288f23009a0352102c0ef1fa23bd42398fbf09a613447888ff7013e08d476a810100ba08941028f6a88e7))))) (q (q (q (ReplayFast.packedGroup 6 0x23e639188f8a82f169c41d541588ee4e7c6f754139b3e266c6de532b8f864caaa08c4ff0e461d6a9e8d3d110714f169e28258a81f4d34746540d8de23a629eec303060219f41bd93dd0e214fa69ca839511d24fa2a05c4ff1d25093641893b5049a4b9a960d2c10acd123e27f85d5091d50262178494a80f48a407483130b4a06c2a02c0d313094d4e9a984769043208492d93b4a807496c0a5540183e60bf293ccdf313363a7a03dc07b24f2452a9fec2430e3a0a1a9fdc73927a9383e1cb84769b6b383c0748db4a7b310bc2754de3a7b2378a9fbc4f9082213029f8cb9727df489c0d7487b972e21ec0d753ed83c60c0a9f4c91507d94f960f092dea7c31cec06e491d878624728c0c4bb23014f7e4088249071d0c4e0bf922911e60c4c48353d9a42a367a746c5f51d19227e44f8282a5874b0c087491d937e272c4a5891ca7af1bbc11e825aa6434c8471353d58c0a2132930d26111952226086888911dd261607d8984a7a70ae448353d186da09ec18e53cd879606c207cc5df074a4f040ca40f581f203d2974c3b1058a04f418092e90f594f160f182fca1ab03a41e590d4a78349b445a5397a72a4dc647688bea6df44b40089128a6db0ebc38381fb04e94dae3d68300a6d304f409f802ca6cb0d2c6875353a4be0fb29a6d22b07d94d2683e8d38a67f48ac0d8532f9396222c84c8ce8a64f496c32d532181d237224c2c0f7005901ee19a898500f611ca93cc29f130a01fc0df5147a4f20e641f68915245e451a98ec60510954c461c1837505fd03d607a802ca607102c9e6420f81f2083c1504793858e1e4a97bcb1f1646196a975c6ef1bdd4b9e25286dca5bf0b14016524f875e493c93282c70cb54b6e99388b886270a0418981aa8abf0e8c2ef855f1fed4b1e3ca8304a26f1f4c89b52c39112246a3c6c78d0fbd4b062df84e6a5530ec40c282c325514ae61f081d08153036489480a9037d4aa61ef880d0fa61f3c953d26525860e3a93cc3bf24f14a4e1cc8de31be20ef492e8628a4fb497c1f75279877a380a92bc2c7071d492e203840909253a3607481b09b23364423b8e8c8c83190431e87de9fb73f6c182499393262352921c38f24ca092432d523f88164fc2918d25b2221476e0288422a2fb008c0ba516fa47e07a28b6c07108e54546055824ea29718241f08296a293175c6a151478732354c7fc8d38a26f1f3c32d51218c66074288bcddd056d3f4637b8fd0a2171a440e850ef818a043286ec3bd24b943562f981b0a14b22ec23b507d873223ac4c789cb06ce407644583eca00b0f641c74ffd82ae17cc0d74ffb8dda13fc9188ff98dda4cfa7fbc5df273d3fae38c828292d325a42ef926d273d3f6e1c182749fa3031412f4fbf850e23cc48947378e661cdc32d4fb98bfe13b27dac42f0ad51e161e587849f4b0f3489b4667900e199a01cc5f900710dfe222837e839f112c0e740c98ee203227cec68d27f53e4e1cc93c09f0711449ec4f6b8b9a4c7235ac44b0d693d8e02a916e9e9b19fc20d4849879a4aa2336c5eb1091081633682049e8b0ebc8be4d2b80c24dc24b2c03b26c91226021848890131614695411b8302046a0c1c80912c9028e0c180a28947100c2514f358742315a5cbc5f5172d28061e48a008b870e942e14f2380864dba31bc06f0c6d3c462eb92da9e0711749884f0187464bda77ac399249524ae303892a84fb0bbc13e45518cfe154276ac3ad26993ad62f293969387020c4e14de980ae42923bfc3d51ebe1dfc4254d838b9e13ec30a4c77a65e096262bc5dd2789314e2ee83eb24be4f12615c62f0a25307e4e5888b21312e5e1e7883a940708348b64a018be23fea4e7c5fb07b6212a4ddc39507cd266e2ec939e929717d49149225035e0c4441d44778bba11da495c3dd01fa06fa492c5ed0c25248642c8f5e923f21bc6ee490b90de0372482c16b248523667b181ae913f489441e88390b4e0c5448346d183621b4408740398a1e13b42d88630801f027c01c800e9137184c43ac58d107521262b992568ed30f0c89b46918c120f8442546338e720372314c399203d170e2ef81968b7b13fc0864587832e157e46189cb103514f62878630891f043445188a52452250480c81b0890b01ec89144838c16074223fc88d036111de061819688eb0f7c39d884888e70f848a8447186da0ef41f3830b050111b6041846f0aaa270a1bfc0370cc61a2c0488891111e4a2c85984170aee4f8a193c36306c2242a13ec11f0f1509a60398904845f19e496f421f8c522192102c2e103d1073e03786b4831708a4180417b9e8a08220a0c1411f723ed422a8f92828305047ce84491f2d050622184411f9504ee3378768825b0cf4210412180de266a08ac0430cde42c2077c02121dd03b602092b911ad02263378088808319bc02040cd980a04cc5fe40cba526206a064c81f01270fe4433408d91360322024c76f0ce21c4201ec03d01de3f440468ed508f23efc2478feb0d1612347ed843f0312061c0248921216609a43f58f351ffa1fdc03993e51f05012601e80ef1fa2023476a848d1fb603b47d280491e9a19bc021843f0312061493e8f23008e050a046c185030e02347ed81cb01de18ac7e8408d811a3efc0768fa500923d34021803d087e16f42e1857101263cd42b393d9007a021c04680ed0ae212647df8fa5087e) (ReplayFast.packedGroup 6 0x23d633e9276913f0f34479889e86170f2c0bf83d5074e20141d1823d16463d7c473871927ae0a1c0f188f506160bfa4c1c98319414f4e1e183ec9307074c6aa8ce927a60e9c3508d91018208f44c182c327d94f4e9e98d54a7170e8445c88e703224e2c12c53ed87420bfc18081e30256501a9e9cce9074e05f43508805074a3644060823d1fee22e445f88ed04b2078c17f82b906f60b0c4838d6110b24fb29e8c3c5244a23fc9e88906930708f406083a102fa20147fb88b9117e23b412c898303c6398c17f83c527a5501e8518190a7db05f440283a51b22030411e8ff7117222fc476825903c60bfc15c890727f635829c5c12b27d948ce86490f50fe643c2350c6a103a5369e92488b48d431a846d393f510160e9c1ea926514fe35da350c6a119413c0616194288d43369c350807b19d23c0466982b524654b6e2598f22a4f30f343918286a46708f46a18d571aa6266c1e6872325b53c0603d80df19a60ad46a18d571aa6266c45c922528f6452468789051a95399e35d875e9b4f369c6504e1d87463c049198fd09b63180c0b581be9b4f36443ca91471aa9365e35487da9b2301ec6694d61878a0f347334b23879648a447981b1050e17a4a1b46a196461a8411e807b08f20ad46c882c307a2365c6b08dcd2826372445c8723244a23cc141883904024e2a6cbcd9701d208f41d080c11b4e3abc75085d91336186445c88bf11e623b4143875104bd369e74688c7117650f493c4d9188f236446b08dcd282637246d888b9244a51ea6c8cd97047a0e846c888b9133649e4a1e8ea09b2348a4a038e8d1ccd2d161d0899b1b211a865918b43168a38743508d7790aa51c499e46a19aee266c45c92252452369c71585f5079e06bc0a68b970f6e1f0c70182c30d412c8e03d8d6d16462c7c6cf8dd71be203a41e585d9056a37cca1e8df707aa2154a2a81b1118e232c45d88f70c0a21541ea884d0e320a1c1af9414a8ab17a4a38884c9b330f549fd487790ee02426cbcd99287a365aa19c6ef102d50be758942f1b954f066fb8d9f287a37ca8a3d3c11fed428e9b8825887e303041f8447987960f346e6443387aa10ca056c5c5015a129497e443390b24fea03dc2a3228e0ebca4185e500f620c43848eb5030a202c2198479273a428c1d782e904e2069a23cc2af03a110ce8a383af2906179403d88310e061c243858eb5030a07b4157880b1e8a0c0c98881e106f60b1c16182c5027e21b4a19936507de246445381d103361824a10925b0cb6515411c808722da00b46a98d3909fe043c06f934e80f70a8c8a387ab0f52520c2f28185055e202c1d7807b068a0be417581a703a2034c068943308f20f84304926527be496c32d83ef122e2214a3a85711a86160c2bb8d2d1a964efc3e884330ad551d68a3880b290606142f2860924b60ebc1f092650f2a52243fe44798562451ca4183af0bca01ec17c81a7055e21b413888fc80f7451c3d587a9290606140f682af10160ebc03d82c305fa50e409e81d114fe0f6490c9111082901ee8a3807b103e50cc9b282b1290607b41578251059e45140e8827128ea41a40dd803b21920794081810111a2466c81390b30a26088c23c843f22d242348c6407ba866451c9b282b1290617940c282af101623f443683ef122e22140e8807b0ff7182492d407b91fa21b49b287ab0f521e540c281ed10160ebc0e8939d0c1201ec9329487070609d4a15916d04721ac43fd94898f6e51c48a554878c120f840c281ed075e0bf4a1c838f27be04f432d9111290b45b411c94558d365152a41c2af03a54e8e4a088a70986043424f93a291b31f1428b85f311b1434627f83cd0e464342a38c73f28e152063588238a8ff037c08652318372059c0b09230a8fb202c34880dd0c121a8ca015445a88a33a2139c3af05f609cc0d3547b878a4caaa3cc2f9034d0c7e18f814d125551d61d7880b28e951de00c802b028551d60c285e51d6a23f43818271104e0bbc0d346a78d4e1d2aa39c605109a212c39f9136a8e31d0c9da53f18f6e05349f8546f8186064aa36c0d121f151ae1d28476a8d31c649af524d874a4932a33c43109d5519697092e70cb5518e3a482a0a7df0f3c2fa93ef26bd518616387daa8bf13942b5545d85860ce28b6c07322d9161e1d285df0b0d516e4c292b2a8b316b42d884f0a8af50f46a954558d3a0a5a185c2b910f10276185809ca8a710bca28c5ff09cd4b062ff92c0a89f0e3c2e290f8a89b0f349138cbaa8971a743ed5449802603faa23c5050d761d72a1fd43f1c0551166a98cbb244e355aa21c5230b910fc62e183f1021151062f983cf1402055c9f7543f9cc636c4733943d8796489aa1dc3cd239515263f4854884f32614162838e813b0f141878279013950e61d781f9027e0bf2a1bc719109950ae069942aa83f507ca1ac07302e9451e8a39433855e347aa18c33b107f1edc41f542fa44e3ab2a16c01502e950ae1d7819b01a24b7c17e532f9176064a913c7231d1a489c9af521982ce48628a3d1471aa9407680e89caa28f0a8c8a351498be2212274fc6291d3d451e8a382c306a63d141cc932f0f2a452440c51478562451aa14c16b0679509e2ff83db0faa5062a12c5db0972206aa11d0970acd4b1e09592c6a84318241f0807aa83f0b1408e82fca83b0e6440c541b8faa0a5aa0cc739052d)) (q (ReplayFast.packedGroup 6 0x3aa2026cd910766202c056935b289e06142f281d107ba499402682c306a635dc501838f26ca06e40b0824b031501363a0944f030a36441d9880b015a4d6c0e883dd24ca1794954804d034e04fc09e81bd00f60e0c436874907ba083c1084219a0c2408c08090c08423181c9a7818ba4b600b203dc0ad1b22202ca27818507664d6c0e883dd24ca179402681a7027a04fc0de821110624aa43a0807b0e8e0e3c125828f10da1824239925b277e48642c7826909d601243888c2b0cf61262054c39504b501366c883b3289e179410892a90e82061440580ad26b6074403d819b10da062c1c1860907ba03f42678749270a0134054418b83160c12108d2a90e82513c0c28d910766202c056935b03a20f7493285e500f61ea43d5881f10da182492d8211034e0be4177813f027a4ee495390a9290a0862108c1850766202c1ee92650f521eac2f2860924b60a341c183dd076603f43a4821105410a36304925b07ba0e3c953824b051e0a348a584730fa250b6a17942d01b14aa615580ac8e8b061440585e50c12496c1d983dd05861d1c93287ab276a4aa43a2914a8e8301ec0568d9126b6513c0e882ab030a0ecc40583dd24ca3ad447e85e50f521eac3a054758cca07a23a0c0fd1256181c92d87410e221b5427689b728af13c42178512a8ab0e5412f544fa6b6074aa1bc7c525f506f60de925b01e950be00d801101b10936013801901a90846108824ca84717d41e781ae92970f3c4a553ff879e4ffa35fc50d0d7e10c424b4d2d9a86160c69649018982240447554138dde40229c5c6f71d2d36466c88d54a69308ec38c93849b234d6c6c893491a3d4dde06c81a6a27f1e5489f535b855202b29a0cd5319a625a46505315885e49be2ff9422a4af193c32387de843300b407a824b289d059e0b3821892fb25f441e50eb8c020a5a749c67d0e1d1d1e40893148e831d043a3865a9b17059c0b0802c862f0f242fa8b97062e06ba6b6c80f24ad0136026804f06050c2e6c58d6d018637ba055c0ab21d502b603d942f10160ecc749830b030a074405683e124ca4d0475e516d87c2182414b900588e6158c27540ad815a0d4c80250678ee220c2802cce91b2208f46b08e9303a250bc18585e5030a01ec1d980ad068a347c6878d57072a26ec3e18807286e244c48b9225113e2214500883b0e32352c2d393d105724014a0987950ffa350c3bd8583278a10bc6965005a0ce23f275ec5e5030a23f4a3e86d301b93a4e1fb80ac9b1703046c54e1d8382347a6d8d16d01351676094945a86174ddc05640af8f0e49bc3d640ada6b601eca17830b26824d6c9c5859d285e179440583b1030a33a46c88e93015a20c436f8d1f077e0e54a198ebd1c3902b62ce8185076250bc405938b1d260b0c67485e526b601ec6c8823d1a3e0efc1ca9433122a23a480281a7027e04f46bb83d924ca0e3c303925b005a02b4a2d80af136d249e4938544815b181c1ec92651b6202b44c294018a3e17229b2c3b1027e5002749cce90b3a0ec4a1785e526b601ec6b08d1f26ca3a4ca09c83120cf1b7ca094e939aae343c185935b10da01ec2ce942f076217949c58ce91b2208f46b08d1f072a4d94a198915100e1dac3bb877b11d2244c912818514021f0c41d85a710f20ae480293c5034e108409f93b9047201dc04d842f0fba3a4c0629066a88b21246a95437900e08f468f8d531a1e0e54a198723113e244a70ec2c31c3950ce1ca83ec891f1bc42474feb84023faa247c0c5091d50bea178d54a2b713b427584a522b550be6748d91047a263c69c542988f250ba9f6c17f01d23a3485388c7119621e447b831505014e2e0e8935b87fa0c2a43dc5f5079e48a4912887a8d430bf43408300861701ec18582b7061644846ab807b06160adc350938b19d216740c285e500f623f436f935b07860ec475a93ed282550563db856ea827334c69c823d072a26ec0628ebd04bd4fb637f87a90cf2202c53f936507b21054932824f276e02ac05782151b6251740dc89b6a7bb0f6419d53c58c0e13ac27381bb01594f0625384f09c3b0f6470e538ba6b601ec66993491aa94d6e1858d1ea43302040ba5005876202cc0cd93c49baf1a043d64d7787b248625a2c2c320091a860e8830b8b3a0ec40c2830b1016179475a86a107aa499440592d91aed1a862ce81c1197633a415a94571aad0c2e6aa8ce91b221a842ce8b451bae070465d8d5301d218141854e1d85fe0e3c0f1823b04b523e607488f89baf35542ce81c10d422d146c8879519d208f470e8dbb047a0f540748b23137e0e8c3ca94331aa520762ed86ed103923e647c8e8c968b1a842ce81c119d211e4a224983a782375a350cd990d410dbe466836e8d4336442ce81c10d4124461d1901e8d4335546748d5719760e8c11e84791d1a231c4748fd11a7116762ce8ca08b53097c25b88ef0b522444261459d83a605f44c183b30d42504c6748b4510aa36441d080c1047a4e2c9f682b90586358448388070b3a3abc9cf88bf11da4c3c3788e9a968b01eca098ce913060ecc350882b105a1b7c2d685cb168a37cc6f784ff018650546fb8f5f27ba1b4c9ad812b0e2251bc0fa88bf05fe229c161810d022203a40438d9f284208e2a0ac0c321a1504e4c183b30d42217c41586df19d236445a2c3a1018208f45a29407a6e2097a93bc2010675) (q (ReplayFast.packedGroup 6 0x6141ee81a904ee1b7c33c892b01fa334c05b80f3064208fe3a3871081e745a48648e2b040e019c07940b7847e02dc12f40a188f2064405083c3009a0a8c1f78913244a0b8c12d88df0f623ac246fcdfd265638ca12dc3ef122a48bc026825b07de0b8c48c888705460a2c46f86df12d638a43918dcc92d70f0c77a48df87860fbc489922511e60a8c1da83d90f622f945f38e290e46506c41c816b120a1edc06f8287050a08ec100833f068608a4164940504e91ec61c983ef1226489448a922f05463fe470a8d7b12cd0b8e1f78915245e3a7c75640a188f20fbc48a922f009a028412dce490c52390a050c47907ca0adc6a983ef122648941e180a104b6378c4508e65242a372a12dc3c307de244c47f825b1dea0fbc48988ff04b61bbc949425b9cca1f0c495814d12d5028623c83e5056e354c17183ef1226489448a804d0f620f0c050914f04b6372c6cf88a18dde3bd212dc3d7078648bc403825b23962c8237ac9132865167e975940d1be9096e788825b1be103ce46f88a101e5096e37780fd1036205c2cb859f04b64d2441e42e385460a541108225235e46943a7871323550a2e1f281d08143083402682e307de0a8c48989150f624894917914f014239246ef8dad0dde4ce414540a1878608348b483ef122648947158915245e0a8c7c6830904ee201c0508dcb15e6367c37786f481430fbc48a922f12264894151820d22d20c241e1828b0b2e17c40508b219d4e0afe0b5892a8143028440d428b87ae08341e192dd107a1edc38c9391051606d415040a184ee4894715820711be22847c688070dd21b843778b2101fa387486482bf00ce03cc050890685c708348b483090786201c0268e471d5a0e4c1f58913122a48947158277040e237491788fb17c607647c682a31be60b8c37ad0ad0f4a1e6c12d82411c390b8e37a86e705c625fa715c6930d2e20e270ec1d9229a081a171c2bf0f360b8c4834df784e20ada6e6c75b09fe3a626e4d225100e505c9e84dbd82d210e40424dbb878601347238e271b920e4ca074c678732206a0add22502b6169c63349838a3e04a41c385c891f31aa485f45a98a2e1044298447985ae0ad468f436f8bb6259a16bc2d7130607440c882af055211e41b7448f8bfe515c7dc436f9aae0dbc67488f919750dbe0268e471cc60aec1b74479855216a46fb8eaf1c563734750847901d2123c74d45a987720f4440581851d6a0aa447e86df0cf21c4436b838f05720dbc2d4804d1bbe36b49c58dfc8b5333a440384791b7613fc2d488f991f208f466945a99b3e16a46de4dbb9bde4e2c6dd45a9873608f42ea80c50b510dbe403804d1be6389c9908e471b920e6c11e847927fe05fc1b749839c3a064216bc1911c3a0b5c0e8487987ae08341e785f514064fc419d42d7855e0b5ca1482a91c510b5e1548983100a0e8c93b8ce9289a355a12dc8e910f20b5c12d53ed8b3e206a93bceaf1c4e4c846e483cf1d1a429c11e817f0f6e4fb4a1f83d106aa49da9c5c23d11f149de46388cb10f223dc15c927705014bae9c586ed25d54e2e9c58df2a9330edc1c74903868e240aa4bc025003e03faa4ac5831001524e39086b30eb952463e285770ff951f61f0880d030e4994a3e928ca91f163ca46c559288951f6381947ca9170f144d954899c2a0f2c6dd54878c0a196c89b8743052d08461d282108f231e4428f82cca70b16b486b497d878625f20afc39326b5056e15d9384800f057c003815aa90b1f043fe5353872e4d4aa40c39f1ff1513e6c8926d1e21511626c92b28323074c1578190a86318f43a5542f8d1a0bcaa0dcead22923a9a9c2c8070f864f42758ceb11c523994a3d8eac85130a24489535b87860d341f55341922648948e550c1a45248949ff935f01be4302454c8a907dd4b5e04381e329014a5e1a68d1ea29f0f0c2fa922d07da037c4899229244a06bc5cb935f029a1edc38c914ea1831c6415041918322074a854c7870fb506461548190a0a70f6ca0d48f9879623e2725c69f0cb506460c881ca9af7165c4244d6190a218ca0c8c19103a50b4e06f890484b30b6416992d704b10c2e1cd92968323334c860819110aa18cc026830b1ac235ec7238dfd215239041d08c57a61e4dc462b4d6199d2328411e839b0616354c69c86f1280e315a0c8c19119a523be3c386490fb5064615a8ca111de33a46b0804d19fa355c11e80c10742201c6a981910e46274441e8597273e22e444f8d0e9ac3358470183c91c5523be4778d57079a33a2477c35501820e840be83d3009a414c7238e4b1bfa1c8c403823d2152097c25b88e711de0ae491288f3243a0a0c9cf82010b2e50c2854c6f11c81414e6ab835519d2201c06083a102fa013411e819113a2414c9cf85972889414e45c88bf120e23b4854825905aa036c0a2905283230e840be88bb11d221e40c882d504b14aa6106914e85c7095417150c1a182074a14ec299056d02ae14e80aaa18343046aa5297917222fc48388ed2151430615a9340a1530db41688258a0c321643195023921e272c40b4ffd8cf24a5a145c28b04150a2691493fe850b0a241b382849b4f230c4e592629207240c4b54d91873a17640998194851b0ef41f54211a8d649b47fc420f878e3ff20dec8bb032906e633987ae8317369c1f34161804a005c06b40ad90a24f8203dc7c30f8a) (ReplayFast.packedGroup 6 0x1f3c195896a85cf0ec4406818507c2499439c914b10a20bd4161838f095a167417385928b3b1ce48a5860526062c822c9c0f722a2194431f89851b164ba2173c185076220341f082c3071e1f3c932832b08e6454489486510c7e0b9ca2d87ad027a0c12256c2c30e72452c3e7835312d50bd6256885105ea164c1a58c068b270d2c6898cc71a124e0466e42f58c0a0f8439c914b076220340c2926505ea4c0c23985930e82495c00d824f1ada1f7c354877e8b27211423942f5895a1ce48a587b710a2037c2c983ef122a246491788a705ea34f4696909c85eb174462b42e78762061493282e705ea0e3c0d39151036a16bc328859c9af70e541cc8c3e9a5b335c0628d3c98af0e64314881b199e1bdc69a4be3a5860fba272c50309fa349a256c3b1101a06141f092650e72452c4288605095a0b0c3e7838f09ca03f4495824b26060cac4b58d8a964311cc6c584a709e213b4286856c92d70ec409f88f58d424daa282c5eb0a8912b639c914b0f6e0ec4406818507c2499442888590c0a139407e892b260621cc3a0801b095a4a0c28248d3a1864094080906290e724ac07e88458e72452c00a801102ea158c3bfc77b09d51396428885909c91d062b193c1277d006e00d917c8b3f1ce43028db104d2143486b81a68b27301c60b8c0f0c521e742c0834b136914160a68a5d1a364efc3368d1c89cb332466f8d2318124e0468c44ad9992348c4758d1888f313dc73343559e6a497ca1943238caa190c3d9430b818e1bc462b42d7830e12b40df42cd80f6304a0c8c1850bca500a050c445091101ee19180a100f60f5498e807b032206142f288fd1d6a19e440683b907aa49943c38605101a496c3bf40a18646028403d83d5263902860508ddd00f5048e34087ae81db00dc07640f391a642c2050c0a103a20fdc03d880d03220eac0c283d524ca03cc3a0830b08f2211435182d702461f341aa86c723b20b342aa848b101a1cfc37c932686ab1c5c919412385ae048c36391d90b1e0b3216bc0a105ad048e2c7812286171d0407980a10b2a0c2c93882cd264236d4282851323e247fc3fa919a8617028409193211b6a1aec6969202859b43b486487f521e9048e87690f10fee4322079c0a103a201ec05086050f6206440c2880d07560f541578f5f0e7e1a8c055838f0f1e07dc14581230e821b1c079428b86aa0d5c166412381422c8403d86051ebe1a8c26c82af03220eac0c287410516154c09180f283ef525c185865a8247013405085930d9649c4338936f1aa6167c43991fb020e4132079c191075601ec1ea818501420abc1458355101a18147af80ab2666154c184838f02461e3c27286a309b21cfca4b81f7087e163c24d82e3249608ac03891990cb644b4898867b11ea41d4079859f09fe457480190071d3252246f782531c8123d68b4911f231903ce0798df283ef0284272807b0e7e525c2c98b21043608e447a8de917c61a040fb9131225235ec83a810712d6406c81d90470a7e3a926bdd027231a46948c2837f23412f8e32d801903fd2c860389449013512b6091838e864b040483943238142074216bccbb01d233a2145c3d5101a1ec43028f5f109602ac892426f80460b24256412787c2061440683b924ca3af2050c19100f620341f08be305460944590860901ba1a443a080a106460d64a10916904de11cc093906909b213948cd918d020e409c1158235228a0b5c8d2426f876a06140da8123071e09bc1338263051641a48d5914509a2079c8c6851311a210fc92843239642064403d880d07c206145f183b524ca3af43a080a10546037438c8691061235ec23980df1b3e08841198231064a0c8c1c7823b02b213642728dad12d636ec083850520be447c8374dbba2f247dc8ee8453223d36b673d8ead1c4e42641df8fbe9b3f01ec40681910d2203741f08be30e822c840508d7b08e6154c6cf9069061236b48b484d909ca466c8c6911f087e11242c991a09b5b088c81384d9020e466a6cfc07b101a0f840c88185076a499430480d3034609bc92d82c9130935ee1848185036a0cdc091832b04de0a2c8b484d1231a144c21f911e824f137c09342d78076112c9298124824f06140d1826f0b92049c16b433186560d62091c33102452f8e03d8b21222d0a2e14590c892070ef44814b21838206424b5d04920821d5482648df8c0221323d8c023003a03fa23cd33d00f50c2e077802701fd0b8e27284d90925048e09182d78f1e0b32168c349236109661cc83471e2249244e0419982fa0c2c12c8198851741a4081919a84b70f3474642538736094c16d82d1204508fe023801d028d03ce0628e9680f7355c16b807b009a0f94050d29719f901ee03d82a3014201ec0c888fd1d6a1e541dc85e5101611e402686df07de246444380f3122a23ec0c2827104ce069c09580b705720aec1c7823f04b6380ca088e5e84b70f64145423f9b760f6473140f39bfa391ca088e40816f0e4c172407b88f20a2c23c83e5056e0f0c0c880a111fa0fbc48992251d6a0ee40c2804d00f6472c4958e4502d603ca03dc47907ca0adc1e18191014223f41f78913244a3ad41dc8185009a02dc1ac807b01e70f7433c892b02c61e2c11f407b8fba46cc03d91cb1cc102de23c839307ca0adc1f7891511d2244c9128191014223f475a83b90786083415b83090322)))) (q (q (ReplayFast.packedGroup 6 0x192c32693689d5f0e8c40c4ead8742065a2bcc579173e15cc5ce45798af215fc5df4ea78bda17bc2f58dc68113182c044932491eb03a447a4ea18bda17bc61a4e9fa4da23aa74ec0e927993a3e6fc946b1ae53a362e284ec8b6f17fc2b345938b6e164a715c0810879384e71586149bfb1ab432d4895879e199a410c5851a65162e7dc843c893b37f420e42fb8cb60924a3242f7a05a384c821408985621dc4044860707fa1dac3bd84ed094a17142d893030eee0bdc0c382e70c1621a424e87ab0f520bec44a882122b6519c2c542fb81121dac17b87770ef6182c17383fd05f6074a24ec3b310610bee30384ed094e12942e285b109d64c0c0c383b107fa21a441887ab0f52127417d892b07ba15b4040926526d2456c0d389c30aba50b217dc3b10f1a08e491a82fb26ed127624e94671d1a108a43ac8750c2939ce0db93a098fb47e44b74b458bda4b72404c37b06e20bfa3c6c421120a270a2cdc5ed07860e5484a42f787f60bdc6f845218bda0f0c84a42f787620d14303818701120b9c167860b038221a489385e51062496c3d587a905f20bdc0d380b30ed61ddc3bd84ed09d639cc25284a725a6088406c8017005e3a34028915b28ce1aa440482ab06a648642908c7d05d6166c3c68b4523d131f67478c7d1d37173c74bc5cd1a693a3e81e9045204209fc4224c7d820a31f473cc6171cef20bc1f74e738046005406c40898ed60222735c5e5106131ee1e1866698b70f0c1aa478d98b61e3428a4c5b98f64ecc62d4b45a07a117c8de4a07830e2d124a3ca0d09ea281a0f9c40d0caa192c3ed85648113022415981f284f317b430a41f38c160744044877b0c160b9c4348709224e0ebc0c3860701f606ec91f827924ca074c4a3826503e650aa733c397032d37d66fa91c5088e477a721cdf5205a384e22290349beb114c22f91b698fb34949d98d0498eb173c2e68e1298af17442e68bc88eff0e649e94515990613d463d412987624da49f28128890b117c68342eb8b9e173463e41f38766202c0c285e5071e0bac41841798a0613f42c08e7e811305e4173860b0efe1ddc3bd82b5055621a4893860b03a6315c1d9860b0b2a037c0c281d10c0e03dc07d81bb036a48fc9329369128e02cc89481f326ca48d41618421090a15ac4048515231e40f48de80031c864eac04490fc928f0ecc40581d303a2179407b8947034d315e09c841b1e2a19fc1814947833e496c9b4478d89ea4ecc62e477f8c1605e4173835706a621a489387710eee1dec155822104520ecc1a2860b0b2a037c16793f503a607440da85e50c0e03dc07d81bb24b620c4932936905d6069c9e280b322521e3401785210efe36d41f7891312324894453810d09fa140c72b89bd1d09148628a9171000647bc89591e9259219948b745158a42166c27a8c5d1906145463e459b98b631d46398c7b0baa4eca290cc570a06395c73f8e850a2b17349d944e38bda166a0bcc60b056a0b9c43483b30ee214340bc8db110621eac36484971cd6108a162c3c31a5905e630592d30a1a1b2424e840f056a0b9c217843100fa138c26e840905561dc43058869076638540bc81d303a2399c61685e501ee06ec00a82c5027a145429088310fb21e544a382fd1bea087473985cd1a1639dc1a58d1a9cef44548cf831b22c539ce70a8e730bda184c4b78971244a248c29889bd1a1539ce70a8d490a62248c4b886130bd635424a3ce15068a0d4c4a385cd1a92342c4de89d313b2221444583ef290a39ca4a3c9470bda184c4b7897112f64894491888b0a620fbc7398a011ca1251e73b86130bd639e474e83ef0a62251c48d4e7792e225ec491888b0a620fbc73b4e6b9cd6074a6c3c5d30b9e17346c34dfd80ae37f2629c3a118a53a3600b80191cf70ecc9da88309cd714346d883b1027e069c0288777092d36c62d68db0913717b444d42c7858a0e1c16394429cd30ec49f2830105fe076c9b44e67830a21a461685e5271e20c2616c18510d2449c2f285c8984b0534714489583b6225260dcc2518363cd461641ad8bde22340d64e65a68e005c32d42618bde09840d64e638ba2173c6404e618026004407f4e5f89fa39a2724c3af2485364e2e885d30b9a364a723d1812325391645d8f349c87474c8f48453207937ce9e4803c8f1b22bc3548df30f19390633d91da9c6710b44cec99d0e5138ae94c81ae9c5317bc13081ae9c4f0f0499f4e1d8b02327270ac57b0b023502706c80d05864aaa701c5eb0c2509e60c383af24ca098c0fc82789bfb0ebc02880551fb537d60ed821d25e251720a1c029002e050a6f9c55b115d0b9e17388591be3182c0e94def872a0e645944de38ba250726efc5031d0537361d881851b97499496f838e9b7749241f74db58b02161463a4db18b62139a6d6c581196d367e3ca8d2d87324074a0e4c5789fa4eaa590c629073249724b5c5ef078211fa18ec3bd063923d61e593ce90e72ba456888eb15fd211628184fd1c191dfe2c285811cd51d062e885cf0b9a3a3a094c1a7005a16bc09442e785ce2164241459f8b02346a2cec5ef07824e9a2c9c5bf09e112b6180878711e90bd64aa861685cf0ac41d8880d030a0f8493287392296181430582e701fa24ac98182f50e821674320801b01b2167c2c784230eee1dec275849d0ad90bd639c82e71256452c42888730586) (ReplayFast.packedGroup 6 0x1d3c3aa8f871f223df43518f8b1016203410f919882733d6c09c8f7b045a3e04331822b1d8e111c34c80610d7208ac763837f1efe202c406874d08563e143aa8f91043e3df209cc811101e076c20481391f0219dc72541399eb6013c1158ec702463e2c34b838707020cec204845f02721a947c381f1228207d63a6874f08563e120f8c061034b261c91e82091a5609dc1488f068273204440781db0cb607d410d4123901e20342b180578d521f62027c22b07020e1c19c822d009e3b1c7ad8f8100c21a3409c8f8b034a015c7bc8123101e20348a0874d085627340f88f848247262c95b8f3680af08ac763822d1f02069403088110b8a0e342dd85b303b6101c34188f91ef64c5c8c686a31f0e16ec0ed84070b6620442e2838d0d0623e47bd805704563b1c1168f81034a203c405834f1f1209ac0f68122869f1a3433087f1039e1af47bf8f7d0e9e4f6c7c2426b9bd20de44058387277212b20d2c45f08a63de47bd86a9231904e6115804f1d8e3d6c0308f2d045a3e0496488e3256e0694135843f08be04e47bc426b8fca3e249dc93291e3d0696116804f1f023d6c79692c9247a261c346822b1d8e09b40d28f8508ca491210dc80f10161f940918f88834b08b40278f811eb63cb496488dd251608ac763826d04d63e1477381a51ef23f0c32f8f5b1e5a4b2491e89870f6e1a344bc86bd1e4e07c63a78f86834b00c432f90b6809f08b41158811101e076c10d87b71df23ce47b480612646237447192b71f563e8c1ff80370122022c8c0845908123f3c0d282cf009e0d3c0f884d90cb50d3e34b81d921e607fc7f8865d0cfa1e047f6897f0d9a13447f7404f809e3bcc08084d31e1d069699188e1034a0c3c405880d069e0f947fa877b10cd3eae116880f10161a0c7aec7e90f5a3fc226cc22d1ed201841358ef30062022c08081071e1e3f3c26984d90d5d3ce63f6821a88572044405842a9e4f1a948c691ae9df308b411587ed1da53a4e408880b0e9a1d3c76b842b84da3a4a10dc22d070e0e0419c822b101e203410d842b1b2e3b72215c40910221714407838d0b7616cc40681db08563da47958f7300be1aa447c918d0fc61a047ae85551ee23cdc7b38f27112110ae030842b0d523fcc79c928111c64adc79b8fab1df23f0e21f81389e6f117c965442b80c21024408880f101a076c8c6865b0d0210ac7e187e30aaa3cda7e1c7f3201d3cde40785bb101a17043ed8568885710ac407880d1fe63e8c7f887e3006e02442aa88911fb23c9e9458f028857203c406842b1fe63e8c3f1845d0aaa3f62215c80f101a119c22f8fab1f4215543f1421b845a0e1c1c08339045610ac8c6821b23023c9c797c45308be3e52793c22b23de3b2a10dc21b101e203479387db1db93c9e79b8f2f1e4d3cde407880d0fb63ce2797c30d1e5e25dc9408fbc9e5f203c40688e111c60c1c95b92cd012214ec01b87e31f553c9e407880d0fb63dca215c22b043608b41c38381067220343438f271ed23b147b08f7308a63cbc44790b3085614ec3ee4f2f88a6063c0488ee5006609ac78e93b90fe63dc2793c22b043608b479786a31fe63b7479c8fc308a64a0447192b71df3063c04887f31df200cc807826b27723c9a797c22b043608b41c3838106721abc797830d1e6618f4407880b0fe61eb479b4f2f8d0e08b411582f311c2238c18392b71266477c29d91f91f7a3cbc76592cd087e117c09c8f94a3f308ac215843f23de114c09c9180a3df10fc1158ed3088a04e476451df901a1f728edcfb3088e3b7a4bccf5b1e5a3dec4bc8f8aa38b47147d084571f99471622d84611f3146ce7c887ed202946be2688f98a33f1fac3fb8f8aa3331fb43f58f7e935f11f42ab89aea31b204440781db080e1a0c32d51819f7a3e8c2238ed29f53198c3308fa8a15b0eb4856517d9292230c79a4c8189f61bb40654c7f9902321c37b8c7e99031bc43778c808dfb1d4436682570df905ee346817aa2f320bc14650758786174483a51718b021734492516f877e45a61f6835f050d45763918666a29b141c074914ca2b70f042f79094a29f0e8c37780caa29b17bc2e8847ea2570d2c1465129a25244ac81d5125a24a47748dd845523c144ae8dd845d23c144a68949047088e471a894c44308a240c2892d125238e11048f85125884a112489250e58d324392892d1c30886477288bd20b0a5e440a0f5c04303d544561e185f1270e1dfa87ec8bb24993a062f786150b1a2e5a63cce8118f213d463f4e818a0613f474050f1a1e2485a87acd3b19aa031c65148758bda21d2280c5010a0e31ca878d2090a52473a86bc193250e1842861d32f12e142fe1d6882aa15b2184416509d8bc6069a7edc3af03da3f6a144c28907dd41d61cc8925113625c44bd922f111650743f483eaa0df26d4a0e50638b021e742ed88050a2e17ac98f896f12e2248c9178531103220541b084af1211417e1cc86ef242650ca826c75b110e25d2822c34d1ced408e17a891aa043163430b4e779cee42f280ec3cf2395406e2f5857b0c25162e2c584eaa00f0f3444d4ebd87723af2801c5dd28dd0dfe031837e9f0700d47c14205807e081263bc39b18ed152e2ff854a9f7f17d49d24f8d80f24bc2065c5d101953bd696984970b2937fe1e48dfe98fb17b463e86129c57155c7154e0587860efc1de8e049d63)) (q (ReplayFast.packedGroup 6 0x11240f9897908aa115c2308235237125e622b8409080e46d422d823523a911260f98457080e1124221844f046a46fa22bc9790812101c793444b83e610fc32586430812112c5df84590882115c527903b1eba40da527c43f149d2efe2258a7f0c2e25c45df8a68889715fc0f9843f0c96190c2048407089646d48e18a4f2056114c7ae91be889707cc21f8409080e112c7b191b908ca293c8144f638812101c2258f632375112e0f98407089a112c7b89031046a47227b8c1f30896113421f84071ec6293c8174f6383e610fc32586431ebb1ddc3654f279e4e40a4224902a9e4f1154221903292f311744bc4e9f9d3e3cd2783c5e90c29365e4af946a949f008400c809a8aff29bc27981f3149e15fc30b8971245e405a5b2c3cb2299293ea278b648a23177c9078f0c83e707cc53f8a4f0a222d76315862d0c36188c7ea8fd724b514465308b5d149e063400c802701ae3c9c7ae8d971752284c78380c30a22189c8394f5d8c4a189c8f84f2796ba293c7938d9703e23cb42fc925a9e5b3f2c3178fe483e307c47f44f27803206340138a6101ae293c5d48a131e0e030c2888eed20e63bbc30f925a9e0f284c1088bc29dd3102420385111dcf1b242494ec78faa05ba0f9ca6916ba07cc4b88bbf917648bc2e184bb1e1907ce5278a610bbe185c30a85710bd217bc2f585ed03e62efc5efc409081614346fe41f383e62f7a5dfca87042227824afc0c312bd2d765278d2b074a177c204840b14fe3b1c5ae85c31176230c4b889cb0c2e18542b885e90bde407c5778f0709d206d49e14b5d949e101c76391c31a5629fc53085df0812102c53480c31dce2d7445a89c912aa185c30a85710bd2124c273876714452d765278d2b14fe29a477384071d8e3e5c7cc91c3031a204c32586550f3a1e7c2f38bc316ba496c17385ff0fb22f3c5df87c123813b1e7638a4f1a5629fc2ef85c3117e22ec4a289710c2a168c25f8a689d8f293c6958a7f14c23b1c5068ee70a1a288a773c3a50bbe32047fc86ed0b46483a763c0c314d134ae763862f0c4a34aa763c40723863e647cb8f2e9c9718b48e14a4f94c2392c5348ee714de3b1c5278f271026190c32a87ad12e23b1c203879d23a218b47744f278b1229fa527cec70ae2177c40986430caa29a427d84fd1dce25c430985ed0f5a284c203944f0f3a47445278a8705ce2a5a725ce4b14d13ba676385710bbe29fc79386129d8f3b1c2798409080e124c7748f2c9e730f0c1f54ee99dd2195440986430f5a101c3ce8f391b2e1ddc9054f398eee4742774c019031a009c06b840714262ea40618e4b20da3ba430f8f389d8f3b1c53f4f2d9d8e29fc40986510c861c3454383a51e5a230c4e58ff914d13cb62e180b314d2392c2fc8f2c96cb28740268b649e5b101c2798df31e7212e48e78fa71e593ce6203906d1dd63cb2797c61f1e5b189c92d41f3a78610240f9816b16093c9e2f685eb0bd213cc204840b17be139c39c8bd70a0e2862783c57b177d3be62c08a6e9dcf0e9445d922f284a170a763ca6909fa2782749c9ed09fa2ba2725c4b50966161a6fec73909cd37a63ca812b01f1375e40685fb24b5365e294852b01f134ae2038faf1f66187492d49798812101c23184512369191e31e86470e21023e02e810508ca023a47cc05f09c1238633286bc8d730e8c37785d110351ad633c841a8d4b1b4ca18870c882f010c20b46838bc242b2340c53f1e7919de7c887f71fe9198e3f9842b1fbd13668cc919f1fc1015e316805686ff1dec1bf442b8fe21fdc7c44299853213a220fc3fd10cd0ca6407880d0d560ca43ed438d8f8e25fa1bfc80b101a0fec317886a869f204440682950d4d0cbe1fe886a84d73fd43f29012845b3cbc76584451d9108a68668ecf08a63eda10fc21f04523eec2208fcc845311542218fb6843f3e547cc84491f4108762ab9312806f087401b421b80be3cda104c811101e10246fe41f58c22013201bc229006d0486407880d024104e6407880d1b2d048e76784611da1048635485550fb1015e1fd9126809f44f47794037845a015c091804f1022203c40681db006e0484204865b0d023fc409c85630fb104e63f48ff2824308b402b8037231a3da4091822b1f7a46040788ff303ea1a043f48ff081e3203c40687d90fb614ec18481a4806f04e402b822d1ed2013c406863d03ea1aa43518fbd1fde00dc3ee830901e23bcc9b08fcf223e10fc22893131fb103c67f78fbd04564dd47878121087e107c8c040378a7615647ec80f1006e00cc7d18f631e4107d602b822d02463fcc407880b1eb907c63178fcc834b446c872413980ae08ac1168ed280af048c027822b26b204e47628ec90456069476587f71da2155c02b87ed1db9015e407880d00ad0696346822b088a1fb476e81a50fee45043f98ed11d263b6c76f855924aa3b620d2c44500de4c5a09cd3590246013c407880b0fee1fb43f98dd7101e202c4068fa91fbe403c8098f710ab20cbc03087d920161aa47e086b51fa61dec10f4123809e08ac1c083871d8e3d6c09c8f79231a07c47bd81230d3e1a9419d8f811f0e07d48c686a51f0e1a7c7c0868700c206948c6869f1f023f0c10441f183e208b47c041f182723de48c6822b1d8e3d6c030845303e24c5c10440318062041c04742099f3a3e1421587711f2107c63a6842b1f0a) (q (ReplayFast.packedGroup 6 0xa9431386150bda17bc582462792de25c4912922f10e64d7c3138bfa88c33edc0e0845714fe203424a84f30c86102401580210caa103426a87491bea2f7c3d68f5d0bde18544b792291426226476384609133115c2798a7f1132283451490631431226632886430e1a115c53f8b3f11322f5c8318bb2967f2f6c86a8b4a9133115c53f8b651bfa2262509cbc3167e2f245094fb788ae29fc4068185092a190c32a84070afe13543a4925b1bea067c3d68ef9238e445c4b54bc996ca2f222bfc8431bea21ba24ac409080e15fc24a8faf846a124a7d4c96f244a3ea27d5c4090816181c07e84e89f5328ec9af8a968cd719ac51184fd17653e9e38c90f1240a1d5c42087e500d13d7632886430e1a115c53f8af915d22bfc57786ed1133160444c4ec79d8e159a0fac579150e063400c802713c2141c0fa8a7725460f8406b8a691df2030c30b8971117611dc1cb8a5d10aa1a44797d07b291a41ca0fac9e10af22a1c283818d0c1614ec2f5857b03ea1fec0e541f594d2163c0fa4dfd96761bb45a5466b89f619aa63cc3991ff12f7e2e58f97030a496a5c3c5d3072e456a5bfc5d10732456a5aac4f315c52d4e25792d495c7181420480210816009c86384e68a0331e427d85008af32d4c7978c5716a6061440692d90af22dfa4b5cb871791248621f8f5c8af3182c204840b081a2484304873909e22f7c17381b50b2a0bdc2b38ba50af22d52490cae31242102420586050e7213c46fe80df09e625aa571c92108120084205802715fe181439c84f117be0b9c07f8ae315b2133c2c2834d0f3e1edc8374b7f8b5a4e2420480210816009c5bf482f905e0faa7ccc2e727f53916722897096ff1ce4278863301fd1fee0c387fa96a7248456fc3e51be124867cc84090042102c01386050e7213c45ef892116fe2e0c17b85cf0ae23e9c07f8adf1bba17bc42882e70c1e2e4c5a9904b12e13e9e302873912422f7c5bf82f70ae22e0c2e78f990c6621441738b9316a60bd44b34f9989e637f6204840b0c0a37f27cbc5d30b9e2aca3fdc80d0ff53e568338eb49f171e8492c4f7b876e1c244154f71876e44127b1cd9123e614d27aec59505ed3cbe3028df49e5b49249e54ee987863ba2793c3b9034d3bc61d383009dd30e4c9a0935a9c8721b403d4e13873249ca6fac80b030a179492d4d2ba4be06525f3d1cf0a5e2ea60cf9106970f2ea45098b3f170e13f4811909897a7470c25d907286030b0c1a88300977f0f4419c4b9f94d22dee0638a42964f4a1c30b466b8a0e283220bc41724b60ddc41681850a5b28d40a08a8e8a532f240a08ab6882f202c406864b0caa105c29487d9202a1e745fd87c117b514a620b85290cd616241bc8037070e00ac00c84071f6614bc794814705fe14b42b8880b101a192c32a879d17ce2fec59387b70fb60d445c98b318786226a593c80b101a2fec1bc8037070e0bfc80a87c306a62dea335c80b16621e745d24417880e3ecc3358b27082e10fc5984417880e3ecc01b8f5900864b4420b4b3188123f2420380210032026c8ed4b27806e3d640158019059e0b84556c1471e5114a62038fb30a523fa2537c40b081a404480985c8943b1db406e45798ba215e45ce892d92e248bc788482589fa42522bccb9f0af2380a293c4fd0c2907d653781f5018627820fac019004e179406b85cb0056101c835852720f214bc82c81492186172c22b81f48a4f149c2038019004e179406b906b1de205f42e584570646209483b84af121225bc0fac1f50c222872293c4070032009c2f280d720d6172c22b85170a4e416449690d717a524b600c85ad0812103449685668c3f1634307445788ae3ba45564457955a187c3bc8457155a187c2fc81f10ece18c222bc2f708ad2ab630f8409080e2ab4285823509292b360a08acc955b187c32586430d9511062f0880b081610342204a4f8bc217ec429863092f313fc8384775830a178c6eb4627977a23ac598461f8812101c2bf850b092515fe17b8a6088af17842f18ba502822ab2220c1870881115622a8bb30dee2c9a22ac6ed0dde2c62228c9e7028228a2225d0af067d11062fe85c885ef006421f802101361104203840905ee112c228845485eb0bd44e444558c86101c20482f70c3e112a228c7752251112e6fa845108ce11748dc42f78882115422b877508960bda22bc407081244a2225c409080e112c221844f205d110622b844085ef102420382f688ab10fc3258409080e15fc22a8e432126410a22ac4090afe192c21f84550886116c84990368c4b0504559457f8afe101c2048e432086190c30fc64b087e1b2a2bfc40908aa110c81c84550a5314a453744618812103498d4455880e10fc321864b205a1024814844f0d9640ba225d02908b640da224ca2314521bbc4f944418812101c224902d206a110481e44498812101c224844d08b246da224c409080e46f422391d2843f17bc1e38e1283e745e430b41f18bf248fa0a0c1f30892112c204840b081a05045ae862d0c36188c2208fc51f9217220a0c44b0812101c0f88455028213cc3178f2d08863f120f8c44b0812101c10f84f30c5e07c42218fc888ab10242058407081a3cbc89286250c3a1722225c4090816101c2068d2b09e6112c89286270c3e087c0a085c88897101c316861b0c463ecc7d7925a8893101c204857f0896) (ReplayFast.packedGroup 6 0x3bbc311861b24b5032e06582b50055032e52e830105161c640658a6886031c6414583230056283439e89f7079a173c1268c7d0602102420385711dcd0c8e14585ed049a00ac38c8409081613f439e8b3b079a20f44ea89d713b223dc466888b04b63a4c30384e901be0c8c8b48b82864713f4145802b0e7a2cec38c85ed079a20f44eb88cd04b63a4c0e08719051617b427e802b0e7a2cec1e6883d13a222ec55993b105662c62180c94709fa140c5cc429f8bca0a660a381a6851700ac2bc8a96849b1db401541f58812103452a8a770c0605ac2b7414189e61c6463d40cb8b9e31ea034c3c90ccd00f68188141207500ae26a802b0cd629fa015c03d00d207d414c80cb00560a2c2f0852506ee4a32015c301005607d406585710e3229fc191824d16222a7c5c38ad0849b185c4b888bb049a0a7a1b9c3c128650c8e0658299007a01a40fa871911fa061453f8571101a07fc96c88fd0c86195420387ad242e2f9c24a8bc2860300f4034802b03ea0a6406585710e321824348832314fe0c046fa81ff0cb247ea180c7fb0b960c02191c29903ea032c220828a807b01a401581f50532032c2b88719108600f42e5862114fe15fc180c61712e222ec14f832306023cd45344323953e0e5c5cf8196849b185c4b888bb06023cd4126430195820c0424a429f95522c4479a8b82807b20342b887fb24b6061401e81ff10a629fc30b897b11160a7c5c78b110de22e0a14fc24d053e2be43788ad0853f0f045c39433153d09365598b8715d101a60fa80688283111482440698ca2190c388402b80d200ac0fa829901961c643288643028209343888ed4849b093401581ca849b093414c8719019607d4015806902820f54328864308121824348871128ee163c85f853b0aa6156419181bf288a44bc14f90ff23ae45d41ab869906e6464a126c29907aa01a438c80cb03ea00ac0a086df26fa16b44258a7f049a15c4203861712e225d445d88a7075627cc54f8b1917a6030c3a48659021a2c240748ad087570c049d88f3514190c0656086f1156505062b886430caa0a2c53f8f970f5a14a430b8971117648bc1808449075605043ce8eaf153d0c0632886430e1e485c3ce849517dd0a2e40685fb0c461944321870f24b607fc01e406980560a6442a8301053207d4015885b10aa190c32a87ad0ca21c3c53f8841019615c438c85290c2e25c445d806908920eac377828a87572cac4cd8ac680d301a430b8975110e1d5c3f687e507f6469a180cac102822fba145c141153d07fe22a8bef16561bc45dc402b80560c0414c402b85321dd40658595053220340c283d50756009c32881f50e92093c1c7865500560a2c0e086050eea032c321840900420064206848d09161fe4420858f0ade4a7c706832d03fe08e2180c1c115c507d6313852f0382032c14c86270eea20343028a7f030a496c32186551bea1eb40fa87490a5e0ed42b884090056008420687f91082163c2b7816f029a21cc30b8971245e0c045a58aff145203a40d64301a03e3c440cf835b060238a456c47f9830a203492d877514fe37d41ea857110961edc2c7853b0aa61564010864b25422a3c43986430caa1eb4204861712e6067c442879d0ff21ff48f3910922fe44e4345837290e7284c577452f8532189c3ba857f0a5e074414c877501961a4432cc3e1291d14be14c8ae30532189c3ba8a7f0afe101c8e180cb0ae2196432186550ff63af43d691ff10e6067c4b5852f220121ce3a482988c4f032c5ae94828bcf0efc1f645258bc2375a26ac299019618ac57186230ff51256826861685ef4e6c9cc42998ca2192c14c85f90e960bdc7d580cb0e3229fc2b8866b1f52185a14cc64b0ca21d2c17b840b08120a6217bc0cb0c56194432584d50e96032c38c849514fe13cc2b8861712de25c4912922f0a4a0bdc0e082a50c4d0bde14a82f70bda20f45608ab3158e0d6c7fc45258ae229fc30b896f244a37d454b85ed107a0d6c534857114fe185c4b888bb146a12be23b89e0892b29fc26a84f3019615c438c861712de25d44bd9225110e222c24a8df503a5125653f81f509e6226424a85ed107a1dfc1ad8b8f19022e0a24acbf5177a1186376875a845b08b48c041f597be202c62b40cb88ae032c0fa81d285ef05047cb84f3052a2ee42f686670c2a0d6c51490a512e107d6325865105ee118406581f5156d0c2e1d0830a83eb07d4065852c88c3032c22b8a7f1f2e125427986510c861954203846110e61c342f387ad0ff616047ae852b02fe17bc4b88975110e22540a08bef17723e9c1fe8fe7238e482c25785251159225622b8a7f092a13cc065852b12ea221c2c086430caa1eb4328870d080e2b045638ab30dda3e9a0fac45703ea29fa439c46108ae29fc06581f5146914ae2c0861688c3192c32882f785521d2a14acacd17f5032e24a84f308ae29fc38c846109aa37d462b80cb038228ec44a8a968197061424a846109aa0a5492d845714fe37d438c865118ae190c38684f3080e21ac44c8a5d07320bdc22a92091752473c2958bcf0bda032a17bc4610ca2192c151874a852b115c53f849508c213546fa871905ee1944325874b18ae190c38684f30812101c0138379071600dc439886b20123fa47d98fc91eb219a444c845504ea0a548678f7725fe3ca244ccb9318f62fea439cc570382)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x20c7fa81211fd21aa4408880f01de3b7c22e8fb30cea3992077c077010608dc7fa408380ee020c048c2311dbd020e2b68f3d00ee04847f480371eb200d402f84670122223c91e832902723ddc184942e80ef01dc7c880830a4a40543f485292025020e7c8880b101a3fd43f991b3015e404a03bc0ef044a3f244e180771fea19dc8d985551fd101de07781dd044a3f2410486ad01063e4401b8f5900ee3b7c01a8381070e19cc33a90131f664c1c46b89291e063fa40588e2b06790896077830f044a3fd2187cf91006e3d6403b8edf006a114c332830f1e7a23e4448908f088a07a2187c0ef066e46ca077c3091f2200dc7ac80771dbe00d41c0880d070e3ddc19d83390ada3f2486f88dd11c6423c95b93071f06404c7f484450ab207a48aa86651fe9020e7c880371eb201dc76f8035070220341c38083061203bc1878f77067205b40408fc921be237484793072026455422294751fe90c3e109808281df0e041c3833b00fe0cf2041cf9100ee3b7c408880f0b761704187808300fe3f2479e852b202a15bc18885431cb2085c8ed845301de19d47fa452b901e203435587da861f0c3c80a852b02723f22295c30f202a3ddc7c888110b8a16ec40684250d3214ac4718637260a09dc79e80791e3209fc80686a30e961db4274452b9eee1a6418790151f2200dc7ac80771dbe00d4407880d256e3e0c7f4852b20264c1c468923d0c6e4c1479e80790ab23c643f1827f0d464032295c80b101a02ba187cf7700b63e4401b8f5900ee3b7c01a830f221e23748479307202614ac0408fc90a5a447a295cf91006e3d6403b8edf006a3ddc02d910f11ba423c983901311c64adc1878f3d11f2022c2968fc9087214aa296d24123b514ae79e8f7700b600dc7ac803503ae0e2c2dd838100fa3c640df81051fae134480682a104fe2cd46d18e0102a2038443e4529901e202c33987ac8a4b203c406944a888b00dc7ac880b059e0b6c1a0c717202501de29282351fea01dc1a08fe908b64c2c7d9434180ee08d47fa82231eee14947c880371eb20e041c393511e524284468923d25023cf4857801500963ecc2228fc90682155c19d817480ef08d47fa82231eee14947c880371eb20de41c3801d002201dc0398fc91e7a11144bb8fb311ba490484782ff21422ab2292c5250a5208d47fa45299f2214a43fb8fe88a5300dc7ac8f91101e0de4405880d070e14a479482fd2142234491e92810fe63cf480991b30ab2476431e87d88a533e440239351215e01dc79e91ed1f9114961118f7689ab4264915825a895f141c84a445787aa43aa228c38306ea0bf2224c57b113510360eb866f00864b8a205c397225507fe3e092dc805725444a14019803200ac53f40199df20062010c913279500660108a5d03fe006451a44098a0e39e200cc409152e102c305801916aa2a3c5bf8a3a8817102430580210bca2a5c3fd81d0881341d45478df50c0e182c01081d0849b173484841ff8c16008494441f58a0e185a0f8c5fb108d03fe1cb8f38803329fc00c857901ba0084437886d0c1237d2010c01903e200840fa8a2f004e070422840278c120eaa010c1f113da07fc010802701fe00ac53f81f1141a173c126866b144607fc00c840908160a9427889f70c0a0f2c8ae8a2e83eb00ac53f85ed049a07fc5438a691b0625bc9128849054a292207fc2a501fd07c60f881c10892093400c86510c96190c204840b0caa07dc278860508ad07c601581cb005629fc0f881f50032102420581870c0e13c427380fd09e614b4405925b0b963be430b897111762a5c803889b15462cec1ad84ae83e300640f88609075614b20fac0190f6e103422481f5049a115a191c3d10645115e5438a97147650f452441f58f6e00648a58a970f8607d222ac5ed109107d600c87b722962a5c3e081f488930a940ff44418a0e105e1e6915c881b0f5499a44078bda149a1bbc61f1379093615981ff805629fc12684f303fe0dda1d5c8551ebd0dde00c84090816290c51a89e10ba64e7c30c88bb01be25c478384f086470d449ae41ff83fe179415a86510c860c8a0ffc02b14fe07fc62b824d09e624840e0837712e248bc2868b15174a24445ce41ff8c8619543d6802b14fe194438780190c96102c20381ff03820ff415481f710e6123c2c790f086ef185429585ef15dd0c8e38883fd26f90c062c6931e852b037c9d5428b888e4772126c6510c860ad4388824d003210241fe828b0ca2190c38881ff23f50a2e6d8937c849b00ac53f82b50cd507c601581ca81af220c40d40cb80c618e2015c019005607c200cc28b049a204c0658a7f0032178c22b86430caa18b43d680d68517032c53f861b08ad09361808a8e81af105c53740198602093400c8625177100ae315845680330c8c1808295019629fc22b802b0ca2190c00c8407004e188c30d80d705661c546f9925b16f6101c1458ef709663baa191c301052a032c53f845700560064013824d0c46186c06b89e705662b1c3288643080e1c5454f8df30dee031477b925a852b0a5452e4301819629fc22b861b0c4618b4015880b24b60ddc3b2928c852b0c041d5832305290eae39c802a8647032c53f844103910c0618089e1019629fc51a839708ae1c6453484f908ee298445c8589244a20dc53b4301819629fc5ae84568517115c31584571dda) (ReplayFast.packedGroup 6 0x1da027c0371e963e041bc8387009e4b3c17f8ff105b633d2027c0371e963e041bc838705fa4fac79040319da63ef403180371e963e8c11680ed1e42013c01b8f4b10162034018806780ae3f3a018c96521b200c2020c0010106088c01b8f4b1f023da48578015008e012c7908fa30082234491e90b3011e50d40488ff3221e01bc03387ef1f7a3c3c4d78fd8812314ec2b685591f7a3f6422190e4811f3da41c0838706120cec86f856d1f79020e01b8f4b00023e041bc8381070e3ccc04182cf05fe0bf49678fa3044619bc02183391ed201ac0f488d1247a443c4bb8ff302723ef2041c0371e9600047c0808305b23c84023823f0135020e00082231e663e041c0838706723da41868cf080b7202c40680578ef618bc1974001807e0dfc01f8037101a015c00086650cbe03bc0648f4e8003000401f822101e2020c02b805b011e01841848037012602444c489871316423c85992b707f604842708f54824300dc40681390fba14ec8728f43006a12a2048c68d10162034048409380ae00fc11080f10106000402d808f0d1a202c40680931312024604886bc8127048c0908057007e088407880830002016c047868d03b2024c4bf41238106297a090c7bd00b5029685d83e8812700fc11080f10106015c000805b011e0c5418c83451006202c40687c31d160fe4736839907d2244c48a922f012637ac15182b11c223a24121871d1d6e241a049c2410dce4fb4483408f861200dc4058f3f1eca3dbc0eb8665006a1d4c052868911c2002c03189891ec2423c09c81251ee609443de897f0d9a048202dc00100ae020c01f822101e200dc405880d00b63d447b783f90d1a0184179923d10ce261c3a688e080b7000402b8083007e00dc405880d0d12016c03082f3012648f4001898707f21d4c7ce88670ee23d3a02dc0570d1200040418221007e00dc4058f3f1eca00d43a988e11312262c84792b7024a023c12880a500b6017c79581231dca079c090c1211ed9048e1108f05010606d497c912c814b00dc79f80350d121d4c4708989211e0494128866503d20b3c4c592b71d9a3b944c693291e39024e34482f3247a261c405880d11c202463a68092800300641188057010600fc11080f1068a00dc4018ecf1d8a3b647618eb307f2076434687530cca23840e78989130e3b2c945908f247a436c0488ebf00fa048c05980a50276002c000806b03d20494760839b04a215b476e81a5040e09ec0dc8277225a0adc0b58771087a3b5c32692db1f1a014476441b99006203472e8e4d106a1c941f4897f12261e0c48341a58736002c0ec820306320aec0d2838d0e55069636786cd096d04ee01b8ec30d1a23844c4908f024601f44c3923d0cca05ec1798277061204e48968edd259206d47604123806e3b0c4058ebb0076079c0928ed704a204863b88712812309fc033817a80af08cc0488233007e020c7e782211ed203c47f780571fb200dc7a5803526963c3c090807d00f23ef49f98f3282430484406803f07f2202c433412184663f3c01f822101e23fbc01b8f4b1ed2020c01a934b1e1e0fe43b88fed224e0ac415581211de6041c25c82571875048689681c301b5020e01f823300ae020a078c80b101a0fe43b5886681df00dc33286611ea5020e0418fcf1fb2118c048c2311da5020e118812308ca119c7e6407784523f3c769844d1f7900fe01f80ef1fe900fe0908fe9037200fc7e481211fd2113c03b880d06523ddc078863d01061f74184832b0d020692041c03f1f92020c80681211fd2113c01b8f590d1601dc29d90e50462024401a8ede810700fc7e481211fd2203c2dd880d0b8204ec7bb89b1010504ee09d81b98fd6405209dc44f0d4603c2090c22500ee020c1948f77007e3f2434580371eb2199401a845301e218f4351900d039e3f5c048933127c5024601b8f591022202c4978933211e262c09288e104a21d343a7870f2011020e01f8fc903723b7c22980371eb200d480a868b0cca1ac420081d7101620340418f7704d60484184809121be069480488dd11b61f043dd908f0c763a2c3738124824300fc7e48453006e3d6401a868b0cca2034090821b0f8a04ec9f190b52161086e0d287c11cb904ee12886b104d6114c01b8f59006a1a2c332840103ae202c3e287bd27c624bc499908f12fe262c0f486e711c20b3c804874d1ff90486405880d1d161f0c72d4091901e202c33c87ac8107088403b403f8032020c80a80771022203c1c0838702423fa4048803f1fea1a7c4c886751e7a089c32d8f7706860c6c528403f806e3d6433280910106405409d8f3d043600fc78a8f288437234491e92c90fca3ddc80981dd040b19fc104403f806e3d6401f880f101607a410282cf2322404a09dc1211fd2155c2c8409182423fa4041901500ee3ecc0dc8edf012208cc7fa813b043a3cf209dc21b006e3d6433780431016224484781e90fca0b3c1a040919fae06e476f8091046e3bf4041901500ee08847bb869704663fd40488fb31022202c09d84b3201209c438a867904d504ee01b8f590cde010c405813b1d0649ec128874d0dde1c4c80442379fae3ecc08384b518e502467d9807701de3fd422f8090844b3b7c0dcc23100ed0486041901501de1fac7fa40ef846601da041c0831fea14940778077101e202c1a981b9202649a469840ef8032)) (q (ReplayFast.packedGroup 6 0xe5c0f081db0b862fdc5be8681077a102c0c589150f2a1e7c45d8b69249a04ac18283af165a3fdc51545c3872e07840ed83c30d0e03fc4898915244a22ec91791cb17b2062c92685c324c61e540958b5f060a0ebc5d580c716351a1e1a58b7916e21f0488a468186962df233fc7c314a119de42b86328ceb17ec9c6466b932e1cb2331c39921ba206232fc5d107320d3479689668cb74a1480d43f187e228fa313c6450cae0d4c3d74337830e189a0abc157066d196645c8f348cab160409d465187820ef456d464b8ba2184a321c8531d6918de3fe91e507dd189e40683e124c915562aa8a6a8c4b244c9148a371526096c52246238bca3c9a310c3eb23ca1ffa231c46314a10a7e00b8029053d186e3cf8b56896f053425b46118f862de22ddc83d0ea218522d9c79f0f3a2d622bfcb670f3e2faa2bcca250f3e27e22b6c3d3075a49922aaca4b026628c22a3c6530c8a077c0ed81610e1a09d2297c1dd003e00a40f0817127ba05d2296cf1316a22e34a408b808a572de4586907d16dd14a68688b948a4b2e049c08b3689c32c944758bae89b30fdc52c44c78352072225bc1dd03c22efa254c5f90a7912461e083c3160111b600b8025239a0362233cf9124c9119657d83dd1691118e525834714b111660c2880b07724992226c64d03ba195c0f08339067e0f6c3ec444590da4a32221c5f5065110f6585879f165110ae525879f1515107671383ee87f31f5426743f195061bbc54543e994620e360608a3e86eb1bfc1c6884d0b5a16e494683750db90e361b8837d251a16c436e429b80ee0a6a1c3c7d1044d0dfe39d829686f308342ae434f818a030c6b9434198fe30ec61e86ed187d0cde2bb88d8865f3b840d7432b900a175c456432987824d3474e431987820e5c91143158dee090a188d26f09d6053438c93ee861f3c44942931e85f722ac08742dd8296212a16dc5eb02750b6628f81630ad10a4e3e887cd007d09ee8e5922101fd09ae2f78e9c84870e6490983ec847f15cc28b8611129e14d211bc5fb10b60f54425422d872e34ac07f4229825643f2113c601108d08962859344843b142c527421b90a60ecc41642098bf61784425814b1099081e2ec81331ec508164a888c884071d0c39f803e83d300d403087e105e5075e03d8a1a8373425c94841a5a4fa4e7a0a5c6a3251a1b4c020413b8b9a184a007c1b1249a003c2e141398a2e17ac2a3412d8fbe38343ec405180a23904211867f1061006600c8e6882530064724412580320bea091c0191cf5048600c8128822b00646e541058032373207ac01926d103c600c8d8a81df0064a4340ed803251c206bc0190e6d032600c945a81270064a39409180322612047c01901e9022e00c924e810700649534077803244da039c01925c101be00c93be80cf00649db406380324ed202dc019240d015e00c9110809f006426340418032052a01fc0190cb500b600c802c80631de43654001809e010401886b1000200fc01b83790b760e042d9805b047218b41fe81d1037e01cc82e805680b70004018804f0d6200dc02d823880bf17442f680d680b701c4020803f06f216cc9a8805780be4c640d3404f807e0004020880b009e17142dd880d00ae016c3b584e680bf18b4972405b8c5a0cba027c387138615541c086ad1c560cf4210880b101a0aa4155886680830104018800100ee00c4000804f00820774104867f00bd013e027804103ba00c4000803f006e019c7a48fa100ee082402d889109b215b479888f900c5016e01b8f4900861994405928b211e3c8c08a81e900b619e47ee90ab0de21bdc0378fcc80cf0104018800100ce01de40785bb101a17044d884d880df1dec74340678062000403380370fee3d02033c041009e00c4000803f03ba08243fb865d1ef2010c033806f0ee21dec3b58f851efa3e1c259868924f501be02180670cba202c743834f1f0e1a243f8914124f63e244c48679211e3e1437b811480cf1d341a78f870e9e1fc47c286791f11018e1118ed0809f00040188041009e1e5402f404f80c6088c027406383ba119c229845f1fbe3eec1028fa0809f07747688edb089e116c76582051d91010601886b1000200dc11c8031007e00dc2e285bb0b66202c2e08087009e1dc43bd82b100de019c06f807126a2124442780411dc6000c7a784b918723a0c6f383f11b01010601f804f00ce0004018806f00e24d4424880770d1a1d3433288e11312423c01b838706f20bf4041802f03d2018c0204083806e0e1c1bc82fd1016107482a81e90e2e010203bcf5b0fee3d9a033c03f00ce013a037c77b238a012c98680678b761dec3b58e8c80c7202c38b405f8856198c7bf404f809e00fa02dcf7f05b63f7a018c031007e1ddc027c80b101a107a020c03700823d047a982dd1e35010679282db05c23c7a018c037000200fc0208239003200dc7a58ed3006a3e04408880f101620340ee80311e66017c02788f91122223c945908f2166015c9838fcf1fe2016c104865b1f7a1a1c874405b806e3d2c33f86791f464b6c7f6404f9da600c4405880d00c6013c7d1845900cd013e0ee82091f023ccc02f80371e9600d41c083870cfe3fc498388d7256e022c02d8fcf08c604147ec8f0f08da0a4c09640319f0200c42b689c30aae3fcc3f78fd880633e04031804f0061018e405880d00ae) (q (ReplayFast.packedGroup 6 0x17b40ff437590a20dd216cc60305b10dfe1ef837e83d719bc0f54037806e3d62129c25704a506661d08198813b09fc04e4313878a0c4a0c8c80b03211cde403889e87130e24918447186ba11c2137c18904dd1cae00d942c893b0efc9f443859e121272092c0d702490b1e1c282c68dbb0e4c48140ef87b603ba35ec3a31fa11a2e1d193d68d1303ec6de467f876e51f2049c3db012516d630082931095163630083ab875a0f5416ec85505ba0eaa2b6d0bd0b1a4072294c14d274109ee41786128413214c104427983be078440683d5071d08b64059498809301244ee416183c2076c40b8c670f2a176c17f861a829348ec9b340b7868e0aec05b414384f61af459b40498286202c02483b70292499415793f882930fcc1dd8049076e077c0ed827907ba0f64294856d045a058413a86df0292291454985ed1f4a2a0a0b0c27907ba15b40a4814310da37dc0b0456d856201220b0c8fd02c114a60a18b8b009a2d8c1c98b4316e60d1c1f38913057605245f487c31b9111b61c984ae829301241db8337028611b41ea814888db01241db833704f111662df84db0ac9012600b802501b2012214fc3950651052622c81ca8093202c3298645029201241fe83ad0ada0fcc93285b526fa1c443b982ad292e3ae2024c04904f3050c0e840498292194c0ee81db04f211641dc862307ba0adc024823907d20be414f43e9877217947ca404980921ddc47e42798286074a0c9c5d3243d05260a18087029204ac5328a7b0286173c27e83e90222229445388bb123225d40c9827903a611b454e4279828611641dd83f303a20f8451f943304f22e521f4c0c5147d052611880870286052431183e90a5204443448bad0cfe08b2344c4fd09fe2f8433fc2b503a514a61f48143114a22ec33f852916c62c2c9d88aa48cff2eb45578b170ba63ab2294c8a51176050c2268a9d03a62aec236c56d05522a6455085ef0f0911361ce8476829307840ed9356828717840a1845907720524236885d034e3ad447e81c30a520f5c3b294970ede1dcc33f8231089a1a2c318444d803e17dc95e844c8cff077400b802903b619fa294c1430772052442e85e1239a070c47e8eb508da069c0ee80170052076c2948675292e1d943b78773149e1a2c33fd2f5047114a632686570fb62a4c33f8a3f14ca031484541498292050c22c852907ba0f5c1ef855507de16ce48992250b651a1e2c48fb4837310bc0dc45b3952628dc33f8b968a53050c0e1852902920f940a183b908b21784a4b85b310a60f6c47e8555148a28dc07490c906b237dca3c45b3828611641dd852f95062a4c5229227146d14a60a483e5028611641dc85e1002e00a43218831056e09c40e181a70a5214bc0a34529802e00a40f081db05fe051a26cc2f906b105260a181c714b1050e3448149154e050c5c6868702c2178426c928d076e2c3c06090850de22e0226cc68902922a9c3438161028616cc1db82a30a52136459b81870d7b0f2c56e45b38ca6191438845298d12052455381430d0e058440592650776136636f86530c8a1c445c082a301862cdc294833715ba525c35e41498b66050e15a91cd02c2050c1f486890c8a005c0148657154e2d443d98149170a04cc3d0905a82871a240f081db0766050c26c82fc8d131a241f78915117629947078a308d7b03a482846898aaa0f9440581df03921a241d98a068d2f0f0c1df8b4c8d17005c00f809b08fa13aa344c34d14951a1e43081c9030e18bc429885d10160584532868724ca0edc4118689157a45dc54e468994b24d4c1e18a928d0f0724329864d0cae0eec1ee83d90e961f6c51880c326a62e543438b6b0f86421a294c5dd01864d4c2948b8c8d0f2e3459b8723172916ce32986451daa0abc388456d830e202c2b6452f86a60f8a146c50722b909ee59b89fd171a2b749138b94845b13f42838bae845303a493041a583ba0ea41fe83f31eee3dd4932418b83c2076c1d782fc81f3517c8a5400f801e28c40d28a8b045a03e40ee81e103b609ec29785c303160dc419d87d51525062e0ed818b161a3a7c5b7418b872e0ef41468229031509ee13d85558696294213dc1dd03c2076c2e1837128ba0cec3ea855504f503e654580f9146108b65458a3101f22a2c0d281551461069651881a501f22a2a0d2c345034a2a2c51b83c1164229aa0d2ca31068a2a2c2ef89dd034a28fc1d7822d066e2a4a2aac3bd078612440b58b7c84f7177c1cb83ed045234b20eacb3915ca03a45044155875e170a007ca311516177c13d800f066e05541a68a4b075e28fc0ea8a8312d227720eac675148a487c4ee4155951628c413d800f066e177c0aa842b075e28fc0d289dc82ab36ec45a400f8052007c0b8839703aa276c5398a37078217cc2d9855527962c8419782cf122624540a88155245222ec00745b3868a0d2c2268a508aab177c1cb8555139610ac40c4555872e222c9e58a3681f316cc2aa80f88d0307840ed935486f30d4c1bc42298f2a245411483028b8707840ed82ff1bd20bf2297c3c3072e177c297422d87860e5c0f081db0bbe062c963822c8a5f062c89f822c84f728c42e186570c9a1f640ee827b068a14bc19f427b95260f0c340827b17b11a0654983c3072e07840ed85df0d02062c11687950f3e04ac5af8305075e2c6c0d28a148d030f0c13d45c39462) (ReplayFast.packedGroup 6 0x36487d91b1228a41a48d582e104ae2c2a06cc1e108c621e451b40d58c8a194c38783f1201102760078aa7161e2e344fe8969172100e6154802980720abc01480d5013a00e402480d916d62df45bc8b3316ea42640c5891316e6489422a40d980920274014803901b221ac0eb816f02862a2c34b81e10ba20e6469683ed0f2a244c7a29225137a2d345b482591795050e014809d01b2012443581d702de0d141f78913122a48949178143073226f45f88ff9177505be04e8029172a07545c689fd166e0f342e8828c82872d245fb845517d50366024809d0052035401c818b02e2050a014c0d901aa027401c8049031600a406a8039055e2daa014c0490072027406a80d90316296400f802907ee0ff41fa81c504f206940b78f8f061a3cea0eac03900920abc5c8418b95160e0432883990316165c2eb8aeb141e0ca459e418b87320fb448a922f001e090c69686df0f2a1d5c0cd86810afe3fe430d40d9807203640c58337076a074a0c5c1d101b30abc01c40d580720abc06c80d503a5036601c82af0072075405886530c9a02740c283b503161d2c06a830904a201240ee81e110d63ddc80681d101b206d419c82330462189c0f340d981b209fc52241d581aa0fcc95740d58612027401c8251009207740ed80d507ee08c43138353046605c40e48185076a062c433842b22fe413c908915f0cca07520f3cedf1eee00dc7fa90130cc2075634681e8831720341ed926481ab012406a81c502e30e0452c40d583ba007c01481e101aa0f6c19c833b0faa05c206ac6450ca6027401c804901aa071c0a186970e1a1d5c0cd818b0a5e28944fa8a1f141215e41cc8c1f1039035604e80390092003c0a183f50a8d02c60c283b524c9027615880398092194c326864503ba195c05881f700720fdc1fe83f307ea03640ea8a2513de27a44fa8805074605fc1e580d504f2119c9328a2b1eee027413f89fb096e4fba06ac80513de005c0ed8025030a3d5c7c780d513c63bec2e1825313f1075601c83f507e60ff40248017004a07540f39265030a03544408efa83cf2c1c5a486530c8a0ad43879413168d075605886570c8a194c32681f700720ff41f983f501b201240748afb159e4e040ea40d99e2e3c6493240398162120c0248039144a27bc4fe89f52132245491788eb141100e605880490ca61934322865700722c3c59481e725ee0c5c5964039856e02c40248611071a00e406c8b36871b01240588def062e124431283ec862f012415b80b10073195c32286530c9a07dc00f87150071036606c8b9115f62fdc6f7844281b34e045c08bbb2702135457240b1862e10f405880d9030e005c01283fd07e60fd40e081c524ca035455d8a1b071a2c7a058c317016210f60c38049002e00945128b9116520ff41f983f50382499406a8ac3071b030477e40b1862e02c41c689fd0382278a1c6c0b1030e0e341fa81c104f22b2454e85ed0f0a0ad455e438d862e2962058c60b0162277430581870667005c012818d01aa074c1f983f524ca0e3477e4317862e10f419983e5056e01246f78b490c661a5c2928b4c862f01246f7843d06660f9415b83170c662a4a18bc3bf0a4a0c5c512452587da244c9128b45122a48bc6f187e720e910f60248a7b0703070c00743338c1602c602480b10c210c5e5da85cf04ab13f429040b187fa012454580b101b303644fe40b180920ff415b886905ce174453280b113ea0efc3b740b1a0fa28fa01cc6050e72143c42b803923ea426c058877c83cf2c1c26a8ace82c31e7c696403180920dc40188161066e28ac12a8b9482c30eec1b8804903ce058451289ef13fa27a44fa8a2b100a0e6411e83ed0eda05fc1ed891313f226cc4fd41e787be2a4a0b0c04902c2079c12acbf7165a41f45dd41e79bde0eec1f68915245e244c1c083db0a56079c5a48b2915f608f419480e90b4a0c4a0f3c1e7160e41f459c41e79bde06140f38b170bb61e0c21e941c83cf201483e823d03aa0c4c5724161972203662928b0e806329641dd80490c9a191400b81db004a37bc1f68913244a058415b825503860f6406c86110bda2d1441e83330d9200c43bb8555062e466c8a281e720d11846329864d0c8a195c50d8be516864bdc9c08bac8667191432987151bde0fb44899225106617b441e871910d21df427985210ba22a2a18bc5551f26184212ac161009237bc1dd83ed122a48bc4899229106607741f18255062e2b3c4758ae4862f489491485f5066606ba12aca251692096c57d4161809237bc1dd83ed1226489491488070ca619140ee81db05560f741eb870f02c22ca457d8b7902fe17d44a581af172e0c5c18d8907227609548b24161855601246f783bb07da2454917837109c205847fc86ef162d119e1fe83f307ea119a3c2c507229d1e0e00b81df003e07840ed80250762045417f83bb1b3d1de62b990908eeb0534a0a476d83c2076c17f85c30f2a278c0c28a0f0bae1db416283bb223a28aa3b7ca2513f215e41a68e128edb0e641f68915245e18a23abc1df03b60ed413a47538ba2090a199d26b172d0cb6199832d071d1d4637c82910acd1d3e37b89008dfb17f40e444b98ba21e7c4da896682eb0ee47354015802a00440ba41e7897219a40f389930df919be1cb90908b730d3413d44598b72116209cc5730271055e1e3815683ff)))) (q (q (ReplayFast.packedGroup 6 0x21742488a850a4a299a295c31b1519149627f84668a231bf43184207863612442b88589088e081c284c3c30a1229d2103c21b080a2a3454a8a6d14720f8409083b3149a1e841034509880a10042f887c1124e472a18dc31b0ae2124419b8a6c88cb1bb49078ff886370c6c223c42b088d0c6e24889df0636086c51c8a95030e203453686290f3a513c4e59147149a290444590990816119218dc21b0636138651c842b838628ca18dc4e109220f0c419821b063614242158a748a130f0c1998aec885710bc409849107ca10ac43382e302d629b4529834b16410b8e21785b7258249bc28e851f0ece0b8c064841901210c6e0be8805080a100c2f8831a89c3086c2ef85d7156a070c57644b78bbe0ffc202879d0a61124652d81c5088f086c51c442b8bfa18c42d786f9036a159a195c17d088d08764ff804f1459086e195821b043a10aa233c3ff0806383c2ee895e885710ac54a4465948e2394529445394820a8c523442b94ce086c285842b02fe201c2fa845313a2079c231c5d514d9114e1e791cb14e9111e20284030bba030c9b1443d82fe101420185ab119e06ba215c5f5079e0bdc06f81b1214e23343db89d728d2142c217841fa686514a199c79d1a590cae546832b14da20140bf84050806175c1998909137e18a2199c3c10bea17cc54a8a750c522c844e5834b1116294c1fc9099148d0cae10d8a6d14b6071c4ef8a33065617a42fa85f3152a29d420f842f0a1608946ee85530b5e1d42195c5d7100a05fc20284030656242446388b91d3a4e7c199441f90b62a521fac863038e28cc54289df0422299a1f8c51d02850eae0bf8405080616ac46788c30362040c0cb439181be48b21c6c5df0bb62ac21c0c6ed1e190cee3768510866f0ffc202879d0bae27143144333948e0a94520431b8b56222c3bf42f7885e0c4210dc17f0ae2162453a8a6d0be6055c529821b151a175c17b421b8be605fc2028401063615144ad895d0436274c2ec8a3307720c3480e8a9486371edc3e08a9510a6273a18bc79d0bae14c2186c3db02410bde1ff8405080620143ce8fff1219086e201840506562a342f0892307fe079c29888070f2a1e8454a821b14990b861d390e085bb14dc2cc853885371814a0c4293811e06fa146c1a9031a49fa13fc2c306a64d946bb802c814b0f0c403823d072a029213cc2792392111c8f1427988be114c8dd42579bbe3a62114c0c304523a72129c1a504134a1c22642038e12214447e41f78bb6101a0f3c403080a22b20f0c75d134e4d7a0efc34b069233ca0eec5e11061076e2e890651379075e1e1839920ea17441f587ef0fea40045a241d58c2e18542f685ef0b0236fa0d2c5cf080d0686062823d11121af20ced17b063644d20c8c91b12aa244c91283c30bda17442dd8752803f1bb400f418b8a0e4eb20bdc6790daa00fa007c00f05b905c600783aa82df003c2c64155801e16d20a5c00f0535050e0078202824b003c1494123801e052a090c00f04110416007812481eb003c09140f1801e0482077c00f01e903b6007819081b3003c07840d7801e03ba06ac00f01d9032600780d68163003c0644093801e024a048c00f0121023e007808e80ef003c03b4073801e01ca037c00f00dd019e007806680c7003c031405b801e016a04ec00f1301013e007804e8083003c020403f801e00fa016c00f0059022e99b882c81070e4c2904049879a45aa01cc2e70c6500de11e92788063031c9cb8f3480534e6417b91f708be4102012c1470c45007e2ed8242801f00a415580290092003c00f8a2517d600e41518b9104ee37bc0188afb08ca00dc5fb80fd004900de0ee81df0bda0f0c1f6891301fa489497982a0806337bc283915b0b9a2f12012c1dd03be0f7ca31401f801e00a40ee81df003e009401b8083006227f451589e907e60a9486089ef137e1ae2018c00f003e00940188083803e00a41548b8c806f003c00f860b0052061c4ee8037171a0ff415281c106662af201bc00f004a007c018c02905460aa45878b950bda1e12012c00f0c1600a40248025066e0fd448f4025803e00a401282a913f9009600f8025001e00a415182a9161e2b742f78784804b00a45c6802187fa377200fc00f0052007c15180210732174448a922f18ce009437789ef165a141c2904025922a48bc27040218efe2a4a00fc02907ca003c3058049123d005e37790ca801f00841fe800f009221ba007c0210092107c1fe80290092194c3268645101a0f7c00b80b1001e2a9c5c8801f011614240aa401f87fa0124058800f17222a9c525944f1709005e0248a8b00920ff404e880d03c2193401483df0c8a195c0c280830722077c012801f002e04140e18a3f150601241fe8a59146e1bbc1b98915245e10ac40b40218042377401440219526075c01482a3009200e401482770ca619140ee870f006208c41198021000200dc7bb90091dbe3fd421f866900c205ec3aa850b1fad00861a2809d0386008452c83d7077637bc2d983ec804302740e181850c8a193400b81df003e195c0f08025010604141c8802101aa2bec56e8af515aa124445040d583ba077c86083cf122626fca19852d172100860ee81df159e2c3c86080208063012401c809d0386061432286530e1e00a4326801703be007c32b81e103b6009401880d5010604140ce81a10f5e) (ReplayFast.packedGroup 6 0xf843ea8f00826f0da41b58137068a0d2c52987d507b60cdc9ae8a4c866f05ac51c4137866e174440984090756245448b891b245e22144aa8c670c2e1b7c2798b5b026e0fd439c82e70f6e1df435887fe87eb1ce484d914b05ce2b5a1d5c39907ca1804409912b07d60eec1d587d516ee3e645a743ab800a0e3642582970e7221ba1b5c5d1069a36ec4b34369800a29f20fac1f512e225ec917888b0d72426458e82a316810cee202840302fe17bc96a432b8a3e058c09e9156863717bc18d4327873244aa18dc17f0806101440285d1115a25c4325400b800a29f4519800b062f173453642378382296a005c00514fa1004202800b0a0a25744b98e028017001453e85eb0a7608dc546800514fa002c5364237900a001453e85eb080a100c18b8805000a29f420284030382184c96a8a5b12e20d8411b922f0fd2206218bca3902fe4b520bdc4050806184c0bd896f06c60d8448442378ba20e640bd421d8ba2196c4b3420787fe10142018fb11f5a4b520bdc405080609ec1b4836b25a905c6302817080a30ee42f280510c4601542a884230cf605d209dc1c113d503fe0028af309f610cc57b400b8b9a0ee42f2800507fe1014201813b0b1e25bc4b889230a6614c40958795034e05d47208f9f1f362422002c005038e10ac51980ff14da17640be8207000a002c1ff84050806201c2d58909118625346c885330a6204ac3ca8a75149a3bc40bd40ff81fe2a52103c0ff0016081c2fa85f317b9081e07f8005038a002c57885f1160503fe00281c701fd05ee403817d02f61f2c52941e790a6377207fc1c501fe28e20bdc4050802118a07fc04f151a002c53a880502fe08dc3db8207080a10042f98a5f1466177c0f3895b0afa1512015c1c115e1002e4ef8a67001629b2006c3ff0806030c2ee84be801705ec002800b0ae200ac2ea821d12a6071c00684b701fd00360068ac4843b05ec00283ff0806251425f80c3038e28ca015c5d5000a002c2b883ff080a100c76a86830dbe1e54015417b840e297c27c8a6681ff1764002800b0ae20ffc20285310f2a1a0c546400d87fe101418b400b801600160028a5a8017071c53385f70756002c10e80ff146608742ee800d0636277a006c5dd02fa0714202840302f628b45138a2113d6201c76a91cd0bea1b7c00689f082f717740e283ff080a100c06184bf129225144618477064e05ec57e85f517f105ee0e2804f0719002e0e283ab14ce081c519817d0bba0cec0bd800b17462b840278ed5174e1b7c40385f5065505ee1ff84050806289c0bd89eb1daa201c2fa86df1359002e2ee83ff0806030c25f894312760ffc20086bb00150eae2798a670bee081c24883f50bba277c27c8ba110c610cc31881c50bc213e45708ba3174e4cec2fa83cf074a0eaa1fac4d115550e362f08ed50c621b7c1c6880707ea0cac2878abe87eb17d42878af6871b0ffc2018acb17e617748e684bd22fa2cba07fc20701fe0e346cc8a20871b13e46cc8ba081ff013c07f8d9917da288455f831b87fe100c6cb421d90c20fd4546417b800a081c50589e5043a124419d8a2681ff0e3456285dd176d002e234858314d90016533817b150a002c002850f149e081c53680ff0635003606393628017002c006842b94da081c07fc58314bd00360bd8a8514da175454a8807000a05ec103840508060cdc07f8ba3001a2b840bf85f508ce242432c8aaa81ff2a5407f8337000a081c1ff842b15fa217475a8f4d238d10ae19b85d5000a119c54640ff81fe2a6c21589ea81ff175440383ff080a1004201817f0bea24244568913126e25344e88531172e1f943f4846901fe134627c89e488cf178c0bf820707fe1014201885d1d6a1e547a685311f3e253448485e90a7911961df83c115a5118e0f39372885713e42334005800a081c2c84005800a15c4103842b152a297c53689df09f20cdc2338a8d087a28ca229ca11066e289a21ec8570c8623f433c86ff024a426a215c17b15090c6e19b8a8c8017277c0058467085504de5e0833717d9001600289df0016119c270400d840e2e845d191cd1625002e10384f914bd00162fa817f0786201c2b8817b07fe10142018453063624240f3843d122625344e88b9714da14cc0c68571001a002c00285090a76057c3e1813721c60572229c4530bba175455a44538bea05fc4038405080624240f38913129a27445cb857107fe10145368a330a621fa407f431b840e0ffc2ea85db17822e6c5e3885d11fa3c2431591c309f228420bdc46307fe05ec4038403080a14942fa817f121224fc29584bd0de2079c4e8936708a505ee295831b151a14b4295846507fe1014200840302f62f3435d85d50b0611a449c8941124612f429886df0f2a05d20bdc3b91016178c0c2820707fe10043218853061a3d3447e91bb238613440f886a90f0e1f7c0bd8560805712f401585308a5b14ac18d8465040e2e9c5d182070772214c2f1928d0dbe0c345b683ff080614b425e85d5173514b64a4888b06960fba18dc3ff08060c6a295c207092111962328a328a4b1194270449189ee13fc50244658a4a277a19dc3ff08060cea090c3df0241111e1e0824286370e642ed84648437498c1a68dba840f142c22382070636086c29589eb15fa2b9c2f084910436119c27f8af710ba0892295c9df0bfa081c29585e10c62)) (q (ReplayFast.packedGroup 6 0x1a36a198cd08c4b0ac43124681834a34da33dc1d30c4a12446a8867386760742338c0d3005919a6359872f132a3cda25bc4b71b8d18963128d4a85af08ec06f871905ad189668e86251a9a30446688d370cb70e5428385cf018a1bc43348d830b46130c4a4888b11e2196a334c39512e225ec474888b0cb7195c1b394328cb3083486041678772202c50383530e8a0b0c12581670031195e06286f104bd189615186248ca71c2c381803e8ca3049c0e846258c4a352a322c35303da0b0c3228a068c4b18946a68c11097e339c69b8d510b9e105a312c62503a1189e64f93531a6d18966a581d30922189c1db8c111a9a193468e8cfb069a1892326c18706a607b41618e0d0c8b11446bb9439048e04f401646279a96189c6a6463b8d6e1bac3af46279a1a304468e834b0c4b3854204431986322e5a0fbd46b250e07da14fc5f5053d0c0627e830083c31aec0f0462187864d4a30dc10f0ebe002435d85988a4f09ac914896f0bde173c29344e187861382308c859271117dea11935f0f021a3c07281130a8e15e22f4c5d10c2a4a1447545c38b8603140618d6a8b8737b40608d888b7717bc446826a8b6b141ca0544918922353a2d9c8a3114a2c8c45d835f08ed12466088021092234dc2d98cb9078241f466885bb19ce007c2da457d8bea0f0400f85db0732090c69683ed0de61b94489922525ba4d7c34787810af916ee2d98cb90782176c1cc832909aa118c12185e91aa2327c36f86ed0bc6353439c88570a1e426c3be93d50c621edc35883db0ae234341a586208b6741f466885b319ce070c64f82110b6b0a9c6a645b388c6070c64f457d8e5a26642be42cb901e0b2a2d5c3c30782371a206c6df09390016002840c8b33001443b458d800a21fa2bfc00510e115f6002893c8af300144b14561800a25fa2aac0050c75151e002887c8a7b0f041df8da48a6f0e642ed86ed221a090c38c83bb109912460108c111a3a14dc1568d4d038e124464f45379a3a008429b8c1119ce071c64f8d370a7a51ac45c92290866096c6a84537804234746a68ce71822071c64f85df1a6e1bb427f85370a7b071465c453781860e2a297c7230a5b1bb427f89a90eb60d7c1ad92368a5708f435e4525a4c24ffa284c85727f514163ca881488cf18bc31591c6871703a408688a3114a48a44a090191d3900866a58467004230446a78d1d071635342848ce7054e1412284c38b1a9a0efc84c891b12aa14246a881f71a6d14262e883e11f32058467d438b8716339c151850599a241f469b438b877e1d4c3768d3687130f64959838901b217141c5946c85af0b5c8a544e1877e38921c4c0d90712136e253946c89a3031424e446788ce352a248c969054a3342233cd4f00421244233412d9ada04b2248cc110382327c2198d4d12d20abc66844679aa2353c01084670bda0e9419b8d4088cf070464f4405873e3202010c1d11a96101423380211aa1119e2338c111a9e32e46738b651a99119e20284331aa110166a58467182212441528404897f141c6a64405880a174425b8ce7287a353225bcda50882370a248c2b308cf352c15a85ed1822353c66887851a9910166e28e23287a3aaa200c3550de2031c79a836726e251521d4c3a91c1a0d4403b81fb26210fae1e1922310910da642a8126867721440934337a03e4a1432a4317922625bc4df83eb0c961fd46f1420790b637720fac9d701be23349ff419185860d4c43c400d83221dfa005ce451b050016006800b031a00140e940ff87b61f541c6400d862e0da4005800d151a0cdc4ef8a6d03ea141c30b894f096d0036200831706d2002c07f861714ce25c44ef8941001903fe103833b01fe2b9a19dc369067613f427d8d6114410cee1b490611416141c5d8420780160da42e98207062e0cec4028a8c88030cdc54a4207840e06a419b800b031a0014202420786d217bc00585d3000a100418b833b040e3f9c7e3846f0b290c5e18b8368880b073442a8a94880715c41bc433780160da42e9840508064ef44b889d1203626f453a8a5308ce0f3c1e68a39066e24ac523446780160da42e984050806201c0be85ed25aa161452f93bd12e2406c53a861509e615c44e8836a88cb14743c943758e620dd21bfc7d506fd118e1df935288a71f9c40c438d8c0a0e32215d22506d5107e28f809087ff180c03781be87eb01bc058400b800a002c53e43ab81f211ca1bcd3a91f710dae217883d10761c643db841e82472104091431b8ce619c40ba400b80160c5e2c08a6c83eb2a542198a848017002c1b48a3303ea070451c8807062e0cea0faca5b00160f0c1b485ed100e1014201831725aa0d84848417188724e8209dc8af0add002e0028a7d062e002a015c735070d002e0058a3300562a3409d8a330bca05c40b78a9482e305c452d417b89b615ba0b8c13b146605c454a81f502f617bc4ef840906d60c6c57b436b824e214454241f5868a0d2c52987d507b60eac1bc935d14721194612417182e22a540bd85ef146607d418d8af7081227aa18dc85121363ad43db82378f2a18da0faca33024e2144542840913bd05c61a68a4c8277002c53a41378bca05c2015c005026e2f4409d8b89063600aa09dca1717ba00145e8831b15e20f840fa836b17aa3e645b04137952a0da418d8813026e04ec22989fe826f04dc11b8a388757) (q (ReplayFast.packedGroup 6 0x19d448242d98c1614bc495860306b223bc16c85690ad6147421c84210f6607bc18d81fd05a208e2340c16b035206340f9927e860305a40b183008cf71dcc28942c9830a147c164813b033e4dfa331c6a5091d16ae048851f115e16da290c50309fa3a1214cc5af0a3e0a62262ceff008e126222ace1f0c5238ba149c3dd052509e630b88ab022100f613c803c864b410419290e682e33a6c0b8434782d2058c02b83468877180c1da84f128b2129c0d3840781a601ba1b5c5031cbd0d1e0b183b500de051c06881a70b6243e20a0c5ed028216ac4b79225107a0dac41d41418d1a164c0a0909685a3034c12ac0470c45092621d82170d5d07be0a3802d01a2188a0bcc24904e905c630581d102f205c4168890501be05ac2d58971245e25bc912892b068e115415884c512ce39f20b8c1790b3e182c0e8860b0a5e180c33a890511de05c428f8163080e0b620b8c60b0a5e19d448288ef06b2135c3248663101606143c581710022034c0f782b12542188c436874b0cf505c60a381710c461c640688c7d07760ffa0bcc60b03a21a04434825502f2241212ac2550a4105e62f681b5056205e43db8b4513ae25540d286150a0e34ea0bcc7170d5215c42b5842f09a605e48ff87e724011aa61e185ed21220e4c290469789d60de696983788d03182c29785e51016074430181850d02147c0b185c90d1a4b4c26e82d9120a23ba346c5b70ade15c43db8b308d03182c0e8852f09ae1924151868109e619d415885010e964f6233ac52f09ae19242f283b50cea0ac443680408d03182c29784d70c92202c2f6818518f6185438c896f244a2d143db8675120a0d643c581710022034c0f782b12542188c436867b808e23f411c870b0d96209c2178e7282e3051c31180d1005a01bc0b846758a5e17944058603030a06d4158886d11fa1c2c3d9851d0275009600980248cc709141ee81850a5e198c116878b02c624aa338c0d10ce1198e1da8185048a0f5c16582a710da3ad447e86058e161eca2e1c5811a9114f62e6853c880f4b4c2b7436b8f6e1c649d041f583ea0daa1a3c7411c1637ec70484071c0d07ce69f8d491a2a340c27e8581068e0e4c0f9452f9d6a05d4384886c85a3182c43483590e2e0b42290ccf70a5e3402270c3990a4109563a084e104aa34d2270c2551a7a13846844255872609522dac8af282916ae0d28d188b2317342e78db68a7b173c748452f87320952203cf11250a101a270c3470f4e198a26dc50d06d50c3e0488169060301bc02b84da85a30c0472a82d11c790c062f683011c9e39447188e5309fa0c3a180c5ed05a226f471a83011c6d0b4673a82d0898b38d471c8e3b0a5e37ea25fc7c3137a31544e889d3245e22143fe858118d6378c64244b78bda0bac62f8c4318c231742c0845509f6187a171c50d05c511d615780c886cb182c00781ca830317b46a8415980ee11d200ec01d0022051a007c0c9056a003a08fc3fd0191003e06482a901920fcc00740238046047c97e400f9822056424880c90bca003c0e384c506ca12dc7538181097d12de6dc85cf096d13167548ea51c4250f46e044bf8d0218542e78e9486cb16d425f8ea4865f17940c283ad10160ff49be8eb50cf21c0c133882701160bbc3d9418192de48a41358ce6801f0eb4302800e82b30704064c3650392060419784910b5647341b28d1d01920aac69b853d09c233446298c9e8193060419783650b56304424891cd1a3a061c2fc85e110ba143c31885c310160ecc416928d0b221eac3d486df00ce0324218946709ce03ec0dd80fd01ee056424f811501321afc2078d3709c219ec33a85d5098a252446188f11c1e4e546ba467ba6a635aa33acd8f0062386a2d5c491065e0d946b081c886cb34740c0832f0922473442e8eb511fa1c1437f85f90a1e1784318867b0cea070c608853d0b563ad43ca88fd0e0a1b7c0c287b30f12127c69b8d5119a2350465c8cfb018a201c4dd85d502fe17d448a8365115a25049c9467b80a2189c2c846758386143c42e85f911fa1bfc3828eb50772473433a8739213603b435486ab0f0e1a7427591f526de1ec40388623254a4cb411c46278f52018c06486bf28ce10c495a807109ce188c312c4a701dd14f61a68cfa865f304424881811a3a14f419786270c4a37746a846278786189a197c3b90242070c2d58d51197217d433d8cfb07260d340af922d065e25f448980df029a1c649128b970f6e1f0c9548d0c8cf70614405867b122648945cb87c30322343233dc68d07de23941a58d0c8c37392c8de453d9a9a34dc6088d1d0922060433d86b70a7a0f0c34b453d9822347435e853d26a6365468e853d182213fc24881810bc20adc9a983b700b62ae46ba8d5f251a35f407486df0c351af668e84910302178460882b70cfe13849a98d948d6f214c2708697a6a6327a33dcc1103021a5c24881811a3a304433d8d510bc213fc1dc928d0dbe20b43ca8127061a1adc29e8ce714e23434074861b869610741f78597122624641c59229114e221c05c80bf0356053c30d46b78bf236bc1a583ef1232221c23c875b1b661c6411288470ae21edc31b467b982219ec34bc697287a339a34bc1c3197119ee248862590a6354215ec2710c4506063128d4a814b060415e80a4881b031420688fc8c4b189468e867b18221a041e1897b1116) (ReplayFast.packedGroup 6 0x182c1f08103011e07ec0ef838d0faa09fe1a68cf083f7023c081800708120ac40fd42378f3e1e7467c41fb87c2182c1c687d506b221bc06e91a10ab251148cd815589fa34ea047c103000e0f84300860b02e2023c7cc886f0696344c68885371a11023e00383e10c160e343e68f9910de03740a181fb065605540818171081234441de87b70546508404786df1f263562047c237011d05c61da864c8207001c1f0860b020605c41c687d503d608be0ef8d0483d70a8c1f0838d0faa50841ac8717106614ec0f5919d22ce21bc420859525a61d3403791ad087e462c8d386cd0d26267487241eb8aa60d648d841719cea38ec3ce8e368207001c1f0860b1f3221bc06e87190206185c4ba88871a4634642308d2082ab034406983f48207141c27e8e6e811f0ed413a8fdb048e4c44118868901dd01be1f087010e0e04940aa87632295001e0378007183101be00380af0c160744047800705d624944bd888b1662182c03781030f8619d40af8c4e8207023c00382eb1662182c037832b0f86301c48283d9012203ec0698170811f001c604407d836a0b8a037c06f000e182c731807d120a074203ec0af183217b4309897b11164ecc62c81d718c501be3058869000e02bc047859502f2001c73180df015e040c305808f0b2a06d4037807d065619c41178013027e07aa117ce6301be02bc0488102811f10bc037c06f000e0ed4047822e82073a84309896f12e248a4917809d0b3a4ffc638409d985e30a43148c3280df040c04e806f000e08ba130c06d03a108be3058869015e05e204ec06f076a023e047809c83b718f434e84230931023e06980df0c16001c17580af045e07442b5832b011e09fa057c581181d027630581d10c0606d419585670b5e069c09f809080df037c30580070ae20bac04e80d3045e01bc0cd81d105d6180c057841f0add02be60c85710f6e15340ed8b31011e454c057422f800e05340368261185230cc83a8c3480df182c04e80d300dd027600382eb076a182c04e81a703a216bc2d681b518321a34604409d8c16074404e892b0c1607440dd8603013a08bc00382eb0ae20ed40ed87b70ade16fc28e851f05323bfc02380530526143435f8ef50d8a0412149c2eb03b61edc14982210dbe1a94a2884f30c2e25c491782d918ce305a16ccc7118da31bc6288c690bda1012110c27507060d0c110833c8527306425b81df097d08be00382eb0ae20ed4305822f034e07442d785ad036a15bc151827f8f6e076a117c13d027e182c04881d0842f0b0c1a141db98322cc48038c4482f31c5c62a920a8207182c2ca40af98e231bc62c81db18a102760da81d080df07441958090800f182c0e880070656180c1da806f013a066c06880d3052600b404880b1087224141bd80af0a5e1ea40bc81ed020505e62ca93bb0ace27342c940af920a10e40f6830502f202bc9dd4179920a10e43018305015e4e842b780970a3a425c34487ad0a1a18fc353414185861f5c094410385fa025c1108084813b01bc30581d1000e0cac30183b50282188c0d387410b5e0a8c10b80df0376024407b81f903d615c42ca92d3020615bc6d886a302f21ccc1178383060a027402c808704fe13f469f856f0f6e1a348038e0684ff0bec30b422f876a06146b6936d020907ae1da81a70b5e0cac30185670ad210dc13f946103d5085e30182a3076a069c2d78623120a06fc1bd837d269e07ac2ca92d30df251642b7850d0d4a02bc7ed41eb876a069c2d786230ace15a421c80af01e207e4182414180de182c0e880070656180c1da813f03d6165404892d301620dec1be83bb269e03bc10b874110d2050469f84fd05b21234286868903da09d411782211e890b6687390730202025c8204217865604fc048934f01de0ed429792a50f5209d43298097042e1a220f9c79d0a6907ae30581d1000e0cac09f80910c160744301806f000e24140df837d269e03bc21c856b0ace164c28e89cc819f3d341c2406f8c160744003832b076a06d403680cf0aae16540f981a70b6201bc0fc86f9020712342408058819f0a8c003860b03a20cac0da806d076a0c1c0d385b100de07e40178169036e05c443482cf031a094416c85c320f643b48ac809f020604048f890470096471c0f588d5113a033c25d92090ee6198a16cc3b50c1607440368307034e16c4003832b02d206dc0da81710e8205ac16c859f045a31f438c82b1091d0b66003860b03a20cac0da806d076a0c1c0d385b100de07e40b481b702e21d041e182d9085e10dc180838308a20c147a6823100b10c061da81851ada0c02183c60b000e07440f9c1b503e505e63a586a502f10c060fc83b504ea19ec03986a50b150b661da806d034e16c4301843b09d21c642798666845b0f346ff406f82d201bc02b90f883e704fc1804171830a188c09f852f00ae0bbc116406d81a2101a003c1710c1607440d4818d0d0224ac003806d24fe35746818d4919de0d341df8b2080db4b4c0e8860300a214bc036856f0cea23ba036c52f0c9217944058595030a16fc28e851f0f66194c18d88fd10da14342a58ef505a20242003c1710c1607442e18681125606a40c682d924fe21a40f98309000e148430b897112f648bc445845521323572003d135035214ec21f842f23c201b42138931060e001a16cc1710c16074434082d90ceb))))) (q (q (q (ReplayFast.packedGroup 6 0x10bc3bb8717043236d462a802e84331c5c1ac8219226106de0aa82b70ef61dac30592bf09d6088421b85ff03a607440db83e110d20fa485492d30ad108860aa82b70ed61dec27584370bfe13b425293850ee2182c11082e701ea21a2110c1550bfe0adc3b5877b09da1294253824f0c1607442ff876b0ef613b42e384eb000206fc0e981630ac60a6c43483e907724de210cc60b09fa140c1b5884504ae38fc73f82591cad07f638c93d883f716542ff92d30a1a47d4000945327b236c403c85bf027507e663e935f079a309a037c18900de0f3c1e58c4c80e7182c2ca807283df0fcc47e832f057901be03781899862309c20b8c34828f10bc95d842f0bfe4f640c49097028d07ae64484fb1905077e2e285c70b624a34133808b0ca506b6369869b0ec21d2a050d1c323ee02848ee41a78ad615949568298834716046d685bb19c9067e3009052833743dc9678830831310bc37c4085886a084c042404b8926126c02582de82f306d40e54155855e001a0a3c6d90e95050e3d88e61028d04fe2e08791071d00062e29453000104762e8810b8b9e385a02bc16500ae0cb2082d47f1209035606a8eb511fa0e1c3818062805300a482091c30d961a7c14541038c024e2207ccc2308163192066c5811a69032e2c28d848163405c2c082f4813f18041bf409d8ef62872047c3b70b5e14744168605251902362b8842f1b5a170c2f783c103ea0c42039c60b020501b60c49400800f001c6f84053819a303a017c07d06b24672003c60b03a200bc003942700da02bc101860b07c23e6403e808e805f182c0e880070c1600bc039808d0fa21f343ea87b708e603ec03680af00a619c4195809c80a701cc3058007005e02343e887cd0faa1edc23980f701f601b4057805301e2027603e809d0ca605d43ca863718110276003860b005e01cc04687d500fa01b4057808f98aa07aa029c0070c1600bc039808d0faa11cc07d82a3224615343e680f70c0220340c2808f033e03bc02380530b920d6426f84a502aa242a047c60b0b2a188c43780dd028607f40fd408da5a611cc07d83e10c02452c1c6856f288a1cfc3a1805101aa147428f803f03be07ba039c02f000e11cc07d806d015e20341d58073011a16dc28f8670811b001c1d587d508e601b440683b5030a182c03985b70b5e147c2d581a7016204fc21f809c80e706142ad842f115e1794085402f800e0234017855900e6509c04f40738c160744003802f0ab2182c2ca92d3011a047403680af101a06141f0816b011e452c1c6813f008e015438c85e500fa153c26584970d6201cc400879502ea1b7c06583ef18d61e8462840cb9232221c3ac8c1480e74a544dc402f805e10bc21f808d023a01b405780070c1601cc3ea81d1016309441f0808f027e011c029805506b201f48a191832312032c8124073805e023408e80070c160744948851d085e0f84047914b071a04fc0a1831b098900be046806d015e001c305802f284e3c5404f87cd0fa2041403981d1040604741f0808f0c663e6402987170eee1a1204fc7392296426c94e82e7003900be82e811d0c1607441f082a302d6023ca10809f005e04fc02a856306b201f48b191832312409434c93c6813f182c1f0914b02d60e3406a809d86b201f42898501231d0236003860b0162179404e842f013e21bc04685592215027e39c850d1b610236003860b016216bc04e92910faa10bc21f85e500da02bc0c6825110de247c8f08179066a22c40d18291065645ec1f0808f20f643b4846802f013e0234497409d8c1602c42f285b100da0bac057814d000e18042ca80f90ac6042c39c84f11b62037c27981ad0c2e25c491781b50139042e305886f0207144c28091f081f3182c05885e5000e4ae41c640b1876a09840d3406f8bde11fa036c60b03a201bc0588103000e1794300880d030a042c2b882a301f211cc482806d068e0d64a10862305a2014c0aa82392296116418d83f10b9103e615185e5101a06140da85ab01a60b4431181f900a60d64a1080f902ab049418d82388217001c03782030216048e2838154821702c403785e5000e20340c2810b08e62414036834700fa0d6416888d30a9e15648a584cb0431042e30b8975114e01bc02880070162040c2f28601101a061430580df01f606d409180b301a6066c338810b0b56147c4c180870276133477a831b0249048e00380b100de048c0fcc623036a0f842f28601101a0ed40c290530faa0b243a1813b011e147402986530441048e00381b50c2e25cc02883e102061794300880d076a0614305807d06b2048c8a5813b0e86511428e8299007e463c0efc2d106363bd2091c8850f6e1f343e8865302ea1e543fe41038e06135c0ba40b18c1602c40e840d58bca0ed406a874302ea194c0918464816301bc00383e10656014404780d303f204fc1688058811f0c3c058407d820608ba037c60b03a209fc047859f03be001c0379427020501be149800703be01bc1f0827f0e2e023c3a685711066182c12882a30e72509c1c6942106b21f343e881050cba1dec80282d900fa139216cd197232646548b086cd0d261ca44cb84ef046e1bea149c1df0c66001a13fc1df000e182c01c81d083bf023c2cf80070c1621bc30081de83f7026420c805883bf16046a38d350a6e3512081c1df04fd023e30581d1000e) (ReplayFast.packedGroup 6 0x9f43c582ed00b1095621792910ad606d42c9422d98423cd461e4227830e10bc2ff81eba7b2514c6d885bf036a04ea04ac0230b86008c0f5829d02aa10bc2ff85cf0c2e0b7c60c822d1c5a376c11386f1018a23f475a809504a908b62e785bb04590b7e01181eb0c2e25d4453829d02aa00040e081a11832036c839907b091641fc1e983f7021a41a406f87ed2566156484541eb89fa07aa16cc6f1018a0b6424a422d92ea221c61a8dcf1b4208b437880c505b31c6412a429d87fa0002113ce2d1b56376c6bc85ef001501b60368c1c83bf077c06180c51ac5077e9f38c1c83430d3c61180c71881035e2c282d88047008c000816f0bca4a6a011c00102de1794300885507aa212c7af843302aa02341648022811b02342c08ce4811b160464e8d450616333a011c15501b61c6430b8975110e3cbc87a822d191e030c6004001844e035c000829d011a008c2798d3d1a7e30341cc85ed20ea0c5c2b8800788561392000c08d044e035c0008cb50bde34f41cc83371a69000606b8ce3011a1d0469e8227000e06840008d3a83370edc0ef405580aa066a16dc5210a29021604b808485a30ed4322409b8bd6026a14dc57305b508fe1e882e0839f055423a409b8b9a08fa046c08d01ae008c69385031819023606b8227004613cc30581cf196a06e404d8d3f1d2e02320e7c22701ae338c0e78d611a7e05546668261123625548b88d34837334ec2838c0c828f4f640a386a30371035e2e7802309f613f427a822709e60b4460a80d719c232cc2f7829b1a620e6419b8d28853732cc305809b1a660a6c16cc5811a51035e011822709fa035c01184f3044e13f427d85cf05a23054305809b17fe3064046c3c3011907f65908d44811b02340fe42d1804613f411382d101af055460b8c0101ae300a168c2d10b9e008c27e822705b217b41e1815518020e54057909085b3358460c42d180460b2627d84fd182909ee2e8827a857b21441ba82bc84f70e6413d42bd876609fc03185af10561c1403381250f250a761df83c31c310a462f789d1118e25c45cb935f28464ffc30987b70e32053406f840281ff0f3c14840018c1603fc0008632839b073468c429b879a182c8038c7d279e38a438c80df029a1edc34b429991fa1bfc38285e51ee23ad42ff80510c4d0a4621785ff245248940d881af01be05349ec90970e3220fc2b741fda79e31f406f81fc844f089c68c427f8766018c41642278046073627e8c08827f1bb463340ed8caa34d206bc3bf0521026e39c837510a21804113809b11bd008e011848281370e1c1b880ed0399008e011809b02aa04fc08e8ced01ae0a4c13f8e1920fa376a149cc37188e0a4c62640d782aa180c14d80d7027f055404d8299027e0a7484c8219122a336469f88e90a550a7610c8c18827f0554301813f053724148299427053904fe14c809b077e05540118001027e18cc1a087528533055404d80230e82305c66b8d3d027e166c32d8d5d284e35620d0c3bf20be1d4c3768ccc8137026c66f41058bd223ac37b85a31125026e011809a814f346469185e91991026e0aa809b120a037c68c8d2318120684664409b827e3022011c0230532055404d80a681af04fc60140a7814e008c677409b98ea09fa044c3bf194e34fc6298cd88047055405382991016061c30580d701360f6448281d301ee03ec011829b01123a6c2f6861512f6222c13080831989026e0aa813f05d617b41df809a81af0554053829919b2098469f8919114e041460c40a787c2202c30181870c16055406b40898772202c50380470112029c47e429b901621b447e8eb50cf21c4432786d708290a6600382991a32349466485cf0bda18544ba88a71812041609f80c502090a6614c8cde81af37c41dc8127000205ac82987d5120a0eaca22873f015601440118ef505960c6c06b42999ac2180c68c8d21000e332418586f1192e049c00090530e32167c24a42938bda17a2148c6f70ea50a2e6488ced070233aa13fc59b198509861df943284b3330c79a8c9084af0ecc3d5882a845b1bc43ad4221872a27020dbc5ed06ed04fe1108257027e08b42e788750f86341209fc15500020884664860b1a4a06dc09f42578442346212ac971274625d2110c1550442381412a94331236255430b85c30b36069474b425599b233340d2896f244a08de4de8cc68443073c000860b224108662e884e0839f055415b41b78ca2074a09fcd1919be4e04691409ba12a0e54600407186963372036cf35186d01ae60b8c191802138c6064045808a3d1a023c0ef0c45008e2f283b9030e17fc02292b50122188c03684a5004501160228254805f17fc84140018bfe055430582b70ee21dac3bd81b700020b9c0448869256a08ac0388231005e486c6d884e701ea129c0e98eb10c4500be21784370136011c181845125ce018a000c5ff02aa0adc3bd876b005e139c2e385bf036e36c41ac807d00021ddc3b8874d0c16074c0e8829101f604ec891806b10a223bc1f4406b8f6e4b042b885ff243614ec30588691066049432e806b0e2e04fc62a91a322ce46b40e7918a827f13f409f8e71097238d209fc637046e34f2035d19322c2465488991870d9a1a4c0358e32805f06dc26e8155056e17fc30593f903a607440dd802f10a20fa41dc8c2d09ae454409f402f8c16055415b877b25a6)) (q (ReplayFast.packedGroup 6 0x182c05380cb02aa2ffc654810303d632fa081ccbd018a13ec08240a7800201bc66085ed02aa2ffc65480a700de05546548cbd0de22ffc06284fd0bda173c305861512e225d44a088a7110e0752053c4fd275a32340c280c50b9e07d465f885f0bca3ad447e86150dbe25c44a084c30982127c2ff873d0f1232dc0338411086e32cc286945080df182c0e880a7036e182c0f585cf059217bc30a8975110e229c4b8922f128223a40aa800100de01641fc81030bd2305c5448d13018a087c0a9814f04ba130c260811108f212840218598820717bc30a8971245e055466b90b90f3a333a053c001036e0f7c2f780cb013e040c4288155014e073427e8c171f32197c60240a78b9e1854053897b1116077c2f483952256344a0efccd7064e331a0dbc1f90bde173c3058155059218540db897112ea356c60c8cd91282229c44381de836f182c0fc85cf0bde18544b7808d811a06da0fcc48303ef0ab400041f589fa17a20f5c05f0395077e06286f103ab130c086875b093e037c38c848e836f48945cb87b726be1c6491493ff01be508c0a68379044d0236046851283474c0431141798bca23f4323827e82df0e546fc40d7877a50ca066c8510205032e3008610815f13ec27e8c48812b3cd40639406804705f4460939e8003008c0008ce280bf17940b7400180463a5c00040078ba6172c6c9816f1b1900060aa80230002303466680071a76141c2dd8cb500be01ce283939f117625c40668616800f008c0aa8c0d000210cc69f80cd199a0f340038c9b11ea070465a40078bda4e7c9d793ad117215c4279800680d7141c17a86b880bf070464d40238002173c011806b09e613ec27e80af04a2017c2808c871892025474f89bf13923084914895500e60704618405f815e01ac27e84f30046173c000805f18963a7c4758433183a48bc62682910382309a02fc0af04a201ac27e84f30046173c000805f0866322c06b82db1d3e26fc4e48c232452255403981c11869017e057806b09fa008c1e68c170bda0e8c47586f7137e017c912857109b636d2039c5ef079606c40d7861301be053403940af80d613f4057406b804601ac0bc80cb018a041467641898e32130c24f848e820b173c08240cb82f201ac01180010196312a0bcc06b02aa330a035c001004601ac0bc81890346173c2dd81c103a9068e000802300d605e40c493811ab20c2c652418982f2055466b85cf0b7606240e08ca8834316046674189991e084466a4179815e305c065ce9f0bd217bc5ff81c117f902be0aa8c00812b321c4758c3c80db251480c406b80d6000403c806b02aa008c2e78001106617b430a896f12e248bc03680950bd233b204ad225137a376404a8dd527060f446e98351058621ec0e08d9c812b358c0fb8dd880db0a4c625406b82aa008c0008433012a05e403580af0196208428681c100d9032e2e785ed079a069443a896f12e225d43db92251176229c26d81c1034208dc9cf9381019501ae0bc80010866008c03541798b9e05e40d180ae82f3000421981550046173c0bc85bb03aa32a204ac0010866008c2b8809500d7070430b8971117605542e7806b03123a3c9cf93811b35062630b8975114e25c445d85cf200e1edc0d08189273e4e049d98d7e834305ac482832301be43bc0d08d7104a637820d0d22f117651ac9c18d648313173c0c481f7276637920c4c1b71acd01ae0aa806a812b15c430b8971245e000421981550046173c0c485bb012a0f3433387190ae2173c0118155000210cc30b8971245e06242dd8095200e1edc0d0929a83ab4e0465f41a1830a182c0fd41898ae20004219817982aa008c03540d7991623ac62040959ba223ac6d0408d885e089a03cc43319dd01ce2b8931480df33544758d5880b31bb43788cd68047000415a802301ae0162036c1a101b60ff48394059804600041fe8072808334cc2088d488047008c02c850d008201b4037860d0ae2170c6d682f7079e07d2037c06d008213f402c850d085e17fc011880b0b9e0554750861312de25c491288bb00de07e41138719184e306c9ec94531b6247d480381850b7e01e42da406f804601bc020406d808213f402c8023000202bc0aa81c1030e13f4286842f0bfe202c2e7806f0bda184c4b888bb00da0f348038c7d0f6e1c640f5406f89fa3062020c059085e008c2e7806f008207542e18dad044e25ba020c05900de1434000885f1faa0eb430591f10396179447e8eb505321bfc32480410eca07ea037c50d0002217c21785ff0046173c30581c102aa036c83981a103be0f3443a86670f6e1c649ec945302f210a202cc2c9085e02542e785ed0c2a25bc11380591b5a173c21780950bda18544b78227004606240aa806f045a36a202cc155000207040468058844f489491485ff1f7e508c1138b96845b173c2f686150bfe08b416c8d9c845b17b430a896f245217fc7df8e812846089e2df877480df173c04a842f00460f3420b90070cce1edc38c806f0b7632f2037c5ed0c2a25bc914806f0312037c294942280b3173c04a85ed0c2a25c445d81550002070412c81550002070406d83d30b9e02542f6861512e2250445d842f075a202c30583cd082e401c33387b70e32089c1168d6f04aa12342408295030e202c48292b3091e51640b18169093e1294253802d0986093c36f838f1062) (q (ReplayFast.packedGroup 6 0xe647fc89c9243a043c5ff8c011e6a070c5fe410f87323fe44e4921d1c1e41f464780bd838632a205ac6ed0bb6111a02ec01f1a3e346469081891a42346437685db1812017466480b5038632c41518cdf01d214b438c819f09224354463922f03aa205202ecd19181213fc37685db106603141d188eb27021d3c4c78ffb2196271c36786b30d761cbc453899f021a044444b805d259502d60c6896d076a34146908c0909fe1bb42ed8a57078e0a8c66f80e9071614b405980bf01721c74390909d025602d491481ab029e054c2bf88d1017a33cc1179080817b094416781ed03ca346c001879d0a1646a435d8d16816b02e405f83c709fe1bb42ed8a57114626844df810f0ebe3fe440a80090cc20d7468d87990af2151c28c814f0356046c464401f816a02f46ab8d251a7e356c6ae801f078204fe0e18cc0817b02d405e813f1a7a348c6aa81b7039a305c27f83c30bea50f4676819519ae0164062943321a61494489871901be48a49129423172e05343db92a8832b065460b41b79a4606dc0e6c1c3197d06de60b8d3d09fe344c1e185f5032a335c02c80c506e6434c2928913122a1c7c38d80e501c248a491288e91282508c5cb825d0982053c3e38004832b50f41518cec827f02f405a818d032a347c0e6896d1a0a346460484ff027e06dc66480c5074623ac3a78ffb137e271c11388a7085e044422f8d1683ab1e7468d41cd9a3206344b68c09287a337c1eb81b7199223ac4c789bf047619620dbcc09287a0a8c66f4195817a02d40e68d39032a34240cb877f1226489490a4195832a065e0e18cb4832b0c24606877f12264894914839914c605fc2fa922d28462e5c9af80e501c21a3c38d8d350bae0b143d1877f1226201c16287810af222dc25189090a8204640ae415983862ffa05ec0b51a76354c60a80bd0207070c65e40bd9ab2348454084d50af902d605a8d3f194e356c6ae8211183102d60818159016a075c69e40b5816a062468c40b5878607345318c9b181a1dfc489922511e602d465a80bd19c60afc8e58d36817b0f643919149107234dc3db816b120a037c69a8285289e080410b8cf6816b0e642ef877f122a22ec0cb80b5017a0654489922524520f0c12186e10dd20b142fa83190bee48b20acc1b71a75040e0818d3b1a7a346469f8c9b0bbe0f0c1cc905f199a1dfc1628243122a1e5436f88bb032a065c09580b302b23f6c67b410383aa349468a8d5b020635720eac1b703aa075e6918c170c4232920eac189039b1bb42ed83c3048506de6908c150c42328a0d1d353194906266048211192d04fea208d1d1a9a176c1cc891d027d05e66a98d5518f2347a0acd44f1a69009647e8705040617941ba83b9030a20341ed814b02b20092082c691020a1f7a0a5c85106ea09fc31e814a813f027c42a81ee82d30f6c14b8feb068501de3e7807700ce095a0b1c80d0766281c42a802706a21a4436d87d300ee018c12b867d2621052e39a814a820b037439893e10d220f840c3880d0f0e1e3c7bd838f049e4544082402582961cd4137806705964ac4012824e80df281c125806e82b30dd442881590e0a4a3203fc3b705864f7c03f4161825a02ac1278105803611ca078c0b301e10046009801101a6011a076c00106c9036609b81ca819b0d6c23b409f90aa3ad43d588fd030a0e9c70686d702f21d940a5403f87c2061c1d7869101ba495c32086a3007e04b43c38263262101fe16183db06a63d1403187d3042a157200cc3db101a0ebc1618185071e091c9ef835128720ea400c832300fe157204ec0b30962068a046c0c50de21d7c12e92d7022101ce10682a080df0b0c1a9936501b2280a036c3670cad00b6500943b1b45002e3e090068003002c74b800b000e34640aa8ccd072a303403680010c1601bc69d850722b600b2037c00b000e346403686010002027c06693891a1234f41de816105ce33da036c00b000e346469f85ed078605546068ccd072a01b469d8e97095d01b60058e970016001c68c8155199a0e546068d3f07860fb448992250bda42442cd85710a06136c693406987320f0c2f6907503ae0c5c48a9225245e114c5a2405f872a0e5c6b4400783ee002c69d80010c1601a469f8155181a3334003805f1a7a1e142f7802d805a32d2003c00b02aa3334606806903ee34ec64d800700e501a600581f71a76182c2f68155181a333428393ad1936070465a808d12de17b4076800b80de000400584f509fa0b2491c8c0a801701bc000860b00160274016400b800201bc15f81a9020a058c005806d031a01a46ad865b24fd01a6037800100da07040b182bf020a002c06280fd0b9e182c2cd81a51a423414034897080db058c000806f057e041400580c50b9e05a46ad8ca70de24eb40368f3482d3058c000806f057e041400580c501fa173c30585ed034a4eb44b88ca3192a01a64a086f1031201a2005c5cf182a30642f68615001625ec5fe888b0382035c604416380de000415f81550b9e331c66c83c90f8621d2082c2ab0001035e06b8c0682070ef400f402d9256133c3a480fd22da123c0b181690ac6156428984a5094e00b409280a7883202643638498813b1cec07e809d22d901b603688be80df01bc0538cb10b9e00040aa8bff195213f483e859b0cb632fc66080cd1979032e1ca835506ce0252053c06f0002) (ReplayFast.packedGroup 6 0xf401491c3000608d40228411014100f61db85e1105a4a3436f81c3016e02e413886230aa2061433c862b0c3a02fc32487b3003a1b2c3c49351099200f205fc3b7105a4a3413886230aa21b7c05b80b9030a1c0c405801100c61ea409e82f905de209c1f18215017e003c29185c9099244a485780cb008210442f88ce50ed2346a065d1c7237614fc88c40bf886e1f5c22591288173345c6708d33196617d43b440b789ee13fc60540998822346a045c0b919c101ce00483b70bc24a3441686790f2a015c405827104da099c0e485fd05460174039840f013214442b890c5083610fc2c4846f090e03240458345017e192450380b70baa145c298894d12ae4894445914907de349205fc187076e4a34381882d1016054a045c25100ba0edc94687030dbe20b43ca8239017e1a9c04584e7042a127c05b85d50a2e14c44a68953244a25148a484bd09fe306204cc3b70a16178494686b5105901ce02e81c90bfa061c1db85e1251a099c13682710e061b7c41686790f2a202c06585110ae203cc2c480c9029e043c11882230132025c23e80730116192450380b70fba175428b86af0e3204541bd82fd025614d44a6895312ae4894443888b22921d6c69284ff01f104564138115094e0b1a045c187076e4a34381882d1016194c031808b07b201f2087c187076e4a34381882d1016125c087843102a7194c031808b07b20d620a7c1ad0d8611ec27384eb0376066a087c187076e08e424b86ad0842194c1ec82ca81e7017405c84f7005208d435d91f6819701740e48187076e178494682670e0620b4405862b0a1602e40658233046200f408784d306b20f6441383212565032e02e850b017217f40c383b70bc24a34133826d0e0620b433c80cb01e608d4087807d07b20b2c3d9410f8bc220b44058063140e02dc20884672392113c2ba91bb086e0322079c187076e4a34416912909a613243c6878904721a7c32940cba30a468422e845b204e08d48d240bfa0d2451481391a500761994079818e8173302c68b84631931017666f8cef0786017205bcd1b193a303c7029352816b043c66f407180e2337a039d18520d212d48cd405d99be300c9a98c9080af00241db85e110a64a34138826d003e0edc2f08853105a188c2a8812b251a1c0c36f86790f2a19fc090805b04a2136402b805d00fa17ec8a29069230a12d48cd862b234201cc4d089ab2452222c1f78d051962302410780e91a3a432409284d3034d01ce3ad875f0e32116c0f884890aee0494064405d80b6214c2f0867f00ba34146588d1b02ae035468e405d90a60edc2f0882d00b6048433f87950c4604ac02b805d17fe32dc65784ff069646148cd84110a1632ca02ec3b7105a4a3438180630dbe1e54311812b00ba301c68585d501aa003c92c820521a901761a583ef20d246144898919096a48a4443820f0eb6032438c838680af337c6558cdd06960fbc4898915245223ec10780b70192035466d401f8bc2214c33f81c88013007c1fe8008803f0b34004801f055e017469d8ccd0dde30342af805680bb00241578713003e0174039801f055e1c4c0e386ed01b601642c3862f12f22ff202cc059018a030c647405d80ba01ce66a8e9f038e328a02ec6ed038e036c8428059018a0844647405997fa031c6004057838e326a00fc3fd182e34f400f8cd7018a356402c8713210a071c06d401f982e007c6ae8d591a7a0a94676805709fe17d411481c71949007e6ac8d3d182e071c652885b07aa081c676801f00af071465f401f81d2030c2d985bc8013007c406805d1a7a35646918d550012305c02b8cbf00e6335c02c80cb016901ce0398ced08c602d60e18ca480e7061c0e188e5194a3404707834d24f9015e6ac8c171a7a13fc1ed805719ae01641ca80c506e6127448a891919da23a445387490cae043411d80df00e5015e60b8d3d1ab20f049a98ca5030a13fc1ed83090bf609441da80b519da03a402b84910be6435419486d111960d7c1c988f7110e0a046808287292618ec0f481ed0e32000c426850b1855015e07483b5030a0f041ed880d033e1f5438c80b90bce0fbc1c983451a020b0c2ae935d26ca084c02b40b992262464914888703561d740a686bb0d0e34c205ac3db101a09144728749099e0fe4680933309220e4c15085f3072100266918d591a260ef469e8c1726a632940e68c171a7a13fc68983bd0012335c02c8395018a50cc24e8913122a246467688ff11d2229c3a484cf07be195c08687b704760db406f834b0542080418e40099a260ef469e8c1709fe2a241518ced01d20d2c1f788a917c610744898915123202fc05c80090b4248a4479888703564ff431d9493029e151c2bc87bd0582060c3cb8d4680bb007c02e80b51a7205e44e5888b2132247c67440b580ba02d400f411b877e0c52087c34d19b502d61cc80b50236338c0879098823702d40a98d3b181a046c66689691936065c1e0905f0bae34d208dc80d023632d40c381c311ca326c10d8cf682370e641e0811a82a702d41cc8d09077a046e1f6810f922a48bc80f8d34816b203405a8c1520fa33540878d1102a632f408d8187038623946518cff1b4e383a0a9c5db07820ccc6a2411b99d6118c0e18ca2821f0ef41a581fc816b0e647fc89c9139648744459099016a043c1518cab1806383c0e18c90821f)))) (q (q (ReplayFast.packedGroup 6 0x268c4a08099098100a62ec8d34803f079c00f81c30052333469f8cb506e6244c914922528464ffc9af8b97029a037c38c87b70f864aa46844029838609dc0148cd919823064378839506e613fc0628915123223a44a088a7110e195c260810d02221d7c3ad824101ca19a2014c1c3078600a46548bff0de250cc27f80c51226245448c92251282229c44391cb0982044423c80c9081e021c0318cb280530f0c0178029180213fc51e8913122a246491492251246221ca1193ff23964d7c5cb863b029a0194064871b0e3e1edc3dc87c30ac21a1c4598ccf199605742ea8583082204640898532805f0f0c3789433122624649149225110e508c9ff91cb26be2e5c23c814d01be032438c87b70f864aa43438d068053057c1f78cc506960644663401f83ce007c02f8ccd193634fc1e183ed1226245491288bb239634dc606939f0b2e131c96e8cb50f860afc684401f80520f0c263801f125600f4a19802f07d900f60a683c300b2244c48a922511fe22ec47491cb019205ac01e8c8f17fa32541ca86570f860d2c923403d8bba399a017c397191d00a666c8401194d007e6608c8d18b632a200ecc1504b6040a001c2a30012000c6758d211a76007460a801f1ab600a408183bf076e096c2fa80e911960ca4853828911ee0d7c1c987b70f821f0c1a2828119fe3534688820103da082c2ae833f101205940b6881f0ce209d2014cc15077e0edc2f0882d251a1e5438181c3197a096c2fa80e9118e232c4668329214e0a2449188f713ae0d7c1c987b70f821f0c3f7834526be0a0467f8d4d1a221c6410081ed04fe0b0c17e8d45086e04ac2ea85390d5e10443618d2e803f30541df85e10bf6016c4298643024e344465e834b01d2007c465922911ee244c23883e703660e4c6a680d519fd007e0938cbd01d20edc94687030cf2061486a81ab1a9a053409280d5108e00bc047817a803b33ac6908ca308c63052001c2a30012000c671801d181a007c69f943d032d007e60681851a320efc1db85e1101617ec02d88530c86049c684928d0cf232d41a5870301d20fbc20e89130be648a469b81ab024a03540a6808f06b204ec864401d9a320efc64d839707da244c48c9225110e007c69f872326ce4524a3d8839196a34dc68487b702d6303434394471a4d000e151800900ae000c0148cdf1a4a00740c68c09287a25b200ec0291a4a337c52b83b70bc2202c00e8c97087e177401e8cb1181213fc06190d10dbe20c4020811f229227444ea88bb114e400c086811101ce038c0198d1b025e1662020c50b030e16242178147036a06ec2d592c10d0e029c97692ef02821eca01eccdf287a3022014c029008200f40ac84ff009201cc1a2872309fe0f0c1a6834b010a0154025800f229217c43e089d313aa27641f58fa512ba23dc443888b06be1bac371875d292645bc14187f701ce0764179911f11ba151428d85608097142c2c4842f038632bc65682c31e8a0144025823500c502161a5872309fe0f0c35d875d1342268c4d289ab244a23cc4a0893b111621248a4883922de179c2d185970fde1ee43df80e706be0a0c0ec82f311c6236c499842d08d611a4080841309861b8c2aa40738e460fbc4898919244a221c8a4875d0eb6032436f81750d621aec02a85890a1610bc0254055838632ca024c1c3195500f6014804107860edc2f0804909fe50f42fc80550a160174489815f07de336c1a2803d00e101762fa922501fe472c007405599c2015405a80cf19ca160c208805c80ab1aec1f78919122e221c44284790dbe05d46728795292901262fa83c3076e300c391936702920fac9f789d113aa0d141a6834b06be053449188f7180a301c141804903da0b0c10080df05fe303c17e83390f2a207c2ea812b027a0df492c8275019219c404280b703c2302a020ccef027e306427f83b70bc203a42fc80410a1601541a2834d0696340c68a803d83da0b0c02882fd1e8a00f42c4842f1f5e018a01ec7a9027a0614405803d0a4612942e440638a161624a0440558a1610745f185f3010e03242c480512811010660c84ff076e34cc02a834d1a06033c6a480410b060176317861a80ab1aec27f85e107de22a45f189190166021c443862308f218bc31680550dbe018c1198e4680530edc2f0880b003a017403983bf0e4600a4285809709fe118c6468187014227544ec88f7110e222c3ad916f02be179c1f786df01be324c1af8345069620c41418c950f561ea410083d9120a0b0c094855d24aa519a050c723229251ec41c80c9192a1edc0b58686812f142c0148723077e2ffc5fe839707d60fb42f88913019248942c48839028e1edc0da8686805317d4a1e83eb072e2ff200ec2a30c5e18b404584f700ba007411980290d3a1a6c039872323d647f43f7919480e7349465384631831007627b86bb23d2160c00e8c0f08c6346a031d1bf23d2117481f4029876e1b2c849870b03b9007664e86bb0b0647a2001c057001201cc1db85e1251a1c0c41682510546070c014843f04e209b431185510a1617e41128589001e00f4324801d02861d2c8b984eb08fa000c27f8c0918323ba46024003a386000c873913320820c940328638807b061440580630f5204f421886c30a46125c2e480970c4900a615181c3076e178494686df105a19e412880b7017209c413686230aa2) (ReplayFast.packedGroup 6 0xecc06e802b0e6a041201bc3a126f500d6320871080630ecc222402b90a200ac15e402f86ea21440a581770fa601da014c86d11fa18d475a4025874a0e8c6474023873e0e94649401f8a2e07ca00ec49f09d1000e01a800280131f0467340058f82353a001c0030562000c1558009000600146668c0d1a32338c0128d3f003a326c014921e803b30340cb829f19990016012800519be330c6778c03078641f4676801d06aa324200ec85d11fa1b7c28781c31956300c0628cdf19de0f0c1b98913122a01744a08ce127ee3392002c025000a33246928c09047a007469183a30dee14ac04a88e7192e48a40e1825b196100766048cc90a1e17e406283cd100e08f42f0885d0c6215c400e80db192e177479a83a1012a007c01188bd0dbe2544946882907661e5467982d5192e177468d81450a7212cc82b401d9992217428785f9018a08f40c688fd1d6a25b436f87050dfe03a412d8525118e13e44748d1704be0e6c028862719e500160128005006200740174031803a336460084d501790016002802f000a01641df8025006e00f40188463194900c62f080250a1e12a42f0805901b600c41309073122613e4912808b287616240644031994e0224018834d0dbe4a3c681403d90ba068a01bc23d077e305c5fe8c190bc221742ee803118a6201c36f8199251a0ecc6024005838600940028cd919ae217447e86ff0a1e17e46548c0104b623344eb9229122603a442e815f2876429c9af8cc501921edc38c8049086e1b0412491f4800b00940028395006e01041ca84d10dbe23f42218d5c806f21746ae8443197d00162f18025182e30645ff885d11fa3ad436f85f90a1e18c42b887950bea05fc4038395047a0efc130849d1226245405980bb2452489448388e91246188c0d8942326be20ec054812b01d6045c39387250f72303c00282dc804b00dc68c8ccd19c63034012803d0cee32d201ec805072a08f442b80e9007a244c130403d86262c8c1ed8d08804b3464666804d1a7a215c19d8025087a32d4684800f007a48a4489834b044100de021803719be330c83e8c02806f010c4028857006e332460483a3047a14ac47386330a1232c41ed80e90626341201bc0430bb6007401b40438086013469188570676009421e8cb11a0a003c0ab8d1a8087010c6768cc30096013633b81c88097215c19d8025087a32ac66e800f0782083c914891300e226ea021c677008501262f0827e8087010c66b8ca90392215c012843d198e003c0ab8cce8087072428785e30bf6215c3188261122648a4020803d0192154c2c4843d1a62305c68984f9018a03a41a588a8808332fc2068bfe807b083c86a8c07004a305a01bc3bf0666333a004c009006b0ad4001401f818e428c79a401d8bb6046a004cd1f1a72000c6098009003a355483e82a719a500760048d1f0006304c0268cfd069a07440568d5707863ba40af8d4b122623fc15f8d0f05761f0c18f40099a3e34e4609804d19fa0d341c98ce9077e0f9c48a922f00120dbc6aa40099a72000c609804d19fa347c1c98ce9077e0d341f389151176113465089132452002465d833b1aae00740ad8d0e803b347c69c80031826013467e839319d20efc1a683e7122a22ec2268ca1122648a40048cbb0676355c912943b1a9629e448280df1a861e8400e82b119a500761c983bf07ce2464453891511f623a448988f3018a08f49ca80a5021a042463b828109f212ac030803501461662004c00304b619cc6ab40038012000c60983fd00f500260018d1f182601ec00481d31aa634e40e88e43273a202c02683b919fa0e4c1a6801f19a60fbc48c88a7122a248c47d891311e60a8c67483bf006e343c00e86230166034c06885bd01be11cc1ff814d1a961f1436e401d809a33f415d834d07de245447d8393025600741724037854633a40268cfd0bca350c2ea80370256188c05980d30b7a037c1c440378f4218247c582e51a960db415c816b0faa05a200fc3ef1232221c48a88e90c1213fc37880c50cae1d6c16b88a8803b1e846a140038012000c1578ed50dbe007469d8cd5055233ac11e81c719460e8404a401d9daa1b7c02781c7055200746668ce31a7e326c1e683a1006e239c98780c118190076154804f10c23b5434186790e221b4c0e386df01b600746778ca70616336200ec05921121c8c12c8c03117e13fc443907308f2142c67040038012000c00f8d21003a214c66a8d3b0bc2079c67583bf007a328c0188c530dbe0d3494683b319fd00f60f38ceb10a6335469d83b911fa0c3436f8d110696088448a88e9272a031460a401d803e34846ad83c319aa34ec00e83551945007600f8d211ab6335401e8ceb04c2244c914801c807b007c69081c3197a00f4914922528464ffc9af8b97029a037c38c87b70f864aa4688403d87861bd466a403791e6489411e87230e6e472c9b380371a1234dc1698cb4805f323c2318c00803f0adc00f8d1919921bc460484ff018a00bc64b8f35074222e445f8095244a229c4a2888706ce04442608087081e079c69291cb08f203240318d16805f007c6648d190772070c0908cb11812031427f8d250a4a039407080df079e1bc452b802f001e472c4e889d513ae23a44a088a7110e233412e84c1022211e4a11804302a21662017c5f5079e434c38c802f1a2e142c9ec402f88f2)) (q (ReplayFast.packedGroup 6 0x1c02580330c1600b44b781cb0a761f74022803e805b48a4912803b005a3302022c53b02e60e9c305885f0bca01442c78e15105a4df489a920d238e1ea42a1806723c210c434f80450842480c823819d090900ce026803b245225bc14d8032809b32f45ff8cc10a0e15ec81091488097001c21980050062001c0218013007e25bc914803b009332f45ff8cbf196e32d428390628087182c06c403f853617ac29d8e150c2617446a3403b841e09ac60340398b9e002a019cd0b28823522018c00501d9009665e8dad00d62ffa00cc5070b75004e66d8005000e004c65580ed1806338c27e856d00f1004e30580ed1956300c6758ce30bd6048c6c185cf0ada25bc4b88cef245248bc1078cdd01b233b4009828b0dda141400c40218bde004e6018ceb19861e146764007890600160038cdb004a001400380130002338c6738c0319de173c05785eb0af6183c4b78971244a22ec0e091cb019a3242009c3d3180633ac283800119c6339c01085cf0bd6183c4b7897112b248bc0e0828b02c6009c42a803b19ca33740099444800b00c42198031000e001401c8dfa8063001c0128ce3180613f40e08c9119de17b49d682b319850096003800519bd00262e98008800f001c0028025055e33ca012c005000e33cc01281c119ee33fc662830b192500960038005056a33ca009c14d286d00464b8829a8013141c30c4007800e0abc0084007801200e400883a70382001c42a83fb0026305460b8bfd18021ae4402802502fa08f44e389c9139623b490e868b249a078c09592c505fa301c15c83c5121d004e0088009000e215401c81c10026335c6528d59061634f2009c031034216040218e1c800f00441ab800901ba1cfc348801103820e9c0098007006500c601f8cd7194a00c46ac403f807e01243ce80b1228e141c66a4049999e010e4b48d44807f323c0358ca28027037439f83a7101a061c161823f01261a84055824f08e6004c84f40338d460f840c3816080230024002804902aa03242f580390c16074c6048d19024642f44b7897512b2229c44380330bca004468d803f029a06d497d83890f8a341201fc47301be03dc07d80f1021900ce690886f1a46037438c8460801715ec0254009801600140d4927f006617b40e08bfd0002326c64f85cf09fa50ec004861e806734942f68c090002346406485cf09fa15ec30f943a803b1734220400b800a00042e9801d006630446078573001500ce2f680010066073c69b8cd109fa4eb2019c57b0ba6002a00ec001183234fc6928d5109fa17ac9d68cd90566306469f80011aa217ac2e984fd0c2a25c445d900308ee0d8c4ba88a712de25641e980c31522181c0be860b1ab616f408880df01c6039c01981bf029a352428b8139025e19b421286950b1a24d4874843f005e4b54289801c8063141c59393b0805f15cc6a4402b8af6002a010c57b19cd00262bd8c9e800b001466d800518060014010802b039e15ec0aa880b001200e456f8ceb08120d2c018400999de002467185cf166100ae1f28049198633bc1e19433123625548b88ce480430014010802b039e17ac56f802f07320cdc672403185a23372017c833007d00ae01083e50091008601081cf19de15ec1e187c120ea042c44d402180560084677402b9bb21744015402187860e5408e8020805737640348dda800b00ac0028c0480570014018880b077e0f940c3860b0c0e00ac2f2802f02aa073c2f5857b19ee173c27e901b212239dc4b7897112ea0d8c1b0807d244a256449188a707b207fc2c78cf91a06145c19d890919fe127c04e85bd01be0e240df80d3029a26dc2a49078805f00141df83e5000203242f58cc5008633da015c3bf0056073c2f5857b005e324a018c005009a073c018897b11164264680404d800a0f943da85e712362554018803d80020322018c5eb0af6192c680402b9926064c66240058c0e00c4002880b077e0f9456f85e5005601340aa80c924ce303417585eb181e0b2498f896f212239dc1b18361068a0d2c168803c809b0f941df82b700570f9401580010192499c60c8c0d0f82173c44d404b8f82226a01dc60b0b1e38548f840318096073c0aa800507ca061c3038adf0bca0ac470a803107c2048c30b8e7712de25ec1a2834b1116179c1b183610076173c03f803d8bd6342c01e851724ea0b1a01dc07f1a1100c60aa860b1c2a163c00885e504a2202c43680310a5e09cc138826722b20b44311907b007607943ee813d09b223449068091234248f4876934f01ce0404077910f208e01d48bd404b800a0efc74d800107ca03242bd85eb203642444b78395244a472c66c802b056d010e1ca85cf1049001656f8005077e010c0e781550bd6499c60b85d100d209ec60c834b02e2301a021c0051af60efc60b85d10043182c1f68001123600844aa901a800b2b7c0218005077e073c2f5804b007f073c0aa83b107ca061c305858f1c2a35741f08039071a21bc06e8743025a05c4132803f20f60d141188e77020e411a021c005077e000430580210bd6010c025c5d1073215ec84840438c1600842f583e51c2a010c024c039056d010e021824d1d4500161df8049039e05543a08069000a1122024c74100d234f466b84fd0b35010e1cc816e8083173467c403d83da0ebc17e8f4502561e5404d402f8ba619ba015c851005e) (q (ReplayFast.packedGroup 6 0x240038cd72866246c4aa81a51a790006004800f00021242007c00b000a0ab4007400d800a0a9c005c0090036005400883c3001a00640058915245e004c6ac8f111a89003600a800c8033001c0e780090032141c01e40198022002400d801304323562009c01b078600242f680070e8211b2008c007003617b40048011002e348c00c8d208023001415281cf001f0024009400ba86600441f6400980360024000800f0786005477480410015002600482ab0009002600a800500120aa467940098002003c01d801b001234842b681c11979002600e801f03820054004860b0051007e1518004803b001c000800f0076006c00e801f217a32d465489710b9e002c1cd88e900d9007e00283cf0552007a00ec0050002003c00d801d054a32c200ec005079e0a9400f401b8012006c660828d0012001400e82ab1ab500760048d3f000e001432d82a319b1006e0d4860b03a2005e15480048027005402b8cf280230e4c6624007800a0aa40128c09181e002460c805b07860e4c00d4005800a00440048017002633ba002c01119ca001c0e08023000e00140088cdf0726002467783c3003717342f68778802f300c008c011056a006a008c0110042005c0038005003a174c12984411a750076651801d193900460108007000a2ff46078011004b00046084021800e070400d401f8072346200dc017009e000401580c8802f005c003801b000900460088d908037006c0048001194e34fc60c80590069006e00485d30b9e363200bc0090002003c2f5853d000e001400b8393077e00240164017831a06a4004927e800f001c6558007002e0f3402a85910015005e00b80078002009400380210036004c293801f00a1004e0098ce304a6324200dcc0f1822301400d8bfc804b0004007804f00420f3c005401f809e149c00f88f48043002469f8cef0a4e306200bccc1001300540138009002e0084002802519ee301483e82a71989009e0108025002e00140568d00804b005400b8cff0012009400b82a3198a301432d8cf68013002400b8cf2804b005c0028020803715cc00d40198f0a3322008c8bb0021005e004860b03a6008400b833b0012000401d80c9208a008400b833b00120004064804f203625cc4428975110e229c4b8892311d2385401d82cf1812346468d8d210096011409a8033008e04ac682862301660064151820d1992023426783311255006652b8c0919be16f40248278802f005c00c821d039d006600b801919da0024691834d182e073c2bd8409054e356200cc0170012348c1c981cf0e8200fa00bc019002e0874011c001001d0086004848280330024691834d07de245448d922f12aa0004026901b005d005e6f880098552002409b8017000a4a6a00bc00900320da46c380270e32005c42a84330c16000401d8c9b1946327c64e858f1c2a17ac28b87a100623f8c7f38b53092900660218008802f00240c688550866005c0008051039e00da00bc2cf031a05141ce85d30c1614ec70a858f2036440c4b8813300a622ec23b8d3480130abc00c81c10866002400b8ceb1922330c4b48c02802f0064002800900ba006400280090042005401188051b261bbc35c823d137e00942af85070f0a005c2d385eb0e32522c64f84570faa3252012cbfd289e303a010c43319aa328c60a879f228d002600c80050866356466b8ced194a305c0be823d073600240c593b101be16942f588b908e6353ca45816b1a250066219802500320082012ccbf004a32a200cc0150032017c67f8b651809017e2f7839f00be2d9419b8c0e80bf30549c188c504d500666ac8c170e82006202ecc8f289e333a02dc015180901662f58180807b00f46ac400d99fe0034680403d807a3512016c02d2121015e68d803d1a4500de6738c9f1a9a350401b8cd0807f0efc01f40318ae600c202ac001197100ee01d800280a3000469b404f9d36000a026c7410005001e167800680370e7400d404b8b9a17ac9848f8a8037173409985ef0036184a024c0e301ce1662023c7a10a3204c47b540458f4216a201fc5eb0af616e201ec92d053500d627e8034806f25849b88036806b082430a40338f420d24a4840178746005a018c5cd0536145c785402f9a6e353c4758cd0805b00bc6a84015802a182c01881d0803706f44b84015802a0b3c1558006802b0b3c00380fd002a00b42f5853b059e001c305858f1c2a3fa4876892b006607041d8803b0c2e25ec44582a300de006c395904720f6040460480d7180100ce3058d870c2625c445d81d3054a036c83d8059181a326c9cf8ccc803708ac118941e802b00b416780070c1600cc154886f10da03f430582a90a760ecc0e982a307ba061c239801506a61cac31182e905e20be43a3828f02ea00d48a5401588e600f429d801b0e56011c040862304d200542f2860b0b1e1d2426784eb24ae1904289871103b603d201ec2c326ca059a01dc2c9037100ce406880b10c900c616782a9000d00b61678007055200f200fc5731a69001e003803100260014016801f056a0d441e882c3009a00cc4b7829b1a8a303ca1e8d48806748a443d90d51831007e0038433000a00c4003802d0066004c1a882c3074e17ac29d8e15007e25bc4b89229124601241e590d5035e305c7318c0f029a007c191812b095900ce305809f039500b600280130062) (ReplayFast.packedGroup 2 0x180171be2006c0048015000234042e8800500d233ca002c00b055a0012000c01b000e0034000800f0ba2020c27e8051000e006c0068001001e174404184fd00161d342e883c30bda001413b8a63199a50cc1628753222a244c3d2879b0dce1f2491285610cd620f2007c01b0786)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37305 : (runProg 6 (evenMask 217) (s37305,get4 s37305 0) p37305).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1.H3 := by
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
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
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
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
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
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
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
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
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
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
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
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
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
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
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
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
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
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
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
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
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4061 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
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
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4097 := (m.poolC true [11, 42] [16] 0 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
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
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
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
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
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
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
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
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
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
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [12, 60] 0 1 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5938 := (m.poolC false [54] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 43] [60] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6529 := (m.poolC false [27, 63] [12] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6649 := (m.poolC false [43, 63] [12] 0 0 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6685 := (m.poolC false [53, 63] [12] 0 0 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6687 := (m.poolC false [53, 63] [60] 0 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 63] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h12 h60 h64 h72 h76 h80 h84 h88 h102 h103 h106
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u20 := (R u84 Z989 84)
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u124 := (R u60 Z3052 60)
  have good : Claims4 f s37305 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R u60 Z3078 60) u64 64),Z6684,(R u1 Z3 1)⟩,⟨Z936,(R Z4009 u72 72),(R Z7817 u64 64),Z936⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R (R Z4736 u12 12) u72 72) u76 76),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u109 Z2420 109),Z5526,(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨(R u65 Z129 65),Z3328,Z7028,(R u65 Z129 65)⟩,⟨(R Z1169 u24 24),(R (R Z4105 u12 12) u76 76),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1855,(R (R Z4874 u72 72) u102 102),Z1855,Z1855⟩,⟨(R u113 Z2557 113),(R Z5757 u102 102),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z354,Z3574,(R Z7271 u64 64),Z354⟩,⟨Z1356,Z4250,Z1356,Z1356⟩,⟨Z2047,(R (R Z4989 u12 12) u76 76),Z2047,Z2047⟩,⟨Z2764,Z6108,Z2764,Z2764⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z3769,Z7689,(R u45 (R u29 Z637 29) 45)⟩,⟨(R u93 Z1492 93),(R Z4518 u102 102),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u60 Z2254 60),(R Z5148 u102 102),(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨(R u49 Z2895 49),Z6512,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3196,Z6811,(R u65 Z27 65)⟩,⟨(R u88 (R u84 Z1020 84) 88),(R Z4035 u72 72),(R u88 (R u84 Z1020 84) 88),(R u88 (R u84 Z1020 84) 88)⟩,⟨(R Z1762 u106 106),(R Z4764 u72 72),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2473,Z5572,Z2473,Z2473⟩⟩,⟨⟨(R u1 Z206 1),Z3385,Z7066,(R u1 Z206 1)⟩,⟨Z1200,Z4134,Z1200,Z1200⟩,⟨(R u45 Z1880 45),(R (R Z4916 u12 12) u76 76),(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R u113 Z2605 113),(R Z5846 u106 106),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u65 Z441 65),Z3632,Z7365,(R u65 Z441 65)⟩,⟨Z1389,Z4351,Z1389,Z1389⟩,⟨(R u109 Z2128 109),(R (R Z5008 u12 12) u76 76),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2794,Z6212,Z2794,Z2794⟩⟩,⟨⟨(R u80 Z711 80),Z3826,(R Z7717 u64 64),(R u80 Z711 80)⟩,⟨(R u29 Z1508 29),Z4575,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2302 45),Z5221,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R u60 Z2962 60),Z6544,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3242,(R Z6862 u64 64),(R u1 Z44 1)⟩,⟨(R u29 Z1051 29),(R (R Z4063 u12 12) u76 76),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1819,(R Z4812 u72 72),Z1819,Z1819⟩,⟨(R u113 Z2508 113),(R Z5620 u102 102),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z261,Z3456,Z7120,Z261⟩,⟨(R u29 Z1267 29),Z4176,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z1947,(R (R Z4936 u12 12) u76 76),Z1947,Z1947⟩,⟨(R u84 Z2661 84),Z5968,(R u84 Z2661 84),(R u84 Z2661 84)⟩⟩,⟨⟨(R Z506 u76 76),Z3672,Z7514,(R Z506 u76 76)⟩,⟨Z1411,Z4399,Z1411,Z1411⟩,⟨Z2205,(R (R (R Z5036 u12 12) u76 76) u106 106),Z2205,Z2205⟩,⟨(R u103 Z2829 103),Z6360,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R u80 Z806 80),Z3874,Z7746,(R u80 Z806 80)⟩,⟨(R u29 Z1556 29),(R Z4659 u106 106),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2323 109),Z5298,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u60 Z3005 60),Z6592,(R u60 Z3005 60),(R u60 Z3005 60)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3306,Z6984,(R u1 Z91 1)⟩,⟨(R Z1121 u24 24),(R (R Z4084 u12 12) u76 76),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1835,(R Z4845 u72 72),Z1835,Z1835⟩,⟨(R u49 Z2524 49),Z5693,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z302,Z3503,Z7146,Z302⟩,⟨Z1327,Z4215,Z1327,Z1327⟩,⟨(R u103 Z2020 103),(R (R Z4969 u12 12) u76 76),(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨Z2736,Z6030,Z2736,Z2736⟩⟩,⟨⟨Z550,Z3729,Z7580,Z550⟩,⟨(R u29 Z1471 29),Z4447,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨Z2232,Z5068,Z2232,Z2232⟩,⟨Z2867,Z6416,Z2867,Z2867⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R (R Z3976 u12 12) u72 72) u76 76),(R Z7781 u64 64),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1595 93),Z4694,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u109 Z2358 109),Z5441,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R Z3050 u124 124),Z6648,(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R u45 (R u29 Z3124 29) 45),(R Z6688 u64 64),(R u1 Z10 1)⟩,⟨(R Z959 u20 20),(R (R Z4014 u72 72) u102 102),(R Z7826 u64 64),(R Z959 u20 20)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R (R Z4740 u12 12) u72 72) u76 76),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u109 Z2424 109),(R Z5535 u106 106),(R u109 Z2424 109),(R u109 Z2424 109)⟩⟩,⟨⟨Z148,Z3337,(R Z7033 u64 64),Z148⟩,⟨(R Z1173 u24 24),(R (R Z4113 u12 12) u76 76),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1859,(R Z4900 u72 72),Z1859,Z1859⟩,⟨(R u49 Z2576 49),Z5785,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z3591,(R Z7291 u64 64),(R (R Z374 u16 16) u24 24)⟩,⟨Z1360,Z4316,Z1360,Z1360⟩,⟨(R Z2052 u39 39),(R (R (R Z4993 u12 12) u76 76) u102 102),(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨Z2775,Z6132,Z2775,Z2775⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z3794,Z7698,(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1496 93),Z4531,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨Z2273,(R Z5159 u102 102),Z2273,Z2273⟩,⟨(R u113 Z2927 113),Z6524,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3205,Z6839,(R u65 Z31 65)⟩,⟨(R u88 (R u84 Z1026 84) 88),(R Z4044 u72 72),(R u88 (R u84 Z1026 84) 88),(R u88 (R u84 Z1026 84) 88)⟩,⟨(R Z1788 u39 39),(R Z4773 u72 72),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2478,Z5579,Z2478,Z2478⟩⟩,⟨⟨(R u65 Z227 65),Z3397,Z7089,(R u65 Z227 65)⟩,⟨(R u88 (R u84 Z1232 84) 88),Z4148,(R u88 (R u84 Z1232 84) 88),(R u88 (R u84 Z1232 84) 88)⟩,⟨Z1925,(R (R Z4922 u12 12) u76 76),Z1925,Z1925⟩,⟨(R u113 Z2615 113),Z5856,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z455,Z3639,(R Z7369 u64 64),Z455⟩,⟨Z1395,Z4362,Z1395,Z1395⟩,⟨Z2150,(R (R (R Z5014 u12 12) u76 76) u106 106),Z2150,Z2150⟩,⟨(R Z2808 u39 39),(R Z6232 u64 64),(R Z2808 u39 39),(R Z2808 u39 39)⟩⟩,⟨⟨Z724,Z3830,Z7725,Z724⟩,⟨(R u93 Z1528 93),(R (R Z4596 u102 102) u106 106),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2310 45),Z5231,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z2979,Z6560,Z2979,Z2979⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3259,(R Z6873 u64 64),(R u65 Z64 65)⟩,⟨(R u93 Z1077 93),(R (R Z4068 u12 12) u76 76),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1823,(R Z4822 u72 72),Z1823,Z1823⟩,⟨(R u113 Z2512 113),Z5645,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z268,Z3463,(R Z7127 u64 64),Z268⟩,⟨(R u93 Z1292 93),Z4186,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u103 Z2004 103),(R (R Z4955 u12 12) u76 76),(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R u84 Z2673 84),Z5992,(R u84 Z2673 84),(R u84 Z2673 84)⟩⟩,⟨⟨(R Z510 u106 106),Z3679,Z7531,(R Z510 u106 106)⟩,⟨(R u60 Z1417 60),Z4414,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2212,(R (R (R Z5041 u12 12) u76 76) u106 106),Z2212,Z2212⟩,⟨(R u103 Z2833 103),Z6376,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R u80 (R (R Z824 u72 72) u76 76) 80),Z3878,(R Z7758 u64 64),(R u80 (R (R Z824 u72 72) u76 76) 80)⟩,⟨(R u29 Z1566 29),(R Z4668 u106 106),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 Z2328 109),Z5303,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3016,(R Z6600 u64 64),Z3016,Z3016⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z3313 u124 124),(R Z6991 u64 64),(R u1 Z101 1)⟩,⟨Z1131,(R (R (R Z4088 u12 12) u76 76) u102 102),Z1131,Z1131⟩,⟨Z1839,(R (R Z4850 u72 72) u102 102),Z1839,Z1839⟩,⟨(R u49 Z2529 49),(R Z5708 u102 102),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z308,Z3528,Z7152,Z308⟩,⟨Z1336,(R Z4220 u102 102),Z1336,Z1336⟩,⟨(R u103 Z2025 103),(R (R Z4974 u12 12) u76 76),(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨Z2745,Z6062,Z2745,Z2745⟩⟩,⟨⟨Z556,Z3738,(R Z7587 u64 64),Z556⟩,⟨(R u29 Z1475 29),Z4466,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨Z2238,(R Z5093 u102 102),Z2238,Z2238⟩,⟨(R u88 Z2873 88),Z6428,(R u88 Z2873 88),(R u88 Z2873 88)⟩⟩,⟨⟨(R Z907 u20 20),(R Z3982 u72 72),Z7797,(R Z907 u20 20)⟩,⟨(R (R Z1628 u24 24) u64 64),Z4706,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨Z2382,(R Z5466 u106 106),Z2382,Z2382⟩,⟨(R u60 Z3056 60),(R Z6652 u64 64),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u109 (R u93 Z3151 93) 109),(R Z6706 u64 64),(R u65 Z19 65)⟩,⟨(R u84 Z969 84),(R (R Z4023 u72 72) u106 106),(R Z7841 u64 64),(R u84 Z969 84)⟩,⟨Z1723,(R (R (R Z4745 u12 12) u72 72) u76 76),Z1723,Z1723⟩,⟨(R Z2457 u16 16),Z5550,(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨(R (R Z165 u12 12) u20 20),Z3352,Z7047,(R (R Z165 u12 12) u20 20)⟩,⟨(R u88 Z1179 88),(R (R Z4117 u12 12) u76 76),(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨Z1864,(R (R Z4907 u12 12) u76 76),Z1864,Z1864⟩,⟨(R u49 Z2587 49),(R (R Z5801 u102 102) u106 106),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z3613,Z7344,(R (R Z379 u16 16) u24 24)⟩,⟨Z1370,Z4328,Z1370,Z1370⟩,⟨Z2073,(R (R Z4998 u12 12) u76 76),Z2073,Z2073⟩,⟨(R Z2783 u102 102),Z6150,(R Z2783 u102 102),(R Z2783 u102 102)⟩⟩,⟨⟨(R Z692 u16 16),Z3811,Z7706,(R Z692 u16 16)⟩,⟨Z1500,Z4546,Z1500,Z1500⟩,⟨(R (R (R Z2292 u76 76) u106 106) u124 124),(R Z5173 u106 106),(R (R (R Z2292 u76 76) u106 106) u124 124),(R (R (R Z2292 u76 76) u106 106) u124 124)⟩,⟨(R u113 Z2939 113),(R Z6532 u64 64),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3209,(R Z6847 u64 64),(R u1 Z36 1)⟩,⟨(R u88 (R u84 Z1032 84) 88),(R (R Z4050 u12 12) u76 76),(R u88 (R u84 Z1032 84) 88),(R u88 (R u84 Z1032 84) 88)⟩,⟨(R u103 Z1797 103),(R Z4780 u72 72),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨Z2482,Z5587,Z2482,Z2482⟩⟩,⟨⟨Z244,Z3417,Z7099,Z244⟩,⟨(R u88 (R u84 Z1240 84) 88),(R Z4155 u102 102),(R u88 (R u84 Z1240 84) 88),(R u88 (R u84 Z1240 84) 88)⟩,⟨Z1931,(R (R Z4926 u12 12) u76 76),Z1931,Z1931⟩,⟨Z2628,Z5868,Z2628,Z2628⟩⟩,⟨⟨Z469,Z3647,Z7375,Z469⟩,⟨Z1402,Z4368,Z1402,Z1402⟩,⟨Z2157,(R (R Z5019 u12 12) u76 76),Z2157,Z2157⟩,⟨Z2815,Z6268,Z2815,Z2815⟩⟩,⟨⟨(R Z748 u16 16),Z3854,(R Z7731 u64 64),(R Z748 u16 16)⟩,⟨(R u93 Z1532 93),(R Z4607 u102 102),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2315 109),Z5253,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R (R Z2995 u106 106) u124 124),(R Z6567 u64 64),(R (R Z2995 u106 106) u124 124),(R (R Z2995 u106 106) u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3292,(R Z6900 u64 64),(R u65 Z68 65)⟩,⟨Z1095,(R (R Z4074 u12 12) u76 76),Z1095,Z1095⟩,⟨Z1827,(R Z4827 u72 72),Z1827,Z1827⟩,⟨(R u113 Z2516 113),(R Z5656 u106 106),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z281,Z3488,Z7131,Z281⟩,⟨Z1309,Z4196,Z1309,Z1309⟩,⟨(R u103 Z2009 103),(R (R Z4960 u12 12) u76 76),(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨Z2705,Z6004,Z2705,Z2705⟩⟩,⟨⟨Z525,Z3710,Z7542,Z525⟩,⟨Z1440,Z4426,Z1440,Z1440⟩,⟨Z2220,(R (R Z5046 u12 12) u76 76),Z2220,Z2220⟩,⟨Z2843,Z6388,Z2843,Z2843⟩⟩,⟨⟨(R u80 (R (R Z828 u72 72) u76 76) 80),Z3882,(R Z7767 u64 64),(R u80 (R (R Z828 u72 72) u76 76) 80)⟩,⟨(R u93 Z1580 93),Z4675,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u45 Z2332 45),Z5312,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3042,Z6610,Z3042,Z3042⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3317,Z7011,(R u65 Z115 65)⟩,⟨(R u88 Z1137 88),(R (R Z4097 u12 12) u76 76),(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨Z1847,(R Z4858 u72 72),Z1847,Z1847⟩,⟨(R u113 Z2549 113),(R Z5723 u102 102),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R Z323 u39 39),Z3534,(R Z7162 u64 64),(R Z323 u39 39)⟩,⟨Z1345,Z4231,Z1345,Z1345⟩,⟨(R u103 Z2029 103),(R (R Z4979 u12 12) u76 76),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2750,Z6075,Z2750,Z2750⟩⟩,⟨⟨(R Z560 u76 76),Z3759,Z7605,(R Z560 u76 76)⟩,⟨(R u93 Z1484 93),Z4490,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2242,Z5100,Z2242,Z2242⟩,⟨(R u88 Z2881 88),Z6440,(R u88 Z2881 88),(R u88 Z2881 88)⟩⟩,⟨⟨(R u84 Z922 84),(R Z3991 u72 72),(R Z7802 u64 64),(R u84 Z922 84)⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),Z4718,(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u45 Z2394 45),(R Z5489 u106 106),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R u60 Z3066 60),Z6664,(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3181 u64 64),Z6770,(R u65 Z23 65)⟩,⟨Z979,(R Z4028 u72 72),(R Z7848 u64 64),Z979⟩,⟨Z1754,(R (R (R Z4750 u12 12) u72 72) u76 76),Z1754,Z1754⟩,⟨(R (R Z2461 u16 16) u64 64),(R Z5558 u102 102),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩⟩,⟨⟨(R u84 Z183 84),Z3366,Z7059,(R u84 Z183 84)⟩,⟨(R u88 Z1184 88),Z4122,(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨Z1868,(R (R Z4911 u12 12) u76 76),Z1868,Z1868⟩,⟨(R u49 Z2591 49),(R Z5809 u102 102),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u1 Z421 1),Z3617,(R Z7361 u64 64),(R u1 Z421 1)⟩,⟨Z1378,(R Z4336 u102 102),Z1378,Z1378⟩,⟨(R u45 Z2090 45),(R (R (R Z5003 u12 12) u76 76) u102 102),(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨Z2787,(R Z6168 u64 64),Z2787,Z2787⟩⟩,⟨⟨Z696,Z3821,Z7710,Z696⟩,⟨(R u29 Z1504 29),(R Z4556 u102 102),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2298 45),Z5186,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z2952,Z6540,Z2952,Z2952⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z3233 u64 64),Z6853,(R u1 Z40 1)⟩,⟨(R u84 Z1039 84),(R (R Z4055 u12 12) u76 76),(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨(R u103 Z1809 103),(R Z4803 u72 72),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u49 Z2497 49),Z5604,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z251,Z3451,Z7105,Z251⟩,⟨Z1254,Z4165,Z1254,Z1254⟩,⟨Z1940,(R (R Z4931 u12 12) u76 76),Z1940,Z1940⟩,⟨(R u60 Z2642 60),Z5954,(R u60 Z2642 60),(R u60 Z2642 60)⟩⟩,⟨⟨(R Z481 u12 12),Z3653,(R Z7396 u64 64),(R Z481 u12 12)⟩,⟨Z1407,(R Z4386 u102 102),Z1407,Z1407⟩,⟨Z2162,(R (R (R Z5024 u12 12) u76 76) u102 102),Z2162,Z2162⟩,⟨(R u103 Z2821 103),Z6288,(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨(R u80 Z757 80),Z3864,Z7735,(R u80 Z757 80)⟩,⟨(R u93 Z1536 93),(R Z4616 u102 102),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u109 Z2319 109),(R Z5279 u102 102),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u60 Z3000 60),Z6574,(R u60 Z3000 60),(R u60 Z3000 60)⟩⟩⟩,⟨⟨⟨Z87,Z3299,Z6910,Z87⟩,⟨(R Z1116 u24 24),(R (R Z4078 u12 12) u76 76),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1831,(R Z4838 u72 72),Z1831,Z1831⟩,⟨(R u113 Z2520 113),Z5666,(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),Z3496,Z7140,(R (R Z296 u72 72) u102 102)⟩,⟨Z1321,Z4204,Z1321,Z1321⟩,⟨(R u103 Z2013 103),(R (R Z4965 u12 12) u76 76),(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u113 Z2719 113),Z6016,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z534 u12 12),Z3716,(R Z7551 u64 64),(R Z534 u12 12)⟩,⟨(R (R Z1462 u76 76) u124 124),(R Z4442 u106 106),(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨Z2225,(R (R Z5052 u12 12) u76 76),Z2225,Z2225⟩,⟨(R (R Z2862 u24 24) u64 64),(R Z6400 u64 64),(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z3886,Z7772,(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1591 93),Z4686,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u45 Z2336 45),Z5429,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R Z3046 u124 124),Z6632,(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3323,Z7019,(R u65 Z125 65)⟩,⟨Z1160,(R (R Z4101 u12 12) u76 76),Z1160,Z1160⟩,⟨Z1851,(R Z4864 u72 72),Z1851,Z1851⟩,⟨(R u113 Z2553 113),Z5742,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z343,Z3542,Z7218,Z343⟩,⟨Z1349,Z4240,Z1349,Z1349⟩,⟨Z2043,(R (R (R Z4984 u12 12) u76 76) u106 106),Z2043,Z2043⟩,⟨Z2755,Z6096,Z2755,Z2755⟩⟩,⟨⟨Z564,Z3763,(R Z7611 u64 64),Z564⟩,⟨(R u93 Z1488 93),Z4506,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2247,Z5114,Z2247,Z2247⟩,⟨(R u88 Z2885 88),Z6496,(R u88 Z2885 88),(R u88 Z2885 88)⟩⟩,⟨⟨Z926,(R Z3998 u72 72),Z7810,Z926⟩,⟨(R u88 Z1650 88),Z4731,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z5508,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨(R (R u60 Z3073 60) u64 64),Z6678,(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3105,(R Z6685 u64 64),(R u1 Z5 1)⟩,⟨Z953,(R Z4010 u72 72),(R Z7822 u64 64),Z953⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R (R Z4737 u12 12) u72 72) u76 76),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u109 Z2421 109),Z5527,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨(R u65 Z130 65),Z3331,Z7029,(R u65 Z130 65)⟩,⟨(R Z1170 u24 24),(R (R Z4106 u12 12) u76 76),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1856,(R (R Z4875 u72 72) u102 102),Z1856,Z1856⟩,⟨(R u113 Z2558 113),(R Z5759 u102 102),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z357,Z3575,(R Z7277 u64 64),Z357⟩,⟨Z1357,Z4251,Z1357,Z1357⟩,⟨Z2048,(R (R Z4990 u12 12) u76 76),Z2048,Z2048⟩,⟨Z2769,Z6118,Z2769,Z2769⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z3773,Z7690,(R u45 (R u29 Z638 29) 45)⟩,⟨(R u93 Z1493 93),(R Z4520 u102 102),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u60 Z2256 60),(R Z5150 u106 106),(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨(R u49 Z2908 49),Z6514,(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3199,Z6831,(R u65 Z28 65)⟩,⟨(R u88 (R u84 Z1021 84) 88),(R Z4036 u72 72),(R u88 (R u84 Z1021 84) 88),(R u88 (R u84 Z1021 84) 88)⟩,⟨(R (R Z1763 u102 102) u106 106),(R Z4767 u72 72),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R u80 Z2474 80),Z5575,(R u80 Z2474 80),(R u80 Z2474 80)⟩⟩,⟨⟨Z218,Z3392,Z7082,Z218⟩,⟨(R u88 (R u84 Z1228 84) 88),Z4136,(R u88 (R u84 Z1228 84) 88),(R u88 (R u84 Z1228 84) 88)⟩,⟨(R Z1894 u39 39),(R (R Z4917 u12 12) u76 76),(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨(R u113 Z2612 113),(R Z5852 u106 106),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3633,Z7366,(R u65 Z446 65)⟩,⟨Z1390,Z4352,Z1390,Z1390⟩,⟨(R Z2133 u106 106),(R (R Z5010 u12 12) u76 76),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z2796,Z6214,Z2796,Z2796⟩⟩,⟨⟨(R u80 Z712 80),Z3827,Z7720,(R u80 Z712 80)⟩,⟨(R u29 Z1509 29),Z4583,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2303 45),Z5223,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z2963,Z6548,Z2963,Z2963⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3245,Z6863,(R u1 Z45 1)⟩,⟨(R u29 Z1057 29),(R (R Z4064 u12 12) u76 76),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1820,(R Z4814 u72 72),Z1820,Z1820⟩,⟨(R u113 Z2509 113),(R Z5633 u106 106),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z262,Z3458,Z7121,Z262⟩,⟨(R u93 Z1281 93),Z4182,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1948,(R (R Z4952 u12 12) u76 76),Z1948,Z1948⟩,⟨(R u84 Z2664 84),Z5976,(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z3674,Z7515,(R (R Z507 u76 76) u106 106)⟩,⟨Z1412,Z4402,Z1412,Z1412⟩,⟨Z2209,(R (R (R Z5037 u12 12) u76 76) u106 106),Z2209,Z2209⟩,⟨(R u103 Z2830 103),Z6368,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R u80 Z807 80),Z3875,(R Z7747 u64 64),(R u80 Z807 80)⟩,⟨(R u29 Z1557 29),(R Z4660 u106 106),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 Z2324 109),Z5299,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u60 Z3006 60),Z6596,(R u60 Z3006 60),(R u60 Z3006 60)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3310,Z6985,(R u1 Z92 1)⟩,⟨(R u88 Z1122 88),(R (R (R Z4085 u12 12) u76 76) u102 102),(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z1836,(R Z4847 u72 72),Z1836,Z1836⟩,⟨(R u49 Z2525 49),Z5698,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z303,Z3505,Z7149,Z303⟩,⟨Z1329,Z4216,Z1329,Z1329⟩,⟨(R u103 Z2021 103),(R (R (R Z4970 u12 12) u76 76) u102 102),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2737,Z6048,Z2737,Z2737⟩⟩,⟨⟨Z551,Z3733,Z7581,Z551⟩,⟨(R u29 Z1472 29),Z4450,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨Z2235,Z5088,Z2235,Z2235⟩,⟨Z2868,Z6418,Z2868,Z2868⟩⟩,⟨⟨Z883,(R Z3978 u72 72),(R Z7786 u64 64),Z883⟩,⟨Z1604,Z4695,Z1604,Z1604⟩,⟨(R u109 Z2359 109),Z5449,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3051,(R Z6649 u64 64),Z3051,Z3051⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u109 (R u93 Z3141 93) 109),Z6692,(R u1 Z11 1)⟩,⟨(R Z960 u20 20),(R (R Z4015 u72 72) u102 102),(R Z7831 u64 64),(R Z960 u20 20)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R (R Z4741 u12 12) u72 72) u76 76),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2435,Z5540,Z2435,Z2435⟩⟩,⟨⟨(R (R Z162 u12 12) u20 20),Z3339,(R Z7036 u64 64),(R (R Z162 u12 12) u20 20)⟩,⟨(R u88 Z1175 88),(R (R Z4114 u12 12) u76 76),(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨Z1861,(R Z4903 u72 72),Z1861,Z1861⟩,⟨(R u49 Z2578 49),Z5788,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R Z375 u16 16),Z3594,Z7312,(R Z375 u16 16)⟩,⟨Z1362,Z4318,Z1362,Z1362⟩,⟨(R u103 Z2061 103),(R (R (R Z4995 u12 12) u76 76) u106 106),(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨Z2778,Z6134,Z2778,Z2778⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z3799,Z7702,(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1497 93),Z4534,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R (R Z2289 u106 106) u124 124),(R Z5160 u102 102),(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,⟨(R u113 Z2928 113),Z6528,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3206,Z6840,(R u65 Z32 65)⟩,⟨(R u88 (R u84 Z1027 84) 88),(R Z4046 u72 72),(R u88 (R u84 Z1027 84) 88),(R u88 (R u84 Z1027 84) 88)⟩,⟨Z1789,(R Z4774 u72 72),Z1789,Z1789⟩,⟨(R u80 Z2479 80),Z5580,(R u80 Z2479 80),(R u80 Z2479 80)⟩⟩,⟨⟨(R u65 Z232 65),Z3399,Z7096,(R u65 Z232 65)⟩,⟨(R u88 (R u84 Z1234 84) 88),Z4151,(R u88 (R u84 Z1234 84) 88),(R u88 (R u84 Z1234 84) 88)⟩,⟨Z1927,(R (R Z4923 u12 12) u76 76),Z1927,Z1927⟩,⟨(R u113 Z2616 113),Z5858,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z459,Z3641,Z7370,Z459⟩,⟨Z1396,Z4364,Z1396,Z1396⟩,⟨Z2151,(R (R Z5015 u12 12) u76 76),Z2151,Z2151⟩,⟨Z2809,Z6244,Z2809,Z2809⟩⟩,⟨⟨(R Z745 u16 16),Z3832,(R Z7726 u64 64),(R Z745 u16 16)⟩,⟨(R u93 Z1529 93),(R Z4598 u102 102),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 Z2312 45),Z5234,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z2990,Z6564,Z2990,Z2990⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3260,Z6876,(R u65 Z65 65)⟩,⟨(R u93 Z1082 93),(R (R Z4070 u12 12) u76 76),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1824,(R Z4824 u72 72),Z1824,Z1824⟩,⟨(R u113 Z2513 113),Z5646,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z269,Z3464,Z7128,Z269⟩,⟨(R u93 Z1293 93),Z4187,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u103 Z2006 103),(R (R Z4956 u12 12) u76 76),(R u103 Z2006 103),(R u103 Z2006 103)⟩,⟨(R Z2675 u124 124),Z5996,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),Z3691,Z7539,(R (R Z511 u76 76) u106 106)⟩,⟨(R u60 Z1420 60),Z4416,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2217,(R (R Z5042 u12 12) u76 76),Z2217,Z2217⟩,⟨Z2835,Z6380,Z2835,Z2835⟩⟩,⟨⟨(R u80 (R (R Z825 u72 72) u76 76) 80),Z3879,Z7760,(R u80 (R (R Z825 u72 72) u76 76) 80)⟩,⟨(R u29 Z1567 29),(R Z4670 u106 106),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨Z2329,Z5305,Z2329,Z2329⟩,⟨Z3018,Z6602,Z3018,Z3018⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3314,Z6994,(R u1 Z102 1)⟩,⟨(R u88 Z1133 88),(R (R (R Z4094 u12 12) u76 76) u106 106),(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z1843,(R (R Z4852 u72 72) u106 106),Z1843,Z1843⟩,⟨(R u49 Z2530 49),(R Z5710 u106 106),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z317,Z3530,Z7156,Z317⟩,⟨Z1337,(R Z4226 u106 106),Z1337,Z1337⟩,⟨(R u103 Z2026 103),(R (R Z4975 u12 12) u76 76),(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨Z2746,Z6064,Z2746,Z2746⟩⟩,⟨⟨Z557,Z3741,Z7597,Z557⟩,⟨(R u29 Z1476 29),Z4470,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨Z2239,Z5096,Z2239,Z2239⟩,⟨(R u88 Z2875 88),Z6430,(R u88 Z2875 88),(R u88 Z2875 88)⟩⟩,⟨⟨Z908,(R Z3983 u72 72),Z7799,Z908⟩,⟨(R (R Z1629 u16 16) u64 64),Z4714,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u45 Z2383 45),Z5472,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R u60 Z3060 60),Z6654,(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3158,(R Z6708 u64 64),(R u65 Z20 65)⟩,⟨(R u84 Z970 84),(R (R Z4024 u72 72) u106 106),Z7844,(R u84 Z970 84)⟩,⟨Z1724,(R (R (R Z4746 u12 12) u72 72) u76 76),Z1724,Z1724⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z5552 u102 102) u106 106),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨(R (R Z166 u12 12) u20 20),Z3355,Z7055,(R (R Z166 u12 12) u20 20)⟩,⟨(R u88 Z1180 88),(R (R Z4118 u12 12) u76 76),(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨Z1865,(R (R Z4908 u12 12) u76 76),Z1865,Z1865⟩,⟨(R u49 Z2588 49),(R Z5802 u102 102),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u1 Z408 1),Z3614,Z7345,(R u1 Z408 1)⟩,⟨Z1374,Z4331,Z1374,Z1374⟩,⟨(R (R Z2082 u72 72) u102 102),(R (R Z5000 u12 12) u76 76),(R (R Z2082 u72 72) u102 102),(R (R Z2082 u72 72) u102 102)⟩,⟨(R Z2784 u102 102),Z6162,(R Z2784 u102 102),(R Z2784 u102 102)⟩⟩,⟨⟨(R Z693 u16 16),Z3813,Z7707,(R Z693 u16 16)⟩,⟨(R u29 Z1501 29),Z4548,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R (R Z2293 u76 76) u124 124),(R Z5176 u106 106),(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,⟨Z2942,Z6534,Z2942,Z2942⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3211,Z6848,(R u1 Z37 1)⟩,⟨(R u88 (R u84 Z1033 84) 88),(R (R Z4051 u12 12) u76 76),(R u88 (R u84 Z1033 84) 88),(R u88 (R u84 Z1033 84) 88)⟩,⟨Z1799,(R Z4782 u72 72),Z1799,Z1799⟩,⟨(R u49 Z2490 49),Z5593,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z247,Z3424,Z7100,Z247⟩,⟨(R u88 Z1242 88),(R Z4156 u102 102),(R u88 Z1242 88),(R u88 Z1242 88)⟩,⟨Z1936,(R (R Z4927 u12 12) u76 76),Z1936,Z1936⟩,⟨(R u60 Z2633 60),Z5874,(R u60 Z2633 60),(R u60 Z2633 60)⟩⟩,⟨⟨Z478,Z3649,(R Z7376 u64 64),Z478⟩,⟨Z1403,Z4374,Z1403,Z1403⟩,⟨Z2158,(R (R Z5020 u12 12) u76 76),Z2158,Z2158⟩,⟨(R u103 Z2816 103),Z6272,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨Z750,Z3858,(R Z7732 u64 64),Z750⟩,⟨(R u93 Z1533 93),(R Z4608 u102 102),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2316 109),Z5271,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R (R Z2996 u106 106) u124 124),(R Z6568 u64 64),(R (R Z2996 u106 106) u124 124),(R (R Z2996 u106 106) u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3293,Z6906,(R u65 Z69 65)⟩,⟨Z1101,(R (R Z4075 u12 12) u76 76),Z1101,Z1101⟩,⟨Z1828,(R Z4828 u72 72),Z1828,Z1828⟩,⟨(R u113 Z2517 113),Z5661,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z290,Z3489,Z7137,Z290⟩,⟨Z1310,Z4199,Z1310,Z1310⟩,⟨(R u103 Z2010 103),(R (R Z4961 u12 12) u76 76),(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u113 Z2708 113),Z6008,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z529,Z3712,Z7543,Z529⟩,⟨(R u84 Z1441 84),Z4428,(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨Z2222,(R (R Z5047 u12 12) u76 76),Z2222,Z2222⟩,⟨Z2846,Z6392,Z2846,Z2846⟩⟩,⟨⟨(R u80 (R (R Z829 u72 72) u76 76) 80),Z3883,Z7769,(R u80 (R (R Z829 u72 72) u76 76) 80)⟩,⟨(R u93 Z1582 93),Z4676,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u45 Z2333 45),Z5418,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3043,Z6620,Z3043,Z3043⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3318,(R Z7015 u64 64),(R u65 Z116 65)⟩,⟨Z1140,(R (R Z4098 u12 12) u76 76),Z1140,Z1140⟩,⟨Z1848,(R (R Z4859 u72 72) u102 102),Z1848,Z1848⟩,⟨(R u113 Z2550 113),(R Z5732 u106 106),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R Z326 u39 39),Z3536,Z7165,(R Z326 u39 39)⟩,⟨Z1346,Z4235,Z1346,Z1346⟩,⟨Z2030,(R (R Z4980 u12 12) u76 76),Z2030,Z2030⟩,⟨Z2751,Z6080,Z2751,Z2751⟩⟩,⟨⟨(R Z561 u76 76),Z3760,Z7606,(R Z561 u76 76)⟩,⟨(R u93 Z1485 93),Z4494,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2243,Z5101,Z2243,Z2243⟩,⟨(R u88 Z2882 88),Z6444,(R u88 Z2882 88),(R u88 Z2882 88)⟩⟩,⟨⟨(R u84 Z923 84),(R Z3992 u72 72),Z7805,(R u84 Z923 84)⟩,⟨(R u88 (R u80 Z1640 80) 88),Z4719,(R u88 (R u80 Z1640 80) 88),(R u88 (R u80 Z1640 80) 88)⟩,⟨(R u45 Z2395 45),Z5499,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨(R u60 Z3067 60),Z6668,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z3182 u64 64),(R Z6778 u64 64),(R u65 Z24 65)⟩,⟨Z988,(R Z4030 u72 72),Z988,Z988⟩,⟨(R (R Z1759 u102 102) u106 106),(R Z4751 u72 72),(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,⟨(R u80 Z2468 80),(R Z5566 u106 106),(R u80 Z2468 80),(R u80 Z2468 80)⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),Z3373,Z7060,(R (R Z189 u72 72) u76 76)⟩,⟨Z1186,Z4123,Z1186,Z1186⟩,⟨Z1869,(R (R (R Z4912 u12 12) u76 76) u102 102),Z1869,Z1869⟩,⟨(R u113 Z2602 113),(R Z5810 u102 102),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z429,Z3618,Z7362,Z429⟩,⟨Z1380,Z4346,Z1380,Z1380⟩,⟨(R u45 Z2095 45),(R (R (R Z5005 u12 12) u76 76) u106 106),(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨Z2789,Z6180,Z2789,Z2789⟩⟩,⟨⟨(R u80 Z708 80),Z3823,(R Z7711 u64 64),(R u80 Z708 80)⟩,⟨(R u29 Z1505 29),(R Z4563 u106 106),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2299 45),Z5192,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z2953,Z6541,Z2953,Z2953⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z3234 u64 64),(R Z6855 u64 64),(R u1 Z41 1)⟩,⟨Z1042,(R (R Z4056 u12 12) u76 76),Z1042,Z1042⟩,⟨Z1811,(R (R Z4804 u72 72) u102 102),Z1811,Z1811⟩,⟨(R u49 Z2505 49),Z5606,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z257,Z3452,(R Z7106 u64 64),Z257⟩,⟨(R u29 Z1255 29),Z4170,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1943,(R (R Z4932 u12 12) u76 76),Z1943,Z1943⟩,⟨(R u60 Z2645 60),Z5956,(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨(R Z483 u12 12),Z3654,Z7490,(R Z483 u12 12)⟩,⟨Z1408,(R Z4388 u102 102),Z1408,Z1408⟩,⟨Z2189,(R (R (R Z5025 u12 12) u76 76) u102 102),Z2189,Z2189⟩,⟨Z2822,(R Z6290 u64 64),Z2822,Z2822⟩⟩,⟨⟨(R u80 Z758 80),Z3866,(R Z7740 u64 64),(R u80 Z758 80)⟩,⟨Z1553,(R Z4618 u102 102),Z1553,Z1553⟩,⟨(R u109 Z2320 109),(R Z5280 u102 102),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u60 Z3002 60),Z6576,(R u60 Z3002 60),(R u60 Z3002 60)⟩⟩⟩,⟨⟨⟨Z88,Z3300,Z6914,Z88⟩,⟨(R Z1117 u24 24),(R (R Z4079 u12 12) u76 76),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1832,(R Z4839 u72 72),Z1832,Z1832⟩,⟨(R u113 Z2521 113),Z5670,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R (R Z297 u72 72) u102 102),Z3498,Z7141,(R (R Z297 u72 72) u102 102)⟩,⟨Z1322,Z4206,Z1322,Z1322⟩,⟨(R u103 Z2015 103),(R (R Z4966 u12 12) u76 76),(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R u113 Z2720 113),Z6020,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z535 u12 12),Z3718,Z7559,(R Z535 u12 12)⟩,⟨(R u29 Z1468 29),(R Z4443 u106 106),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2229,(R (R Z5053 u12 12) u76 76),Z2229,Z2229⟩,⟨(R (R Z2864 u24 24) u64 64),Z6408,(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z3899 u12 12) u76 76),Z7774,(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1592 93),Z4688,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u45 Z2337 45),Z5430,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R Z3047 u124 124),Z6634,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3324,(R Z7021 u64 64),(R u65 Z126 65)⟩,⟨Z1161,(R (R Z4102 u12 12) u76 76),Z1161,Z1161⟩,⟨Z1852,(R Z4867 u72 72),Z1852,Z1852⟩,⟨(R u113 Z2554 113),Z5743,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u103 Z344 103),Z3564,(R Z7247 u64 64),(R u103 Z344 103)⟩,⟨Z1353,Z4246,Z1353,Z1353⟩,⟨Z2044,(R (R Z4985 u12 12) u76 76),Z2044,Z2044⟩,⟨Z2756,(R Z6098 u64 64),Z2756,Z2756⟩⟩,⟨⟨Z618,Z3764,(R Z7617 u64 64),Z618⟩,⟨(R u93 Z1489 93),Z4508,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u60 Z2248 60),Z5122,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R u88 Z2886 88),Z6500,(R u88 Z2886 88),(R u88 Z2886 88)⟩⟩,⟨⟨Z927,(R Z4002 u72 72),(R Z7811 u64 64),Z927⟩,⟨(R u80 Z1651 80),Z4732,(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R u109 Z2411 109),Z5510,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨(R (R u60 Z3074 60) u64 64),Z6681,(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R u45 (R u29 Z3115 29) 45),(R Z6686 u64 64),(R u1 Z7 1)⟩,⟨(R Z957 u20 20),(R Z4011 u72 72),Z7824,(R Z957 u20 20)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R (R Z4738 u12 12) u72 72) u76 76),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z5531,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩⟩,⟨⟨Z139,Z3333,(R Z7030 u64 64),Z139⟩,⟨(R Z1171 u24 24),(R (R Z4107 u12 12) u76 76),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z1857,(R (R Z4887 u72 72) u106 106),Z1857,Z1857⟩,⟨Z2574,(R Z5760 u102 102),Z2574,Z2574⟩⟩,⟨⟨Z360,Z3585,Z7285,Z360⟩,⟨Z1358,Z4252,Z1358,Z1358⟩,⟨Z2049,(R (R Z4991 u12 12) u76 76),Z2049,Z2049⟩,⟨Z2771,Z6120,Z2771,Z2771⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z3774,(R Z7696 u64 64),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1494 93),(R Z4526 u106 106),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u60 Z2259 60),Z5155,(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨Z2916,Z6516,Z2916,Z2916⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3201,Z6832,(R u65 Z29 65)⟩,⟨(R u88 (R u84 Z1022 84) 88),(R Z4042 u72 72),(R u88 (R u84 Z1022 84) 88),(R u88 (R u84 Z1022 84) 88)⟩,⟨Z1765,(R Z4769 u72 72),Z1765,Z1765⟩,⟨(R u80 Z2476 80),Z5576,(R u80 Z2476 80),(R u80 Z2476 80)⟩⟩,⟨⟨(R u65 Z221 65),Z3393,Z7087,(R u65 Z221 65)⟩,⟨(R u88 Z1229 88),Z4138,(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨(R u109 (R u103 Z1911 103) 109),(R (R Z4919 u12 12) u76 76),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u113 Z2613 113),Z5853,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u65 Z447 65),Z3635,Z7367,(R u65 Z447 65)⟩,⟨Z1393,Z4354,Z1393,Z1393⟩,⟨Z2144,(R (R Z5011 u12 12) u76 76),Z2144,Z2144⟩,⟨Z2802,Z6224,Z2802,Z2802⟩⟩,⟨⟨(R u80 Z713 80),Z3828,(R Z7722 u64 64),(R u80 Z713 80)⟩,⟨(R u29 Z1510 29),Z4584,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2304 45),Z5229,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z2964,Z6550,Z2964,Z2964⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3254,Z6865,(R u65 Z62 65)⟩,⟨(R u93 Z1070 93),(R (R Z4066 u12 12) u76 76),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1821,(R Z4815 u72 72),Z1821,Z1821⟩,⟨(R u113 Z2510 113),Z5638,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z263,Z3460,Z7122,Z263⟩,⟨(R u93 Z1286 93),Z4183,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1949,(R (R Z4953 u12 12) u76 76),Z1949,Z1949⟩,⟨Z2666,Z5980,Z2666,Z2666⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),Z3675,(R Z7521 u64 64),(R (R Z508 u76 76) u106 106)⟩,⟨Z1413,Z4404,Z1413,Z1413⟩,⟨Z2210,(R (R (R Z5038 u12 12) u76 76) u106 106),Z2210,Z2210⟩,⟨Z2831,Z6370,Z2831,Z2831⟩⟩,⟨⟨(R u80 Z813 80),Z3876,Z7748,(R u80 Z813 80)⟩,⟨(R u29 Z1564 29),(R Z4666 u106 106),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2325 109),Z5301,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u60 Z3009 60),(R Z6598 u64 64),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z3311 u124 124),Z6987,(R u1 Z99 1)⟩,⟨(R u88 Z1124 88),(R (R (R Z4086 u12 12) u76 76) u102 102),(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨Z1837,(R Z4848 u72 72),Z1837,Z1837⟩,⟨(R u49 Z2526 49),Z5700,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z305,Z3506,Z7150,Z305⟩,⟨Z1330,(R Z4218 u102 102),Z1330,Z1330⟩,⟨(R u103 Z2022 103),(R (R (R Z4972 u12 12) u76 76) u106 106),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2742,Z6052,Z2742,Z2742⟩⟩,⟨⟨Z554,Z3735,Z7583,Z554⟩,⟨(R u29 Z1473 29),Z4452,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2236,Z5089,Z2236,Z2236⟩,⟨(R u88 Z2870 88),Z6420,(R u88 Z2870 88),(R u88 Z2870 88)⟩⟩,⟨⟨(R Z904 u20 20),(R Z3979 u72 72),Z7789,(R Z904 u20 20)⟩,⟨Z1606,Z4702,Z1606,Z1606⟩,⟨(R u109 Z2365 109),Z5452,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨(R u60 Z3054 60),(R Z6650 u64 64),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u109 (R u93 Z3147 93) 109),(R Z6700 u64 64),(R u1 Z16 1)⟩,⟨(R u84 Z967 84),(R (R Z4016 u72 72) u102 102),(R Z7832 u64 64),(R u84 Z967 84)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R (R (R Z4742 u12 12) u72 72) u76 76) u102 102),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2440,(R Z5542 u102 102),Z2440,Z2440⟩⟩,⟨⟨(R Z163 u12 12),Z3341,Z7040,(R Z163 u12 12)⟩,⟨(R u88 Z1177 88),(R (R Z4115 u12 12) u76 76),(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨Z1862,(R (R Z4904 u12 12) u76 76),Z1862,Z1862⟩,⟨(R u49 Z2579 49),(R (R Z5797 u102 102) u106 106),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z3595,Z7323,(R (R Z377 u16 16) u24 24)⟩,⟨Z1368,Z4322,Z1368,Z1368⟩,⟨(R u103 Z2062 103),(R (R Z4996 u12 12) u76 76),(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨(R Z2781 u102 102),Z6138,(R Z2781 u102 102),(R Z2781 u102 102)⟩⟩,⟨⟨Z671,Z3800,(R Z7704 u64 64),Z671⟩,⟨(R u93 Z1498 93),Z4538,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R (R Z2290 u76 76) u106 106),(R Z5164 u102 102),(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,⟨(R u113 Z2933 113),(R Z6529 u64 64),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3207,Z6841,(R u65 Z34 65)⟩,⟨(R u88 (R u84 Z1028 84) 88),(R Z4047 u72 72),(R u88 (R u84 Z1028 84) 88),(R u88 (R u84 Z1028 84) 88)⟩,⟨(R Z1791 u39 39),(R (R Z4775 u72 72) u102 102),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u80 Z2480 80),Z5583,(R u80 Z2480 80),(R u80 Z2480 80)⟩⟩,⟨⟨(R u65 Z233 65),Z3405,Z7097,(R u65 Z233 65)⟩,⟨(R u88 Z1236 88),Z4152,(R u88 Z1236 88),(R u88 Z1236 88)⟩,⟨Z1928,(R (R Z4924 u12 12) u76 76),Z1928,Z1928⟩,⟨(R u113 Z2617 113),Z5864,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z465,Z3642,Z7371,Z465⟩,⟨Z1400,Z4366,Z1400,Z1400⟩,⟨Z2153,(R (R Z5016 u12 12) u76 76),Z2153,Z2153⟩,⟨(R Z2810 u39 39),Z6252,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R Z746 u16 16),Z3833,Z7727,(R Z746 u16 16)⟩,⟨(R u93 Z1530 93),(R Z4602 u102 102),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2313 109),Z5242,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R (R Z2993 u106 106) u124 124),(R Z6565 u64 64),(R (R Z2993 u106 106) u124 124),(R (R Z2993 u106 106) u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3261,(R Z6877 u64 64),(R u65 Z66 65)⟩,⟨(R u93 Z1083 93),(R (R Z4071 u12 12) u76 76),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1825,(R Z4825 u72 72),Z1825,Z1825⟩,⟨(R u113 Z2514 113),Z5653,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z270,Z3465,Z7129,Z270⟩,⟨Z1304,Z4188,Z1304,Z1304⟩,⟨(R u103 Z2007 103),(R (R (R Z4957 u12 12) u76 76) u102 102),(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R u49 Z2682 49),Z5998,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z512,Z3707,Z7540,Z512⟩,⟨(R u60 Z1426 60),Z4418,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨Z2218,(R (R Z5043 u12 12) u76 76),Z2218,Z2218⟩,⟨Z2840,Z6382,Z2840,Z2840⟩⟩,⟨⟨(R u80 (R Z826 u76 76) 80),Z3880,Z7761,(R u80 (R Z826 u76 76) 80)⟩,⟨(R u29 Z1568 29),(R Z4671 u106 106),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u45 Z2330 45),Z5306,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3037,Z6604,Z3037,Z3037⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z3315 u124 124),(R Z7000 u64 64),(R u1 Z103 1)⟩,⟨(R u88 Z1134 88),(R (R (R Z4095 u12 12) u76 76) u106 106),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z1845,(R Z4855 u72 72),Z1845,Z1845⟩,⟨(R u49 Z2531 49),Z5716,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z321,Z3531,(R Z7157 u64 64),Z321⟩,⟨Z1342,(R Z4227 u106 106),Z1342,Z1342⟩,⟨(R u103 Z2027 103),(R (R Z4977 u12 12) u76 76),(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨Z2748,Z6070,Z2748,Z2748⟩⟩,⟨⟨Z558,Z3756,Z7598,Z558⟩,⟨(R u29 Z1477 29),Z4475,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2240,Z5097,Z2240,Z2240⟩,⟨(R u88 Z2876 88),Z6432,(R u88 Z2876 88),(R u88 Z2876 88)⟩⟩,⟨⟨(R u84 Z920 84),(R Z3984 u72 72),Z7800,(R u84 Z920 84)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z4715,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u45 Z2385 45),(R Z5475 u102 102),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R u60 Z3061 60),Z6656,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3179 u64 64),(R Z6712 u64 64),(R u65 Z21 65)⟩,⟨(R u84 Z971 84),(R Z4026 u72 72),Z7846,(R u84 Z971 84)⟩,⟨Z1735,(R (R (R Z4747 u12 12) u72 72) u76 76),Z1735,Z1735⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z5554 u102 102),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨(R (R Z167 u12 12) u20 20),Z3357,Z7057,(R (R Z167 u12 12) u20 20)⟩,⟨(R u88 Z1181 88),(R (R Z4119 u12 12) u76 76),(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨Z1866,(R (R Z4909 u12 12) u76 76),Z1866,Z1866⟩,⟨(R u49 Z2589 49),(R Z5806 u102 102),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u1 Z415 1),Z3615,Z7346,(R u1 Z415 1)⟩,⟨Z1375,Z4332,Z1375,Z1375⟩,⟨Z2083,(R (R Z5001 u12 12) u76 76),Z2083,Z2083⟩,⟨(R Z2785 u102 102),Z6164,(R Z2785 u102 102),(R Z2785 u102 102)⟩⟩,⟨⟨(R Z694 u16 16),Z3818,Z7708,(R Z694 u16 16)⟩,⟨(R u29 Z1502 29),Z4550,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R (R (R Z2294 u76 76) u106 106) u124 124),Z5182,(R (R (R Z2294 u76 76) u106 106) u124 124),(R (R (R Z2294 u76 76) u106 106) u124 124)⟩,⟨Z2946,Z6536,Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3229,Z6849,(R u1 Z38 1)⟩,⟨(R u88 (R u84 Z1034 84) 88),(R (R Z4052 u12 12) u76 76),(R u88 (R u84 Z1034 84) 88),(R u88 (R u84 Z1034 84) 88)⟩,⟨Z1800,(R Z4783 u72 72),Z1800,Z1800⟩,⟨(R u49 Z2493 49),(R Z5599 u102 102),(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨Z249,Z3427,Z7101,Z249⟩,⟨(R u88 (R u84 Z1245 84) 88),(R Z4163 u106 106),(R u88 (R u84 Z1245 84) 88),(R u88 (R u84 Z1245 84) 88)⟩,⟨Z1937,(R (R (R Z4928 u12 12) u76 76) u102 102),Z1937,Z1937⟩,⟨(R u60 Z2636 60),Z5935,(R u60 Z2636 60),(R u60 Z2636 60)⟩⟩,⟨⟨Z479,Z3651,(R Z7382 u64 64),Z479⟩,⟨Z1404,Z4375,Z1404,Z1404⟩,⟨Z2159,(R (R (R (R Z5022 u12 12) u76 76) u102 102) u106 106),Z2159,Z2159⟩,⟨Z2818,Z6274,Z2818,Z2818⟩⟩,⟨⟨(R u80 Z755 80),Z3860,Z7733,(R u80 Z755 80)⟩,⟨(R u93 Z1534 93),(R Z4614 u102 102),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2317 109),Z5272,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R (R Z2998 u106 106) u124 124),Z6570,(R (R Z2998 u106 106) u124 124),(R (R Z2998 u106 106) u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3294,Z6907,(R u65 Z70 65)⟩,⟨Z1102,(R (R Z4076 u12 12) u76 76),Z1102,Z1102⟩,⟨Z1829,(R (R Z4831 u72 72) u106 106),Z1829,Z1829⟩,⟨(R u113 Z2518 113),Z5662,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R Z294 u72 72),Z3491,Z7138,(R Z294 u72 72)⟩,⟨Z1315,Z4202,Z1315,Z1315⟩,⟨(R u103 Z2011 103),(R (R Z4962 u12 12) u76 76),(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨(R u113 Z2713 113),Z6010,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z530,Z3713,Z7544,Z530⟩,⟨(R u84 Z1444 84),Z4432,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨Z2223,(R (R Z5049 u12 12) u76 76),Z2223,Z2223⟩,⟨Z2852,Z6396,Z2852,Z2852⟩⟩,⟨⟨Z830,Z3884,Z7770,Z830⟩,⟨(R u93 Z1583 93),Z4679,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u45 Z2334 45),Z5419,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3044,(R Z6626 u64 64),Z3044,Z3044⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3319,Z7016,(R u65 Z117 65)⟩,⟨Z1146,(R (R Z4099 u12 12) u76 76),Z1146,Z1146⟩,⟨Z1849,(R (R Z4861 u72 72) u106 106),Z1849,Z1849⟩,⟨(R u113 Z2551 113),(R Z5736 u106 106),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z340,Z3538,(R Z7171 u64 64),Z340⟩,⟨Z1347,Z4238,Z1347,Z1347⟩,⟨Z2041,(R (R Z4981 u12 12) u76 76),Z2041,Z2041⟩,⟨Z2752,Z6082,Z2752,Z2752⟩⟩,⟨⟨(R Z562 u76 76),Z3761,Z7607,(R Z562 u76 76)⟩,⟨(R u93 Z1486 93),Z4498,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2244,Z5109,Z2244,Z2244⟩,⟨Z2883,(R Z6446 u64 64),Z2883,Z2883⟩⟩,⟨⟨(R u84 Z924 84),(R Z3994 u72 72),Z7806,(R u84 Z924 84)⟩,⟨(R u88 (R u80 Z1646 80) 88),Z4720,(R u88 (R u80 Z1646 80) 88),(R u88 (R u80 Z1646 80) 88)⟩,⟨(R u45 Z2398 45),Z5501,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨(R u60 Z3068 60),(R Z6672 u64 64),(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3183,Z6798,(R u65 Z25 65)⟩,⟨(R u88 (R u84 Z1016 84) 88),(R Z4032 u72 72),(R u88 (R u84 Z1016 84) 88),(R u88 (R u84 Z1016 84) 88)⟩,⟨(R (R Z1760 u102 102) u106 106),(R Z4754 u72 72),(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨(R u80 Z2470 80),(R Z5567 u106 106),(R u80 Z2470 80),(R u80 Z2470 80)⟩⟩,⟨⟨Z194,Z3375,Z7061,Z194⟩,⟨Z1190,Z4130,Z1190,Z1190⟩,⟨Z1870,(R (R (R Z4914 u12 12) u76 76) u106 106),Z1870,Z1870⟩,⟨(R u113 Z2603 113),(R Z5842 u106 106),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3619,Z7363,(R u65 Z434 65)⟩,⟨Z1382,Z4347,Z1382,Z1382⟩,⟨(R u109 Z2121 109),(R (R Z5006 u12 12) u76 76),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2791,Z6184,Z2791,Z2791⟩⟩,⟨⟨(R u80 Z709 80),Z3824,Z7715,(R u80 Z709 80)⟩,⟨(R u29 Z1506 29),(R Z4564 u106 106),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2300 45),Z5208,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u60 Z2958 60),Z6542,(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z3235 u64 64),Z6856,(R u1 Z42 1)⟩,⟨(R u29 Z1044 29),(R (R Z4061 u12 12) u76 76),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1815,(R Z4809 u72 72),Z1815,Z1815⟩,⟨(R u113 Z2506 113),Z5607,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z258,Z3454,Z7118,Z258⟩,⟨(R u29 Z1260 29),Z4174,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z1945,(R (R Z4933 u12 12) u76 76),Z1945,Z1945⟩,⟨(R Z2651 u20 20),Z5958,(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨Z491,Z3668,Z7492,Z491⟩,⟨Z1409,(R Z4394 u106 106),Z1409,Z1409⟩,⟨Z2197,(R (R (R Z5027 u12 12) u76 76) u102 102),Z2197,Z2197⟩,⟨(R u103 Z2823 103),(R Z6292 u64 64),(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R u80 Z759 80),Z3868,Z7741,(R u80 Z759 80)⟩,⟨(R u29 Z1554 29),(R Z4620 u102 102),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2321 109),(R Z5293 u106 106),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u60 Z3003 60),Z6580,(R u60 Z3003 60),(R u60 Z3003 60)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3304,Z6951,(R u1 Z89 1)⟩,⟨(R Z1118 u24 24),(R (R Z4080 u12 12) u76 76),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1833,(R (R Z4840 u72 72) u102 102),Z1833,Z1833⟩,⟨Z2522,Z5671,Z2522,Z2522⟩⟩,⟨⟨(R (R Z299 u72 72) u102 102),Z3500,Z7143,(R (R Z299 u72 72) u102 102)⟩,⟨Z1323,Z4210,Z1323,Z1323⟩,⟨(R u103 Z2016 103),(R (R Z4967 u12 12) u76 76),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2731,Z6024,Z2731,Z2731⟩⟩,⟨⟨(R Z536 u12 12),Z3719,(R Z7560 u64 64),(R Z536 u12 12)⟩,⟨(R u29 Z1469 29),(R Z4444 u106 106),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2230,(R (R Z5056 u12 12) u76 76),Z2230,Z2230⟩,⟨(R (R Z2865 u24 24) u64 64),Z6412,(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R (R Z3974 u12 12) u72 72) u76 76),(R Z7775 u64 64),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1593 93),Z4691,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u45 Z2338 45),Z5432,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R Z3048 u124 124),Z6636,(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3325,Z7024,(R u65 Z127 65)⟩,⟨Z1165,(R (R Z4103 u12 12) u76 76),Z1165,Z1165⟩,⟨Z1853,(R (R (R Z4869 u72 72) u102 102) u106 106),Z1853,Z1853⟩,⟨(R u113 Z2555 113),Z5748,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u103 Z346 103),Z3566,Z7265,(R u103 Z346 103)⟩,⟨Z1354,Z4247,Z1354,Z1354⟩,⟨Z2045,(R (R Z4986 u12 12) u76 76),Z2045,Z2045⟩,⟨Z2757,(R Z6100 u64 64),Z2757,Z2757⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z3765,Z7625,(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1490 93),Z4510,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u60 Z2250 60),Z5132,(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨Z2887,Z6504,Z2887,Z2887⟩⟩,⟨⟨Z928,(R Z4006 u72 72),Z7813,Z928⟩,⟨(R u88 (R u80 Z1652 80) 88),(R (R (R Z4733 u12 12) u72 72) u76 76),(R u88 (R u80 Z1652 80) 88),(R u88 (R u80 Z1652 80) 88)⟩,⟨(R u109 Z2412 109),Z5516,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨(R (R u60 Z3075 60) u64 64),Z6682,(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R u45 (R u29 Z3121 29) 45),(R Z6687 u64 64),(R u1 Z9 1)⟩,⟨(R Z958 u20 20),(R Z4012 u72 72),Z7825,(R Z958 u20 20)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R (R Z4739 u12 12) u72 72) u76 76),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R Z5533 u102 102),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩⟩,⟨⟨Z141,Z3335,Z7032,Z141⟩,⟨(R Z1172 u24 24),(R (R Z4108 u12 12) u76 76),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1858,(R Z4899 u72 72),Z1858,Z1858⟩,⟨Z2575,Z5784,Z2575,Z2575⟩⟩,⟨⟨Z366,Z3589,(R Z7286 u64 64),Z366⟩,⟨Z1359,Z4314,Z1359,Z1359⟩,⟨Z2050,(R (R Z4992 u12 12) u76 76),Z2050,Z2050⟩,⟨Z2773,Z6128,Z2773,Z2773⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z3793,Z7697,(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1495 93),(R Z4528 u106 106),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R Z2264 u12 12),(R (R Z5158 u102 102) u106 106),(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨(R u113 Z2921 113),Z6520,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3202,(R Z6838 u64 64),(R u65 Z30 65)⟩,⟨(R u84 Z1024 84),(R Z4043 u72 72),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨(R Z1787 u39 39),(R Z4770 u72 72),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u80 Z2477 80),Z5577,(R u80 Z2477 80),(R u80 Z2477 80)⟩⟩,⟨⟨(R u65 Z226 65),Z3395,Z7088,(R u65 Z226 65)⟩,⟨(R u88 Z1231 88),Z4146,(R u88 Z1231 88),(R u88 Z1231 88)⟩,⟨(R u109 (R u103 Z1912 103) 109),(R (R Z4920 u12 12) u76 76),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u113 Z2614 113),Z5855,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u65 Z452 65),Z3637,Z7368,(R u65 Z452 65)⟩,⟨Z1394,Z4356,Z1394,Z1394⟩,⟨Z2145,(R (R (R Z5012 u12 12) u76 76) u102 102),Z2145,Z2145⟩,⟨Z2805,Z6228,Z2805,Z2805⟩⟩,⟨⟨Z722,Z3829,Z7724,Z722⟩,⟨(R u93 Z1527 93),Z4587,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2305 45),Z5230,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z2965,Z6552,Z2965,Z2965⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3258,(R Z6868 u64 64),(R u65 Z63 65)⟩,⟨(R u93 Z1076 93),(R (R Z4067 u12 12) u76 76),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1822,(R (R Z4817 u72 72) u102 102),Z1822,Z1822⟩,⟨(R u113 Z2511 113),Z5643,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z267,Z3462,Z7126,Z267⟩,⟨(R u93 Z1287 93),Z4184,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1950,(R (R Z4954 u12 12) u76 76),Z1950,Z1950⟩,⟨(R u84 Z2670 84),Z5988,(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z3677,Z7523,(R (R Z509 u76 76) u106 106)⟩,⟨Z1414,Z4406,Z1414,Z1414⟩,⟨Z2211,(R (R (R Z5040 u12 12) u76 76) u106 106),Z2211,Z2211⟩,⟨(R u103 Z2832 103),Z6372,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R u80 Z819 80),Z3877,(R Z7753 u64 64),(R u80 Z819 80)⟩,⟨(R u29 Z1565 29),(R Z4667 u106 106),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2326 109),Z5302,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3012,(R Z6599 u64 64),Z3012,Z3012⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z3312 u124 124),Z6990,(R u1 Z100 1)⟩,⟨(R u88 Z1125 88),(R (R (R Z4087 u12 12) u76 76) u102 102),(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z1838,(R Z4849 u72 72),Z1838,Z1838⟩,⟨(R u49 Z2528 49),Z5701,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z306,Z3527,(R Z7151 u64 64),Z306⟩,⟨Z1335,(R Z4219 u102 102),Z1335,Z1335⟩,⟨(R u103 Z2024 103),(R (R Z4973 u12 12) u76 76),(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨Z2743,Z6060,Z2743,Z2743⟩⟩,⟨⟨Z555,Z3737,Z7585,Z555⟩,⟨(R u29 Z1474 29),Z4454,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2237,Z5090,Z2237,Z2237⟩,⟨Z2871,Z6424,Z2871,Z2871⟩⟩,⟨⟨(R Z906 u20 20),(R Z3980 u72 72),(R Z7795 u64 64),(R Z906 u20 20)⟩,⟨(R (R Z1627 u16 16) u24 24),Z4704,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R (R Z2381 u102 102) u106 106),(R Z5464 u102 102),(R (R Z2381 u102 102) u106 106),(R (R Z2381 u102 102) u106 106)⟩,⟨(R u60 Z3055 60),(R Z6651 u64 64),(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u109 (R u93 Z3150 93) 109),Z6704,(R u1 Z18 1)⟩,⟨(R u84 Z968 84),(R (R Z4022 u72 72) u106 106),Z7835,(R u84 Z968 84)⟩,⟨Z1712,(R (R (R (R Z4744 u12 12) u72 72) u76 76) u106 106),Z1712,Z1712⟩,⟨(R Z2456 u64 64),Z5546,(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨(R Z164 u20 20),Z3351,Z7046,(R Z164 u20 20)⟩,⟨(R u88 Z1178 88),(R (R Z4116 u12 12) u76 76),(R u88 Z1178 88),(R u88 Z1178 88)⟩,⟨Z1863,(R (R Z4906 u12 12) u76 76),Z1863,Z1863⟩,⟨(R u49 Z2586 49),(R (R Z5800 u102 102) u106 106),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z3596,Z7324,(R (R Z378 u16 16) u24 24)⟩,⟨Z1369,Z4326,Z1369,Z1369⟩,⟨(R u103 Z2064 103),(R (R Z4997 u12 12) u76 76),(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨Z2782,Z6148,Z2782,Z2782⟩⟩,⟨⟨Z688,Z3801,Z7705,Z688⟩,⟨(R u93 Z1499 93),Z4540,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R (R (R Z2291 u76 76) u106 106) u124 124),(R Z5172 u106 106),(R (R (R Z2291 u76 76) u106 106) u124 124),(R (R (R Z2291 u76 76) u106 106) u124 124)⟩,⟨(R u113 Z2934 113),(R Z6530 u64 64),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨Z35,Z3208,Z6842,Z35⟩,⟨(R u84 Z1029 84),(R Z4048 u72 72),(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨(R u103 Z1796 103),(R (R Z4777 u72 72) u106 106),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u80 Z2481 80),Z5586,(R u80 Z2481 80),(R u80 Z2481 80)⟩⟩,⟨⟨(R u65 Z239 65),Z3413,Z7098,(R u65 Z239 65)⟩,⟨(R u88 (R u84 Z1238 84) 88),(R Z4154 u102 102),(R u88 (R u84 Z1238 84) 88),(R u88 (R u84 Z1238 84) 88)⟩,⟨Z1930,(R (R Z4925 u12 12) u76 76),Z1930,Z1930⟩,⟨Z2626,Z5865,Z2626,Z2626⟩⟩,⟨⟨Z466,Z3644,Z7372,Z466⟩,⟨Z1401,Z4367,Z1401,Z1401⟩,⟨Z2156,(R (R Z5017 u12 12) u76 76),Z2156,Z2156⟩,⟨(R Z2813 u39 39),Z6260,(R Z2813 u39 39),(R Z2813 u39 39)⟩⟩,⟨⟨(R Z747 u16 16),Z3835,(R Z7729 u64 64),(R Z747 u16 16)⟩,⟨(R u93 Z1531 93),(R Z4606 u102 102),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2314 109),Z5252,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R Z2994 u124 124),(R Z6566 u64 64),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3263,(R Z6882 u64 64),(R u65 Z67 65)⟩,⟨Z1091,(R (R Z4072 u12 12) u76 76),Z1091,Z1091⟩,⟨Z1826,(R Z4826 u72 72),Z1826,Z1826⟩,⟨(R u113 Z2515 113),(R Z5654 u102 102),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z272,Z3467,Z7130,Z272⟩,⟨Z1307,Z4194,Z1307,Z1307⟩,⟨(R u103 Z2008 103),(R (R (R Z4959 u12 12) u76 76) u106 106),(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R u49 Z2694 49),Z6000,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z524,Z3708,Z7541,Z524⟩,⟨(R (R Z1434 u12 12) u20 20),Z4423,(R (R Z1434 u12 12) u20 20),(R (R Z1434 u12 12) u20 20)⟩,⟨Z2219,(R (R Z5045 u12 12) u76 76),Z2219,Z2219⟩,⟨Z2841,Z6384,Z2841,Z2841⟩⟩,⟨⟨(R u80 (R Z827 u72 72) 80),Z3881,(R Z7762 u64 64),(R u80 (R Z827 u72 72) 80)⟩,⟨(R u29 Z1569 29),(R Z4672 u106 106),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u45 Z2331 45),Z5309,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3038,Z6608,Z3038,Z3038⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z3316 u124 124),(R Z7008 u64 64),(R u1 Z104 1)⟩,⟨(R u88 Z1135 88),(R (R (R Z4096 u12 12) u76 76) u106 106),(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨Z1846,(R Z4857 u72 72),Z1846,Z1846⟩,⟨(R u49 Z2532 49),(R Z5721 u102 102),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R Z322 u39 39),Z3533,Z7161,(R Z322 u39 39)⟩,⟨Z1343,(R Z4228 u106 106),Z1343,Z1343⟩,⟨(R u103 Z2028 103),(R (R Z4978 u12 12) u76 76),(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨Z2749,Z6072,Z2749,Z2749⟩⟩,⟨⟨(R Z559 u76 76),Z3758,(R Z7604 u64 64),(R Z559 u76 76)⟩,⟨(R u29 Z1483 29),(R Z4478 u102 102),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨Z2241,Z5098,Z2241,Z2241⟩,⟨(R u88 Z2879 88),Z6436,(R u88 Z2879 88),(R u88 Z2879 88)⟩⟩,⟨⟨(R u84 Z921 84),(R Z3990 u72 72),Z7801,(R u84 Z921 84)⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),Z4716,(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u45 Z2386 45),(R Z5476 u102 102),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R u60 Z3062 60),Z6660,(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3180 u64 64),Z6766,(R u65 Z22 65)⟩,⟨(R u84 Z972 84),(R Z4027 u72 72),(R Z7847 u64 64),(R u84 Z972 84)⟩,⟨Z1736,(R (R (R Z4749 u12 12) u72 72) u76 76),Z1736,Z1736⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z5557 u102 102),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨(R u84 Z177 84),Z3359,Z7058,(R u84 Z177 84)⟩,⟨(R u88 Z1182 88),(R (R Z4120 u12 12) u76 76),(R u88 Z1182 88),(R u88 Z1182 88)⟩,⟨Z1867,(R (R Z4910 u12 12) u76 76),Z1867,Z1867⟩,⟨(R u49 Z2590 49),(R Z5807 u102 102),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u1 Z420 1),Z3616,Z7353,(R u1 Z420 1)⟩,⟨Z1376,(R Z4334 u102 102),Z1376,Z1376⟩,⟨(R u45 Z2084 45),(R (R Z5002 u12 12) u76 76),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R Z2786 u102 102),(R Z6166 u64 64),(R Z2786 u102 102),(R Z2786 u102 102)⟩⟩,⟨⟨(R Z695 u16 16),Z3820,Z7709,(R Z695 u16 16)⟩,⟨(R u29 Z1503 29),(R Z4554 u102 102),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2297 45),Z5183,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u60 Z2949 60),Z6538,(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z3232 u64 64),Z6850,(R u1 Z39 1)⟩,⟨(R u84 Z1035 84),(R (R Z4054 u12 12) u76 76),(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨(R u103 Z1808 103),(R Z4799 u72 72),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u49 Z2494 49),(R Z5601 u106 106),(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨Z250,Z3428,Z7104,Z250⟩,⟨(R u88 (R Z1251 u72 72) 88),(R Z4164 u106 106),(R u88 (R Z1251 u72 72) 88),(R u88 (R Z1251 u72 72) 88)⟩,⟨Z1939,(R (R (R Z4930 u12 12) u76 76) u106 106),Z1939,Z1939⟩,⟨(R u60 Z2639 60),Z5938,(R u60 Z2639 60),(R u60 Z2639 60)⟩⟩,⟨⟨(R Z480 u12 12),Z3652,Z7390,(R Z480 u12 12)⟩,⟨Z1406,Z4378,Z1406,Z1406⟩,⟨Z2160,(R (R (R Z5023 u12 12) u76 76) u102 102),Z2160,Z2160⟩,⟨(R u103 Z2819 103),Z6284,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R u80 Z756 80),Z3861,Z7734,(R u80 Z756 80)⟩,⟨(R u93 Z1535 93),(R Z4615 u102 102),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2318 109),(R (R Z5278 u102 102) u106 106),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z2999,Z6572,Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3298,Z6909,(R u65 Z71 65)⟩,⟨Z1114,(R (R Z4077 u12 12) u76 76),Z1114,Z1114⟩,⟨Z1830,(R Z4836 u72 72),Z1830,Z1830⟩,⟨(R u113 Z2519 113),(R Z5663 u102 102),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),Z3495,Z7139,(R (R Z295 u72 72) u102 102)⟩,⟨Z1316,Z4203,Z1316,Z1316⟩,⟨(R u103 Z2012 103),(R (R Z4964 u12 12) u76 76),(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R u113 Z2714 113),Z6012,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z531,Z3715,(R Z7545 u64 64),Z531⟩,⟨(R u84 Z1450 84),(R Z4434 u102 102),(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨Z2224,(R (R Z5050 u12 12) u76 76),Z2224,Z2224⟩,⟨(R Z2861 u64 64),(R Z6398 u64 64),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z3885,Z7771,(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1590 93),Z4680,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u45 Z2335 45),Z5426,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3045,(R Z6628 u64 64),Z3045,Z3045⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3320,Z7017,(R u65 Z118 65)⟩,⟨Z1148,(R (R Z4100 u12 12) u76 76),Z1148,Z1148⟩,⟨Z1850,(R Z4862 u72 72),Z1850,Z1850⟩,⟨(R u113 Z2552 113),(R Z5737 u106 106),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u103 Z341 103),Z3540,Z7207,(R u103 Z341 103)⟩,⟨Z1348,Z4239,Z1348,Z1348⟩,⟨Z2042,(R (R (R Z4982 u12 12) u76 76) u102 102),Z2042,Z2042⟩,⟨Z2754,Z6084,Z2754,Z2754⟩⟩,⟨⟨(R Z563 u76 76),Z3762,Z7610,(R Z563 u76 76)⟩,⟨(R u93 Z1487 93),Z4499,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u60 Z2245 60),Z5110,(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨(R u88 Z2884 88),(R Z6448 u64 64),(R u88 Z2884 88),(R u88 Z2884 88)⟩⟩,⟨⟨(R u84 Z925 84),(R Z3996 u72 72),(R Z7807 u64 64),(R u84 Z925 84)⟩,⟨(R u88 (R u80 Z1649 80) 88),Z4730,(R u88 (R u80 Z1649 80) 88),(R u88 (R u80 Z1649 80) 88)⟩,⟨(R u109 Z2409 109),Z5502,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨(R u60 Z3072 60),Z6674,(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3195,Z6809,(R u65 Z26 65)⟩,⟨(R u84 Z1019 84),(R Z4034 u72 72),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R Z1761 u102 102),(R Z4758 u72 72),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u80 Z2471 80),(R Z5571 u106 106),(R u80 Z2471 80),(R u80 Z2471 80)⟩⟩,⟨⟨(R u1 Z195 1),Z3382,Z7062,(R u1 Z195 1)⟩,⟨Z1193,Z4132,Z1193,Z1193⟩,⟨Z1871,(R (R Z4915 u12 12) u76 76),Z1871,Z1871⟩,⟨(R u113 Z2604 113),(R Z5843 u106 106),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3620,Z7364,(R u65 Z440 65)⟩,⟨Z1383,Z4350,Z1383,Z1383⟩,⟨(R u109 Z2122 109),(R (R Z5007 u12 12) u76 76),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2792,Z6192,Z2792,Z2792⟩⟩,⟨⟨(R u80 Z710 80),Z3825,Z7716,(R u80 Z710 80)⟩,⟨(R u29 Z1507 29),Z4568,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2301 45),Z5217,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u60 Z2959 60),Z6543,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3237,Z6857,(R u1 Z43 1)⟩,⟨(R u29 Z1050 29),(R (R Z4062 u12 12) u76 76),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1818,(R Z4811 u72 72),Z1818,Z1818⟩,⟨(R u113 Z2507 113),(R Z5608 u102 102),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z260,Z3455,Z7119,Z260⟩,⟨(R u29 Z1261 29),Z4175,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z1946,(R (R Z4935 u12 12) u76 76),Z1946,Z1946⟩,⟨Z2660,Z5960,Z2660,Z2660⟩⟩,⟨⟨Z502,Z3671,Z7493,Z502⟩,⟨Z1410,(R Z4396 u106 106),Z1410,Z1410⟩,⟨Z2198,(R (R (R Z5028 u12 12) u76 76) u102 102),Z2198,Z2198⟩,⟨(R u103 Z2827 103),Z6352,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨Z776,Z3873,Z7742,Z776⟩,⟨(R u29 Z1555 29),(R Z4652 u106 106),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2322 109),(R Z5297 u106 106),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u60 Z3004 60),Z6582,(R u60 Z3004 60),(R u60 Z3004 60)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3305,(R Z6970 u64 64),(R u1 Z90 1)⟩,⟨(R Z1119 u24 24),(R (R Z4083 u12 12) u76 76),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1834,(R (R Z4842 u72 72) u106 106),Z1834,Z1834⟩,⟨(R u49 Z2523 49),(R Z5675 u102 102),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z300,Z3501,Z7145,Z300⟩,⟨Z1324,Z4212,Z1324,Z1324⟩,⟨(R u103 Z2019 103),(R (R Z4968 u12 12) u76 76),(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2734,(R Z6028 u64 64),Z2734,Z2734⟩⟩,⟨⟨(R Z537 u12 12),Z3722,(R Z7565 u64 64),(R Z537 u12 12)⟩,⟨(R u29 Z1470 29),Z4446,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2231,Z5067,Z2231,Z2231⟩,⟨(R (R Z2866 u24 24) u64 64),Z6414,(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R (R Z3975 u12 12) u72 72) u76 76),Z7776,(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1594 93),Z4692,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u45 Z2339 45),Z5438,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R Z3049 u124 124),Z6644,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3327,(R Z7026 u64 64),(R u65 Z128 65)⟩,⟨Z1167,(R (R Z4104 u12 12) u76 76),Z1167,Z1167⟩,⟨Z1854,(R (R Z4872 u72 72) u102 102),Z1854,Z1854⟩,⟨(R u113 Z2556 113),(R (R Z5754 u102 102) u106 106),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R Z347 u72 72),Z3572,Z7267,(R Z347 u72 72)⟩,⟨Z1355,Z4248,Z1355,Z1355⟩,⟨Z2046,(R (R Z4987 u12 12) u76 76),Z2046,Z2046⟩,⟨Z2762,Z6106,Z2762,Z2762⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z3767,(R Z7631 u64 64),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1491 93),Z4516,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2253,Z5136,Z2253,Z2253⟩,⟨Z2893,Z6508,Z2893,Z2893⟩⟩,⟨⟨Z934,(R Z4007 u72 72),(R Z7816 u64 64),Z934⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R (R Z4734 u12 12) u72 72) u76 76),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z5521,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨(R (R u60 Z3077 60) u64 64),Z6683,(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37305 ok37305)

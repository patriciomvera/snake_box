import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1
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
private def s34937 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 16443662549) (lf 135256305746036) (lf 57349)) (node (lf 972861642219094152) (lf 1008893184392585246) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 135802102669463) (lf 7896125283639350624284) (lf 135802102669463) (lf 135802102669463)) (node (lf 1761367) (lf 13154607172) (lf 1761367) (lf 1761367))) (node (node (lf 13355901063) (lf 3277079) (lf 13355901063) (lf 13355901063)) (node (lf 30239724216359) (lf 918844280247222339) (lf 30239724216359) (lf 30239724216359)) (node (lf 1564735) (lf 95668786282536) (lf 1564735) (lf 1564735)) (node (lf 1810643) (lf 118756383326216) (lf 1810643) (lf 1810643))) (node (node (lf 7527046286980976582788) (lf 3293509) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 1417261) (lf 7084360451406527102992) (lf 1417261) (lf 1417261)) (node (lf 127008023060679) (lf 8265006131814288850990) (lf 127008023060679) (lf 127008023060679)) (node (lf 7315693605) (lf 1044931879969292300) (lf 7315693605) (lf 7315693605))) (node (node (lf 117108257235077) (lf 3211649) (lf 117108257235077) (lf 117108257235077)) (node (lf 106114751733905) (lf 7896071238244798824472) (lf 106114751733905) (lf 106114751733905)) (node (lf 1958091) (lf 123158187999296) (lf 1958091) (lf 1958091)) (node (lf 13429734148749316948012) (lf 891795198181949462) (lf 13429734148749316948012) (lf 13429734148749316948012)))) (node (node (node (lf 1597575) (lf 1007731) (lf 972874287676063782) (lf 1597575)) (node (lf 10478164998020038606860) (lf 810742501865848876) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 31339772813337) (lf 7084324430306089467934) (lf 31339772813337) (lf 31339772813337)) (node (lf 135804116164807) (lf 882795697320525860) (lf 135804116164807) (lf 135804116164807))) (node (node (lf 84122371432583) (lf 3178789) (lf 84122371432583) (lf 84122371432583)) (node (lf 8486322021408760414342) (lf 14228676692) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1564831) (lf 123156577386536) (lf 1564831) (lf 1564831)) (node (lf 1843421) (lf 747672313524437000) (lf 1843421) (lf 1843421))) (node (node (lf 11745222795) (lf 3539285) (lf 11745222795) (lf 11745222795)) (node (lf 130304007577765) (lf 7822338300747308433424) (lf 130304007577765) (lf 130304007577765)) (node (lf 57730333745161) (lf 100067638165556) (lf 57730333745161) (lf 57730333745161)) (node (lf 7986815079) (lf 108861181181966) (lf 7986815079) (lf 7986815079))) (node (node (lf 47832446984211) (lf 878307490654584856) (lf 47832446984211) (lf 47832446984211)) (node (lf 1482805) (lf 131951596797976) (lf 1482805) (lf 1482805)) (node (lf 1646737) (lf 131955623329876) (lf 1646737) (lf 1646737)) (node (lf 8855504637150434525356) (lf 127554489745446) (lf 8855504637150434525356) (lf 8855504637150434525356)))) (node (node (node (lf 4630683653) (lf 3162371) (lf 891820490170613828) (lf 4630683653)) (node (lf 104464276209814) (lf 878307492130979886) (lf 104464276209814) (lf 104464276209814)) (node (lf 106115288703145) (lf 7084369466302363254814) (lf 106115288703145) (lf 106115288703145)) (node (lf 53332287332425) (lf 891820488761327684) (lf 53332287332425) (lf 53332287332425))) (node (node (lf 1006739467) (lf 3506477) (lf 1006739467) (lf 1006739467)) (node (lf 128104447402149) (lf 83572547584016) (lf 128104447402149) (lf 128104447402149)) (node (lf 581699) (lf 7527136367765052981292) (lf 581699) (lf 581699)) (node (lf 1585337444088922200) (lf 8707836055084459556872) (lf 1585337444088922200) (lf 1585337444088922200))) (node (node (lf 97316510998665) (lf 3440993) (lf 97316510998665) (lf 97316510998665)) (node (lf 97318524510375) (lf 6641539518842936737816) (lf 97318524510375) (lf 97318524510375)) (node (lf 128106595131529) (lf 8855446060660679245876) (lf 128106595131529) (lf 128106595131529)) (node (lf 16577781927) (lf 90169885884436) (lf 16577781927) (lf 16577781927))) (node (node (lf 118208171532423) (lf 878307490923020316) (lf 118208171532423) (lf 118208171532423)) (node (lf 101716973740181) (lf 7084324429206577840156) (lf 101716973740181) (lf 101716973740181)) (node (lf 16309182611) (lf 9395462156) (lf 16309182611) (lf 16309182611)) (node (lf 16040911023) (lf 108863999754296) (lf 16040911023) (lf 16040911023)))) (node (node (node (lf 2617319431) (lf 3293449) (lf 8560262136579375169606) (lf 2617319431)) (node (lf 88255274414891845003001860) (lf 12080144436) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1007679) (lf 8855392005370522796062) (lf 1007679) (lf 1007679)) (node (lf 1008925627905638600) (lf 630578723212591112) (lf 1008925627905638600) (lf 1008925627905638600))) (node (node (lf 112710479093899) (lf 3359035) (lf 112710479093899) (lf 112710479093899)) (node (lf 128105521160329) (lf 7822131135164449013776) (lf 128105521160329) (lf 128105521160329)) (node (lf 117111747289221) (lf 8855446056262632734764) (lf 117111747289221) (lf 117111747289221)) (node (lf 1925351) (lf 91268860657676) (lf 1925351) (lf 1925351))) (node (node (lf 46731190542357) (lf 3285391) (lf 46731190542357) (lf 46731190542357)) (node (lf 8781505959783715618958) (lf 7895990173451506008088) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 12249124504285601153092) (lf 8855401025763917086774) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 8855486620552901755048) (lf 1044916486001197076) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 48929945329673) (lf 774708756708950046) (lf 48929945329673) (lf 48929945329673)) (node (lf 31339772698647) (lf 7896017197248293535772) (lf 31339772698647) (lf 31339772698647)) (node (lf 121510599237829) (lf 747682760227078164) (lf 121510599237829) (lf 121510599237829)) (node (lf 16175145137) (lf 130855172161606) (lf 16175145137) (lf 16175145137))))) (node (node (node (node (lf 548871) (lf 16443416757) (lf 8560036937906308562980) (lf 548871)) (node (lf 972878684850651272) (lf 10603749406) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 105015642742935) (lf 8265096193911231774748) (lf 105015642742935) (lf 105015642742935)) (node (lf 65426915254295) (lf 15570526312) (lf 65426915254295) (lf 65426915254295))) (node (node (lf 13745036271623) (lf 3522841) (lf 13745036271623) (lf 13745036271623)) (node (lf 88859811120682653817520134) (lf 13423370312) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 4228309039) (lf 100066832859176) (lf 4228309039) (lf 4228309039)) (node (lf 1728667) (lf 9127854088) (lf 1728667) (lf 1728667))) (node (node (lf 25840603766799) (lf 3227975) (lf 25840603766799) (lf 25840603766799)) (node (lf 11068316684945203691532) (lf 8264952072126085890064) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 15503777927) (lf 7822338317239982850094) (lf 15503777927) (lf 15503777927)) (node (lf 15906709733) (lf 972854493916626956) (lf 15906709733) (lf 15906709733))) (node (node (lf 117110136348821) (lf 918823943845543952) (lf 117110136348821) (lf 117110136348821)) (node (lf 8855301943827497320616) (lf 8265042148516679974936) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 1958031) (lf 117661166649416) (lf 1958031) (lf 1958031)) (node (lf 132507057873069) (lf 11812503588) (lf 132507057873069) (lf 132507057873069)))) (node (node (node (lf 1335443) (lf 1999084) (lf 8560172046994641551398) (lf 1335443)) (node (lf 990878240020267148) (lf 918828892922937388) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 35737953542185) (lf 8855211861385427648542) (lf 35737953542185) (lf 35737953542185)) (node (lf 1108004270019068102) (lf 828753601303609382) (lf 1108004270019068102) (lf 1108004270019068102))) (node (node (lf 92919001325701) (lf 3309861) (lf 92919001325701) (lf 92919001325701)) (node (lf 22542605918217) (lf 15033172035) (lf 22542605918217) (lf 22542605918217)) (node (lf 11806492703664705601592) (lf 7084333445201925619756) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 14832803997) (lf 972874285662797832) (lf 14832803997) (lf 14832803997))) (node (node (lf 11745353871) (lf 3539287) (lf 11745353871) (lf 11745353871)) (node (lf 1062946280693907620) (lf 8855401004873196158992) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 110514274869385) (lf 7822320306140008218676) (lf 110514274869385) (lf 110514274869385)) (node (lf 7449927719) (lf 130851414065166) (lf 7449927719) (lf 7449927719))) (node (node (lf 87421443301523) (lf 10201096216) (lf 87421443301523) (lf 87421443301523)) (node (lf 64324987412517) (lf 7084261378811794538524) (lf 64324987412517) (lf 64324987412517)) (node (lf 16174915785) (lf 698139315229851656) (lf 16174915785) (lf 16174915785)) (node (lf 16175194347) (lf 11141120038) (lf 16175194347) (lf 16175194347)))) (node (node (node (lf 11074084997) (lf 3227907) (lf 1044953872617767000) (lf 11074084997)) (node (lf 319523) (lf 954858789453594670) (lf 319523) (lf 319523)) (node (lf 7084382990303170461848) (lf 8855256897381701435422) (lf 7084382990303170461848) (lf 7084382990303170461848)) (node (lf 12691792317210438565912) (lf 107760730464324) (lf 12691792317210438565912) (lf 12691792317210438565912))) (node (node (lf 11476787339) (lf 3457327) (lf 11476787339) (lf 11476787339)) (node (lf 101716168335497) (lf 6641530507245635469328) (lf 101716168335497) (lf 101716168335497)) (node (lf 1630403) (lf 8855301941074556616748) (lf 1630403) (lf 1630403)) (node (lf 843877) (lf 8781713103371979554824) (lf 843877) (lf 843877))) (node (node (lf 792713258540826760) (lf 3539297) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 97318524477583) (lf 7895918115857467949080) (lf 97318524477583) (lf 97318524477583)) (node (lf 128107668906121) (lf 7896071254737473241142) (lf 128107668906121) (lf 128107668906121)) (node (lf 62129453998121) (lf 107762072190996) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 7896026205551489900690) (lf 918841536836894748) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 134702322573461) (lf 8264916049926136627228) (lf 134702322573461) (lf 134702322573461)) (node (lf 48933972254741) (lf 96767426265100) (lf 48933972254741) (lf 48933972254741)) (node (lf 62129856946281) (lf 130854232637496) (lf 62129856946281) (lf 62129856946281)))) (node (node (node (lf 4764852231) (lf 3293455) (lf 8707908156658962727000) (lf 4764852231)) (node (lf 125905692598437) (lf 12215148598) (lf 125905692598437) (lf 125905692598437)) (node (lf 1564843) (lf 117658348077086) (lf 1564843) (lf 1564843)) (node (lf 1008925627771322520) (lf 8707529810309797806088) (lf 1008925627771322520) (lf 1008925627771322520))) (node (node (lf 95118293082253) (lf 3506491) (lf 95118293082253) (lf 95118293082253)) (node (lf 8560118005452542083208) (lf 8264898028930557345808) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 8412634141899923931268) (lf 7527082325669036064814) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1990891) (lf 108861046964236) (lf 1990891) (lf 1990891))) (node (node (lf 83418980840614172431630340) (lf 3195253) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 97318524526737) (lf 6715425574329711493144) (lf 97318524526737) (lf 97318524526737)) (node (lf 12249124504285601103884) (lf 109964048269376) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 7449976939) (lf 101165136543766) (lf 7449976939) (lf 7449976939))) (node (node (lf 10330573028832560988168) (lf 819741998096760862) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 93694038668630720082395158) (lf 7527091322972686172188) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 119311307415701) (lf 81372450611220) (lf 119311307415701) (lf 119311307415701)) (node (lf 7852679219) (lf 129756868477016) (lf 7852679219) (lf 7852679219))))) (node (node (node (node (lf 1106053) (lf 1684411689229664310) (lf 972874287541846052) (lf 1106053)) (node (lf 1286299) (lf 878297596123529256) (lf 1286299) (lf 1286299)) (node (lf 9076653869361651925158) (lf 117658213859356) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 103367511432038939215151126) (lf 16509747227) (lf 103367511432038939215151126) (lf 103367511432038939215151126))) (node (node (lf 40133852274697) (lf 3473693) (lf 40133852274697) (lf 40133852274697)) (node (lf 100616656707719) (lf 1080976071694614604) (lf 100616656707719) (lf 100616656707719)) (node (lf 12953575599) (lf 8855337967672552390696) (lf 12953575599) (lf 12953575599)) (node (lf 6510321749) (lf 8560027915313891016712) (lf 6510321749) (lf 6510321749))) (node (node (lf 9731956875) (lf 3391821) (lf 9731956875) (lf 9731956875)) (node (lf 11068532865973856010252) (lf 8855256889685120040976) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 57729259987013) (lf 8265096203806836424750) (lf 57729259987013) (lf 57729259987013)) (node (lf 16443613413) (lf 82472901722126) (lf 16443613413) (lf 16443613413))) (node (node (lf 7822230220957885309074) (lf 1008885487811190800) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 8855301943827363070096) (lf 112160387203096) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 16040648847) (lf 8265096220299510841420) (lf 16040648847) (lf 16040648847)) (node (lf 16175177957) (lf 127554355527716) (lf 16175177957) (lf 16175177957)))) (node (node (node (lf 872488965) (lf 16577847487) (lf 972868787567788070) (lf 872488965)) (node (lf 1302559) (lf 1080958479508570156) (lf 1302559) (lf 1302559)) (node (lf 11511025036863824265240) (lf 7895990176750040891422) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 1108003719927611542) (lf 1044926383417786406) (lf 1108003719927611542) (lf 1108003719927611542))) (node (node (lf 110512261243017) (lf 3227943) (lf 110512261243017) (lf 110512261243017)) (node (lf 57727112241161) (lf 16107724912) (lf 57727112241161) (lf 57727112241161)) (node (lf 106115691389105) (lf 7084360466799689891884) (lf 106115691389105) (lf 106115691389105)) (node (lf 6510338135) (lf 7969876220142187741192) (lf 6510338135) (lf 6510338135))) (node (node (lf 149534722342924) (lf 3359067) (lf 149534722342924) (lf 149534722342924)) (node (lf 1433647) (lf 5829873772398985314328) (lf 1433647) (lf 1433647)) (node (lf 128107668906183) (lf 7896125296833490157620) (lf 128107668906183) (lf 128107668906183)) (node (lf 16040927463) (lf 828759097989333006) (lf 16040927463) (lf 16040927463))) (node (node (lf 100615985504407) (lf 756694358065217564) (lf 100615985504407) (lf 100615985504407)) (node (lf 64325255864341) (lf 8855148809891132719132) (lf 64325255864341) (lf 64325255864341)) (node (lf 16175079569) (lf 747682759421771784) (lf 16175079569) (lf 16175079569)) (node (lf 132507192058031) (lf 14496956504) (lf 132507192058031) (lf 132507192058031)))) (node (node (node (lf 13221601413) (lf 3326211) (lf 118759068008536) (lf 13221601413)) (node (lf 1466531) (lf 1008913530592428078) (lf 1466531) (lf 1466531)) (node (lf 864792845495894168) (lf 8265006123018195828766) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 119311441764505) (lf 118757658722392) (lf 119311441764505) (lf 119311441764505))) (node (node (lf 42334217674763) (lf 3506485) (lf 42334217674763) (lf 42334217674763)) (node (lf 97318121808009) (lf 7822122127965194256400) (lf 97318121808009) (lf 97318121808009)) (node (lf 46734412161093) (lf 7822338316140471222316) (lf 46734412161093) (lf 46734412161093)) (node (lf 843843) (lf 1107960283714732040) (lf 843843) (lf 843843))) (node (node (lf 12013707411) (lf 3178857) (lf 12013707411) (lf 12013707411)) (node (lf 131403519221903) (lf 8264898033328603856920) (lf 131403519221903) (lf 131403519221903)) (node (lf 15772262603) (lf 7822338321638029361206) (lf 15772262603) (lf 15772262603)) (node (lf 13282128667113555558440) (lf 129752305074196) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 1253401) (lf 1008892084880957468) (lf 1253401) (lf 1253401)) (node (lf 134702322458773) (lf 7527055294175667142684) (lf 134702322458773) (lf 134702322458773)) (node (lf 102762089264516544363790356) (lf 10403037198) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1657395039200723052) (lf 118760409858116) (lf 1657395039200723052) (lf 1657395039200723052)))) (node (node (node (lf 9597689991) (lf 3457297) (lf 1071975467160813656) (lf 9597689991)) (node (lf 125906229502117) (lf 900827140743299136) (lf 125906229502117) (lf 125906229502117)) (node (lf 1400987) (lf 6420241649148895789096) (lf 1400987) (lf 1400987)) (node (lf 1007709) (lf 7305586267904576503816) (lf 1007709) (lf 1007709))) (node (node (lf 112710479093893) (lf 3408193) (lf 112710479093893) (lf 112710479093893)) (node (lf 3154485291) (lf 6715389541134645952528) (lf 3154485291) (lf 3154485291)) (node (lf 12027736550504451858498) (lf 7084369475098456277038) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 1990819) (lf 130851279847436) (lf 1990819) (lf 1990819))) (node (node (lf 117108257235091) (lf 3211639) (lf 117108257235091) (lf 117108257235091)) (node (lf 132503030849705) (lf 98966247473176) (lf 132503030849705) (lf 132503030849705)) (node (lf 14832738501) (lf 112163071557696) (lf 14832738501) (lf 14832738501)) (node (lf 16040943787) (lf 127553416003606) (lf 16040943787) (lf 16040943787))) (node (node (lf 119307280507029) (lf 900827138461597726) (lf 119307280507029) (lf 119307280507029)) (node (lf 93696104730989123407757334) (lf 7822284264148849655836) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 134705007206549) (lf 1044920335768289302) (lf 134705007206549) (lf 134705007206549)) (node (lf 16443662515) (lf 14496563288) (lf 16443662515) (lf 16443662515))))) (node (node (node (node (lf 1597573) (lf 16577781975) (lf 972867688056160292) (lf 1597573)) (node (lf 1286173) (lf 1008898686447255592) (lf 1286173) (lf 1286173)) (node (lf 9076653868811560468630) (lf 8264898036627138740254) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 119311441748119) (lf 1048699) (lf 119311441748119) (lf 119311441748119))) (node (node (lf 79791760605864921497911300) (lf 3408159) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 127005875364007) (lf 1008922871206674499) (lf 127005875364007) (lf 127005875364007)) (node (lf 12819292319) (lf 112161460944936) (lf 12819292319) (lf 12819292319)) (node (lf 6241820701) (lf 6789149491433807593480) (lf 6241820701) (lf 6241820701))) (node (node (lf 10671497359) (lf 3539277) (lf 10671497359) (lf 10671497359)) (node (lf 95119232770189) (lf 8265006115321614434320) (lf 95119232770189) (lf 95119232770189)) (node (lf 57729259986953) (lf 8855446057362144362542) (lf 57729259986953) (lf 57729259986953)) (node (lf 16443547813) (lf 91268994875406) (lf 16443547813) (lf 16443547813))) (node (node (lf 1237015) (lf 13087408144) (lf 1237015) (lf 1237015)) (node (lf 16308936883) (lf 8265105198911463276568) (lf 16308936883) (lf 16308936883)) (node (lf 1974477) (lf 123158993305676) (lf 1974477) (lf 1974477)) (node (lf 132507057627309) (lf 11812519974) (lf 132507057627309) (lf 132507057627309)))) (node (node (node (lf 1409392645) (lf 1949886) (lf 972878686393663544) (lf 1409392645)) (node (lf 10551960982613777399822) (lf 810743601377476654) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 101717107974297) (lf 7527082316872943042590) (lf 101717107974297) (lf 101717107974297)) (node (lf 48934106603545) (lf 972878684984377400) (lf 48934106603545) (lf 48934106603545))) (node (node (lf 7379454317793297612932) (lf 3375405) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 57728185999369) (lf 6641512492847125954576) (lf 57728185999369) (lf 57728185999369)) (node (lf 12953567408) (lf 7527091331768779194412) (lf 12953567408) (lf 12953567408)) (node (lf 12987084341976450695256) (lf 7969885227341442498568) (lf 12987084341976450695256) (lf 12987084341976450695256))) (node (node (lf 9731956877) (lf 3539291) (lf 9731956877) (lf 9731956877)) (node (lf 61026049777679) (lf 7895909108658213191704) (lf 61026049777679) (lf 61026049777679)) (node (lf 15638012101) (lf 8265096207105371308084) (lf 15638012101) (lf 15638012101)) (node (lf 16577847527) (lf 972855593428254734) (lf 16577847527) (lf 16577847527))) (node (node (lf 118209782161559) (lf 819740898585133084) (lf 118209782161559) (lf 118209782161559)) (node (lf 93091568025198314593337380) (lf 8855193845887406506012) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 16309199059) (lf 1044920334828765192) (lf 16309199059) (lf 16309199059)) (node (lf 1958123) (lf 16376004724) (lf 1958123) (lf 1958123)))) (node (node (node (lf 7231862348606289805445) (lf 3514795) (lf 8560262135479863541828) (lf 7231862348606289805445)) (node (lf 55528894341157) (lf 13087653934) (lf 55528894341157) (lf 55528894341157)) (node (lf 499755) (lf 7822338308443889827870) (lf 499755) (lf 499755)) (node (lf 123709622493385) (lf 127553751744616) (lf 123709622493385) (lf 123709622493385))) (node (node (lf 42334217805837) (lf 3473719) (lf 42334217805837) (lf 42334217805837)) (node (lf 128104447385737) (lf 6715326490739862650896) (lf 128104447385737) (lf 128104447385737)) (node (lf 117111747322053) (lf 7896161321232462676012) (lf 117111747322053) (lf 117111747322053)) (node (lf 1925349) (lf 81373255860236) (lf 1925349) (lf 1925349))) (node (node (lf 7748434236364146507923) (lf 3342697) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 7010555477762724118670) (lf 7822194189957278826520) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1679437) (lf 8265096208204882935862) (lf 1679437) (lf 1679437)) (node (lf 128108474212521) (lf 972874286468104212) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 31337759301641) (lf 10940022812) (lf 31337759301641) (lf 31337759301641)) (node (lf 1098977826827436180) (lf 6715425576528734748700) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 134704738771155) (lf 828747553117241358) (lf 134704738771155) (lf 134704738771155)) (node (lf 132507192074417) (lf 13154385988) (lf 132507192074417) (lf 132507192074417)))) (node (node (node (lf 10134610055) (lf 3227925) (lf 9003074085033454960744) (lf 10134610055)) (node (lf 8412490009117514285188) (lf 954868679756505152) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 4362575901) (lf 6715398561528040243240) (lf 4362575901) (lf 4362575901)) (node (lf 778267) (lf 11812274184) (lf 778267) (lf 778267))) (node (node (lf 7526974222789667537028) (lf 3547567) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 11745452171) (lf 6715398548333900709904) (lf 11745452171) (lf 11745452171)) (node (lf 12027736550504384708614) (lf 100067235512366) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7047258181) (lf 792723703766220812) (lf 7047258181) (lf 7047258181))) (node (node (lf 86321931657349) (lf 3187075) (lf 86321931657349) (lf 86321931657349)) (node (lf 97318390276241) (lf 100065759117336) (lf 97318390276241) (lf 97318390276241)) (node (lf 121509793800333) (lf 8265105220901695832128) (lf 121509793800333) (lf 121509793800333)) (node (lf 62129722466349) (lf 7305658333195195957270) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 101715094446217) (lf 954852741804097566) (lf 101715094446217) (lf 101715094446217)) (node (lf 105015777091751) (lf 105563585773596) (lf 105015777091751) (lf 105015777091751)) (node (lf 9003002018649834406036) (lf 1441947) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 2007157) (lf 135255768875116) (lf 2007157) (lf 2007157)))))) (node (node (node (node (node (lf 155653) (lf 16443662517) (lf 16509829238) (lf 155653)) (node (lf 972878684850667668) (lf 1008913529518686238) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 100617327796375) (lf 8265060165114212745244) (lf 100617327796375) (lf 100617327796375)) (node (lf 48934106587207) (lf 13154345028) (lf 48934106587207) (lf 48934106587207))) (node (node (lf 13356032135) (lf 3326231) (lf 13356032135) (lf 13356032135)) (node (lf 56628540203047) (lf 1080973874818842696) (lf 56628540203047) (lf 56628540203047)) (node (lf 4362592311) (lf 8264952085320225423400) (lf 4362592311) (lf 4362592311)) (node (lf 1810635) (lf 127552476479496) (lf 1810635) (lf 1810635))) (node (node (lf 1171471) (lf 3342661) (lf 1171471) (lf 1171471)) (node (lf 24741897609229) (lf 7379508356586416799760) (lf 24741897609229) (lf 24741897609229)) (node (lf 118210990497927) (lf 8855301942174068244526) (lf 118210990497927) (lf 118210990497927)) (node (lf 7852564549) (lf 1062946278478807052) (lf 7852564549) (lf 7852564549))) (node (node (lf 117110136316053) (lf 684626312694005776) (lf 117110136316053) (lf 117110136316053)) (node (lf 132504104607913) (lf 8265006119719660945432) (lf 132504104607913) (lf 132504104607913)) (node (lf 1663119) (lf 131954281152576) (lf 1663119) (lf 1663119)) (node (lf 13429720636300764741676) (lf 9076770944255903072278) (lf 13429720636300764741676) (lf 13429720636300764741676)))) (node (node (node (lf 1204363) (lf 1007723) (lf 1044931881714122790) (lf 1204363)) (node (lf 85837127663780156267462668) (lf 864785697394393132) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 35737953558569) (lf 7822194193255813709854) (lf 35737953558569) (lf 35737953558569)) (node (lf 118211661586583) (lf 891802896575283236) (lf 118211661586583) (lf 118211661586583))) (node (node (lf 92918464454791) (lf 3195173) (lf 92918464454791) (lf 92918464454791)) (node (lf 8486322024707295297670) (lf 14362001475) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1581121) (lf 131952670539816) (lf 1581121) (lf 1581121)) (node (lf 15101304989) (lf 828759097586679816) (lf 15101304989) (lf 15101304989))) (node (node (lf 96217938911367) (lf 3359063) (lf 96217938911367) (lf 96217938911367)) (node (lf 130304007577741) (lf 8265060158517142978576) (lf 130304007577741) (lf 130304007577741)) (node (lf 13490512069) (lf 7896071253637961613364) (lf 13490512069) (lf 13490512069)) (node (lf 7047274567) (lf 118756785979406) (lf 7047274567) (lf 7047274567))) (node (node (lf 47832447049751) (lf 918817891968114712) (lf 47832447049751) (lf 47832447049751)) (node (lf 31339638579237) (lf 6346391615862070296604) (lf 31339638579237) (lf 31339638579237)) (node (lf 1974497) (lf 123159664394326) (lf 1974497) (lf 1974497)) (node (lf 1957999) (lf 129753513033766) (lf 1957999) (lf 1957999)))) (node (node (node (lf 4630814725) (lf 3187075) (lf 972885283463430212) (lf 4630814725)) (node (lf 104464276209806) (lf 900815593925050414) (lf 104464276209806) (lf 104464276209806)) (node (lf 106115288703129) (lf 7527091324072197799966) (lf 106115288703129) (lf 106115288703129)) (node (lf 53332287332377) (lf 891820486613844036) (lf 53332287332377) (lf 53332287332377))) (node (node (lf 9597722763) (lf 3522861) (lf 9597722763) (lf 9597722763)) (node (lf 101716705222823) (lf 5829873768000938803216) (lf 101716705222823) (lf 101716705222823)) (node (lf 614467) (lf 7822284272944942678060) (lf 614467) (lf 614467)) (node (lf 1585337444088905816) (lf 972852294893371400) (lf 1585337444088905816) (lf 1585337444088905816))) (node (node (lf 9731940489) (lf 3473761) (lf 9731940489) (lf 9731940489)) (node (lf 97318524510351) (lf 6715326495137909162008) (lf 97318524510351) (lf 97318524510351)) (node (lf 15638143177) (lf 123157382692916) (lf 15638143177) (lf 15638143177)) (node (lf 15503777959) (lf 91269397528596) (lf 15503777959) (lf 15503777959))) (node (node (lf 118209782210711) (lf 900827138327379996) (lf 118209782210711) (lf 118209782210711)) (node (lf 134702591025331) (lf 7527046286976412385308) (lf 134702591025331) (lf 134702591025331)) (node (lf 8929188018558074372242) (lf 10403020812) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16040911023) (lf 118759604551736) (lf 16040911023) (lf 16040911023)))) (node (node (node (lf 4764803079) (lf 3326217) (lf 972886379753832518) (lf 4764803079)) (node (lf 88255274414894044026257412) (lf 13087703092) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 417835) (lf 116558836432926) (lf 417835) (lf 417835)) (node (lf 1008925627905638552) (lf 78074452492296) (lf 1008925627905638552) (lf 1008925627905638552))) (node (node (lf 112711552835723) (lf 3391803) (lf 112711552835723) (lf 112711552835723)) (node (lf 6789194545579406164104) (lf 86871082516496) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 125908377182341) (lf 123156845821996) (lf 125908377182341) (lf 125908377182341)) (node (lf 1990887) (lf 11812306956) (lf 1990887) (lf 1990887))) (node (node (lf 46732801155093) (lf 3457393) (lf 46732801155093) (lf 46732801155093)) (node (lf 8781505959233624260750) (lf 8264925054926368129048) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12249052438445024641036) (lf 117659958689846) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 1049465172316979368) (lf 90170020102166) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 48932092846101) (lf 783715955963707422) (lf 48932092846101) (lf 48932092846101)) (node (lf 65424767508519) (lf 8264952078723155656732) (lf 65424767508519) (lf 65424767508519)) (node (lf 134705007239381) (lf 96767426330644) (lf 134705007239381) (lf 134705007239381)) (node (lf 1085498367919587504) (lf 135253218738246) (lf 1085498367919587504) (lf 1085498367919587504))))) (node (node (node (node (lf 155659) (lf 134705544077493) (lf 8707610890496253411364) (lf 155659)) (node (lf 237595) (lf 13087522846) (lf 237595) (lf 237595)) (node (lf 135802505322663) (lf 8855392004271011168284) (lf 135802505322663) (lf 135802505322663)) (node (lf 65426780905495) (lf 15838961772) (lf 65426780905495) (lf 65426780905495))) (node (node (lf 22541129293831) (lf 3375389) (lf 22541129293831) (lf 22541129293831)) (node (lf 88859811120685952352403462) (lf 954875276826345539) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 4228309023) (lf 8265006128515753967656) (lf 4228309023) (lf 4228309023)) (node (lf 1663131) (lf 6125057697579801018376) (lf 1663131) (lf 1663131))) (node (node (lf 9961448974183116652550) (lf 3260743) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 11068532865973856059428) (lf 98965710602256) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 8486466154191170060422) (lf 7896125293534955274286) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16443580645) (lf 8707908114877520871436) (lf 16443580645) (lf 16443580645))) (node (node (lf 117110136283269) (lf 954842291477438480) (lf 117110136283269) (lf 117110136283269)) (node (lf 8855234388183685070992) (lf 109961363914776) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 16040681671) (lf 123158724870216) (lf 16040681671) (lf 16040681671)) (node (lf 15906726093) (lf 101166076067876) (lf 15906726093) (lf 15906726093)))) (node (node (node (lf 1597587) (lf 1999068) (lf 7969885243834116915238) (lf 1597587)) (node (lf 120956816408724) (lf 954857684640227372) (lf 120956816408724) (lf 120956816408724)) (node (lf 35737953542169) (lf 94568603549726) (lf 35737953542169) (lf 35737953542169)) (node (lf 972895731106496662) (lf 882796796832153638) (lf 972895731106496662) (lf 972895731106496662))) (node (node (lf 110511187370117) (lf 3326245) (lf 110511187370117) (lf 110511187370117)) (node (lf 57727112241189) (lf 15033983072) (lf 57727112241189) (lf 57727112241189)) (node (lf 1441222253865320508) (lf 7822203208151649861676) (lf 1441222253865320508) (lf 1441222253865320508)) (node (lf 1810637) (lf 1044931879700856840) (lf 1810637) (lf 1810637))) (node (node (lf 6420178585566483398790) (lf 3178841) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 1062946280693907596) (lf 117657408552976) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 14564270279) (lf 7896107282434980642868) (lf 14564270279) (lf 14564270279)) (node (lf 7986798663) (lf 134149948997646) (lf 7986798663) (lf 7986798663))) (node (node (lf 100615582834835) (lf 13087473688) (lf 100615582834835) (lf 100615582834835)) (node (lf 33538930286629) (lf 7526983236581629083676) (lf 33538930286629) (lf 33538930286629)) (node (lf 13758963857) (lf 698140414741495816) (lf 13758963857) (lf 13758963857)) (node (lf 132507192090799) (lf 12349472824) (lf 132507192090799) (lf 132507192090799)))) (node (node (node (lf 13221568645) (lf 3285391) (lf 1062968271127281752) (lf 13221568645)) (node (lf 1351843) (lf 954858784151855150) (lf 1351843) (lf 1351843)) (node (lf 864792845495992488) (lf 100066161770526) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 12691760790363645214744) (lf 972886381565771846) (lf 12691760790363645214744) (lf 12691760790363645214744))) (node (node (lf 13624270987) (lf 3375413) (lf 13624270987) (lf 13624270987)) (node (lf 128105521160359) (lf 6715317483540607893520) (lf 128105521160359) (lf 128105521160359)) (node (lf 1663171) (lf 105564659515436) (lf 1663171) (lf 1663171)) (node (lf 876645) (lf 9003074032256896827400) (lf 876645) (lf 876645))) (node (node (lf 1543675923) (lf 3162467) (lf 1543675923) (lf 1543675923)) (node (lf 131403519221927) (lf 8264852997332330070040) (lf 131403519221927) (lf 131403519221927)) (node (lf 8560262138234951729288) (lf 8265006136212335362102) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 13282160193960349040712) (lf 108861583835156) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 7896026202252887867526) (lf 954852741669879836) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 101716973625493) (lf 94568469331996) (lf 101716973625493) (lf 101716973625493)) (node (lf 64327403610133) (lf 828747552983023628) (lf 64327403610133) (lf 64327403610133)) (node (lf 70926084202605) (lf 135252279214136) (lf 70926084202605) (lf 70926084202605)))) (node (node (node (lf 2617434119) (lf 3375377) (lf 1044953869396541528) (lf 2617434119)) (node (lf 99517145063557) (lf 12214362166) (lf 99517145063557) (lf 99517145063557)) (node (lf 1564827) (lf 8855446048566051340318) (lf 1564827) (lf 1564827)) (node (lf 778333) (lf 666607520231620616) (lf 778333) (lf 778333))) (node (node (lf 112710479126669) (lf 3522875) (lf 112710479126669) (lf 112710479126669)) (node (lf 8560118009301034123400) (lf 92368640737296) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 8412670170696942895236) (lf 8264952088618760306734) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1925315) (lf 118756651761676) (lf 1925315) (lf 1925315))) (node (node (lf 83418980840616371656237060) (lf 3277173) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 132503030849709) (lf 7379508360984463310872) (lf 132503030849709) (lf 132503030849709)) (node (lf 13758980293) (lf 7822338327135587500096) (lf 13758980293) (lf 13758980293)) (node (lf 16040960235) (lf 107762206408726) (lf 16040960235) (lf 16040960235))) (node (node (lf 10330573028832560971784) (lf 864780749256523806) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 93696104730989123407855654) (lf 8264961085922410414108) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 134704738771093) (lf 81372451397652) (lf 134704738771093) (lf 134704738771093)) (node (lf 111830139851395719213236274) (lf 130856380121176) (lf 111830139851395719213236274) (lf 111830139851395719213236274))))) (node (node (node (node (lf 1138821) (lf 13798700558169410289718) (lf 1044931881579905060) (lf 1138821)) (node (lf 1302683) (lf 864783498371137576) (lf 1302683) (lf 1302683)) (node (lf 9076653869361651925142) (lf 123155772080156) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 103367511432038939215052822) (lf 16510050422) (lf 103367511432038939215052822) (lf 103367511432038939215052822))) (node (node (lf 40134926016521) (lf 3490077) (lf 40134926016521) (lf 40134926016521)) (node (lf 127005875314855) (lf 13691543628) (lf 127005875314855) (lf 127005875314855)) (node (lf 12953575583) (lf 109962437656616) (lf 12953575583) (lf 12953575583)) (node (lf 6510321741) (lf 8707601867903835865096) (lf 6510321741) (lf 6510321741))) (node (node (lf 87420906365063) (lf 3440973) (lf 87420906365063) (lf 87420906365063)) (node (lf 97318390292645) (lf 100065222246416) (lf 97318390292645) (lf 97318390292645)) (node (lf 40136939708425) (lf 116559910174766) (lf 40136939708425) (lf 40136939708425)) (node (lf 15906676933) (lf 792716007318929422) (lf 15906676933) (lf 15906676933))) (node (node (lf 7822230218758660702340) (lf 1080953530431176720) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 3691421747) (lf 7896161310237346398232) (lf 3691421747) (lf 3691421747)) (node (lf 130855441318030) (lf 116561923440716) (lf 130855441318030) (lf 130855441318030)) (node (lf 132507057823917) (lf 129753378816036) (lf 132507057823917) (lf 132507057823917)))) (node (node (node (lf 1409359877) (lf 2015470) (lf 8707908129171172032550) (lf 1409359877)) (node (lf 10551816850382935736334) (lf 11544059948) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 11511056563710617518104) (lf 8264925058224903012382) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 1777753) (lf 108863463579718) (lf 1777753) (lf 1777753))) (node (node (lf 6198790635083801870468) (lf 3260711) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 31338833158153) (lf 5756068777307456864272) (lf 31338833158153) (lf 31338833158153)) (node (lf 106115624272048) (lf 8264952087519248678956) (lf 106115624272048) (lf 106115624272048)) (node (lf 6510338079) (lf 8560172030501967134728) (lf 6510338079) (lf 6510338079))) (node (node (lf 149534722342920) (lf 3391835) (lf 149534722342920) (lf 149534722342920)) (node (lf 25841409253391) (lf 6346382606463792283672) (lf 25841409253391) (lf 25841409253391)) (node (lf 119310502125705) (lf 8265060178308352278580) (lf 119310502125705) (lf 119310502125705)) (node (lf 16577798375) (lf 972874286065451022) (lf 16577798375) (lf 16577798375))) (node (node (lf 118208171548823) (lf 774708756574732316) (lf 118208171548823) (lf 118208171548823)) (node (lf 64325524299813) (lf 86871887822876) (lf 64325524299813) (lf 64325524299813)) (node (lf 1080987069563076752) (lf 828747552714588168) (lf 1080987069563076752) (lf 1080987069563076752)) (node (lf 1974511) (lf 15570698344) (lf 1974511) (lf 1974511)))) (node (node (node (lf 11074183301) (lf 3350935) (lf 9076770962947600744504) (lf 11074183301)) (node (lf 1351717) (lf 1080959579020197934) (lf 1351717) (lf 1351717)) (node (lf 864792845361676440) (lf 8855301933377975222302) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 123709622509769) (lf 118755846742104) (lf 123709622509769) (lf 123709622509769))) (node (node (lf 24740957921293) (lf 3359031) (lf 24740957921293) (lf 24740957921293)) (node (lf 128104984289445) (lf 8264843985735028801552) (lf 128104984289445) (lf 128104984289445)) (node (lf 46734412128261) (lf 7896125292435443646508) (lf 46734412128261) (lf 46734412128261)) (node (lf 942147) (lf 78074720927756) (lf 942147) (lf 942147))) (node (node (lf 14161191059) (lf 3211625) (lf 14161191059) (lf 14161191059)) (node (lf 96218744414351) (lf 92369177608216) (lf 96218744414351) (lf 96218744414351)) (node (lf 13758980235) (lf 7896125297933001785398) (lf 13758980235) (lf 13758980235)) (node (lf 13282160193960348811304) (lf 135249863294996) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 13745439023113) (lf 1008913529384468508) (lf 13745439023113) (lf 13745439023113)) (node (lf 828761849185206420) (lf 8264925057125391384604) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 102762974726248130400632852) (lf 9530466318) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 132507192107241) (lf 127556503011396) (lf 132507192107241) (lf 132507192107241)))) (node (node (node (lf 10134560903) (lf 3522833) (lf 1098997064925085784) (lf 10134560903)) (node (lf 125905692565637) (lf 918839888039215168) (lf 125905692565637) (lf 125905692565637)) (node (lf 104465551409306) (lf 6641602578033813061672) (lf 104465551409306) (lf 104465551409306)) (node (lf 778323) (lf 675614719486377992) (lf 778323) (lf 778323))) (node (node (lf 112711552835717) (lf 3473729) (lf 112711552835717) (lf 112711552835717)) (node (lf 11745468587) (lf 7084324422609508073488) (lf 11745468587) (lf 11745468587)) (node (lf 12027664485213765386246) (lf 7896026214343152943150) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 8929278100447367282850) (lf 134149814779916) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 99516339626131) (lf 3252619) (lf 99516339626131) (lf 99516339626131)) (node (lf 106114751783057) (lf 7084369463003828371480) (lf 106114751783057) (lf 106114751783057)) (node (lf 15906480325) (lf 7896161332227578953792) (lf 15906480325) (lf 15906480325)) (node (lf 1071986469458493610) (lf 129752439291926) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 101715094462601) (lf 918823944785068062) (lf 101715094462601) (lf 101715094462601)) (node (lf 101717107957927) (lf 7896071240443822080028) (lf 101717107957927) (lf 101717107957927)) (node (lf 134704470204565) (lf 11007123492) (lf 134704470204565) (lf 134704470204565)) (node (lf 16577880275) (lf 129757942218856) (lf 16577880275) (lf 16577880275))))) (node (node (node (node (lf 1138823) (lf 16577781943) (lf 8707908128071660404772) (lf 1138823)) (node (lf 10478020865789331144716) (lf 11275624488) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 1515577) (lf 8855193846986918133790) (lf 1515577) (lf 1515577)) (node (lf 135804250415303) (lf 747687708499165220) (lf 135804250415303) (lf 135804250415303))) (node (node (lf 79791760605869319544422404) (lf 3440927) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 6715398561535624495238) (lf 1080980466318344259) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1564855) (lf 116559507521576) (lf 1564855) (lf 1564855)) (node (lf 6241755165) (lf 7305658325498614562824) (lf 6241755165) (lf 6241755165))) (node (node (lf 11745239183) (lf 3375445) (lf 11745239183) (lf 11745239183)) (node (lf 130303739125925) (lf 8855301925681393827856) (lf 130303739125925) (lf 130303739125925)) (node (lf 57730333745221) (lf 123156980039726) (lf 57730333745221) (lf 57730333745221)) (node (lf 15369543845) (lf 11812323342) (lf 15369543845) (lf 15369543845))) (node (node (lf 30238650343447) (lf 734172511369134104) (lf 30238650343447) (lf 30238650343447)) (node (lf 12282388627) (lf 8855401009271242670104) (lf 12282388627) (lf 12282388627)) (node (lf 1679505) (lf 131955086458956) (lf 1679505) (lf 1679505)) (node (lf 15906676941) (lf 101166210285606) (lf 15906676941) (lf 15906676941)))) (node (node (node (lf 2483134469) (lf 16510730430) (lf 1044936280431722552) (lf 2483134469)) (node (lf 105014031999119) (lf 819750800632234030) (lf 105014031999119) (lf 105014031999119)) (node (lf 106115288719529) (lf 8264952079822667284510) (lf 106115288719529) (lf 106115288719529)) (node (lf 53332287348809) (lf 1044936279022436408) (lf 53332287348809) (lf 53332287348809))) (node (node (lf 7379454317793767399558) (lf 3391789) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 97318121824421) (lf 6715299469142098378768) (lf 97318121824421) (lf 97318121824421)) (node (lf 12953518256) (lf 7896026213243641315372) (lf 12953518256) (lf 12953518256)) (node (lf 1585320401457348696) (lf 8560181037701221892104) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 97316511015049) (lf 3318163) (lf 97316511015049) (lf 97316511015049)) (node (lf 11142112669538808283150) (lf 8855139800492854706200) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 13490495625) (lf 8855392017465150701620) (lf 13490495625) (lf 13490495625)) (node (lf 16040911047) (lf 8707908115977032499214) (lf 16040911047) (lf 16040911047))) (node (node (lf 100615985488019) (lf 878301993364799516) (lf 100615985488019) (lf 100615985488019)) (node (lf 93091568025198314593337364) (lf 92369446043676) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14295916691) (lf 1098963530357309448) (lf 14295916691) (lf 14295916691)) (node (lf 16040943791) (lf 16510222454) (lf 16040943791) (lf 16040943791)))) (node (node (node (lf 1105927) (lf 3547567) (lf 972885280242204740) (lf 1105927)) (node (lf 88253503491431971867082756) (lf 878307492533633076) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1007677) (lf 7896125284738862252062) (lf 1007677) (lf 1007677)) (node (lf 123709622493337) (lf 76974940848136) (lf 123709622493337) (lf 123709622493337))) (node (node (lf 86321394720907) (lf 3178809) (lf 86321394720907) (lf 86321394720907)) (node (lf 101716705222793) (lf 7084261372214724771856) (lf 101716705222793) (lf 101716705222793)) (node (lf 125907840344261) (lf 116559775957036) (lf 125907840344261) (lf 125907840344261)) (node (lf 1990885) (lf 666609719254876172) (lf 1990885) (lf 1990885))) (node (node (lf 1220629) (lf 3178861) (lf 1220629) (lf 1220629)) (node (lf 8781505959783715651750) (lf 7895981166252251250712) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 42336231399437) (lf 8855392018564662329398) (lf 42336231399437) (lf 42336231399437)) (node (lf 132506789159081) (lf 8707836061681529323540) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 48929945346057) (lf 10469531676) (lf 48929945346057) (lf 48929945346057)) (node (lf 1098979476296204436) (lf 7084360458003596869660) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 119311307530389) (lf 1044920335231418382) (lf 119311307530389) (lf 119311307530389)) (node (lf 16175177961) (lf 118760544075846) (lf 16175177961) (lf 16175177961)))) (node (node (node (lf 11208351879) (lf 3277077) (lf 1099005861018108008) (lf 11208351879)) (node (lf 8412526037914533249156) (lf 12886237248) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 4094074925) (lf 7527055300772736909352) (lf 4094074925) (lf 4094074925)) (node (lf 680011) (lf 101164197019656) (lf 680011) (lf 680011))) (node (node (lf 7527046280383705464964) (lf 3178821) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 15772016811) (lf 7084333429808762830864) (lf 15772016811) (lf 15772016811)) (node (lf 14430052551) (lf 7527136368864564609070) (lf 14430052551) (lf 14430052551)) (node (lf 7047258149) (lf 792724803277864972) (lf 7047258149) (lf 7047258149))) (node (node (lf 99516339658901) (lf 3219847) (lf 99516339658901) (lf 99516339658901)) (node (lf 132503030833321) (lf 7379562404179991855128) (lf 132503030833321) (lf 132503030833321)) (node (lf 130305886822541) (lf 8855401031261475225664) (lf 130305886822541) (lf 130305886822541)) (node (lf 59930162339885) (lf 7969741119849947774998) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 119307280490633) (lf 954849988058832926) (lf 119307280490633) (lf 119307280490633)) (node (lf 105015777091735) (lf 7822320292945868685340) (lf 105015777091735) (lf 105015777091735)) (node (lf 9002984002601856041108) (lf 1441915) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1675403390463279156) (lf 15838740588) (lf 1675403390463279156) (lf 1675403390463279156)))))) (node (node (node (node (node (lf 548869) (lf 16443547861) (lf 792724804888477732) (lf 548869)) (node (lf 7969822186296669536392) (lf 1080953531370700830) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 135801968418983) (lf 112160655638556) (lf 135801968418983) (lf 135801968418983)) (node (lf 65426915254343) (lf 13288824902) (lf 65426915254343) (lf 65426915254343))) (node (node (lf 7305658333200028598407) (lf 3424537) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 88858040197222780681601030) (lf 13423108168) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 4362592303) (lf 98967321215016) (lf 4362592303) (lf 4362592303)) (node (lf 1810587) (lf 129751499767816) (lf 1810587) (lf 1810587))) (node (node (lf 25839664226315) (lf 3162439) (lf 25839664226315) (lf 25839664226315)) (node (lf 59926403964965) (lf 7527082309176361648144) (lf 59926403964965) (lf 59926403964965)) (node (lf 15503909063) (lf 105564793733166) (lf 15503909063) (lf 15503909063)) (node (lf 7852564517) (lf 882782501369053196) (lf 7852564517) (lf 7852564517))) (node (node (lf 99516339626117) (lf 878297594512916496) (lf 99516339626117) (lf 99516339626117)) (node (lf 132504104607889) (lf 105563317338136) (lf 132504104607889) (lf 132504104607889)) (node (lf 1958087) (lf 112163608428616) (lf 1958087) (lf 1958087)) (node (lf 13429734148748914294828) (lf 972859991474765846) (lf 13429734148748914294828) (lf 13429734148748914294828)))) (node (node (node (lf 1335435) (lf 16443613405) (lf 7969822193439333613606) (lf 1335435)) (node (lf 121506572181645) (lf 878307491996762156) (lf 121506572181645) (lf 121506572181645)) (node (lf 35737953558553) (lf 7895981169550786134046) (lf 35737953558553) (lf 35737953558553)) (node (lf 135804116164759) (lf 972867689868099620) (lf 135804116164759) (lf 135804116164759))) (node (node (lf 92919001325703) (lf 3227941) (lf 92919001325703) (lf 92919001325703)) (node (lf 1384489) (lf 14362894422) (lf 1384489) (lf 1384489)) (node (lf 70922862567481) (lf 6641611587432091074604) (lf 70922862567481) (lf 70922862567481)) (node (lf 14832804045) (lf 882802293115224072) (lf 14832804045) (lf 14832804045))) (node (node (lf 10671480967) (lf 3408215) (lf 10671480967) (lf 10671480967)) (node (lf 130303739076749) (lf 112159850332176) (lf 130303739076749) (lf 130303739076749)) (node (lf 119310502125765) (lf 8265006135112823734324) (lf 119310502125765) (lf 119310502125765)) (node (lf 7047274535) (lf 127552879132686) (lf 7047274535) (lf 7047274535))) (node (node (lf 84023517438318590189256710) (lf 1008913529116033048) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 31339638579221) (lf 6420178592157042720796) (lf 31339638579221) (lf 31339638579221)) (node (lf 1843345) (lf 131955757547606) (lf 1843345) (lf 1843345)) (node (lf 1648379043718709350) (lf 130853024677926) (lf 1648379043718709350) (lf 1648379043718709350)))) (node (node (node (lf 9463472261) (lf 3195139) (lf 1044942877501489220) (lf 9463472261)) (node (lf 855771350710796430) (lf 918829992434565166) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 101716973658265) (lf 7896026205547059920926) (lf 101716973658265) (lf 101716973658265)) (node (lf 48933972287513) (lf 972885282054144068) (lf 48933972287513) (lf 48933972287513))) (node (node (lf 11476770955) (lf 3359023) (lf 11476770955) (lf 11476770955)) (node (lf 97318121824393) (lf 6346382602065745772560) (lf 97318121824393) (lf 97318121824393)) (node (lf 680003) (lf 7896071249239915102252) (lf 680003) (lf 680003)) (node (lf 15101305049) (lf 8707908112678497615880) (lf 15101305049) (lf 15101305049))) (node (node (lf 11879456909) (lf 3490145) (lf 11879456909) (lf 11879456909)) (node (lf 131403519221931) (lf 7084261376612771282968) (lf 131403519221931) (lf 131403519221931)) (node (lf 14564270217) (lf 131953475846196) (lf 14564270217) (lf 14564270217)) (node (lf 9076870068535266164902) (lf 11812372500) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 6715326495144419672198) (lf 918823944650850332) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 99517816152213) (lf 7822194192156302082076) (lf 99517816152213) (lf 99517816152213)) (node (lf 1744981) (lf 9396248588) (lf 1744981) (lf 1744981)) (node (lf 1958063) (lf 127555697705016) (lf 1958063) (lf 1958063)))) (node (node (node (lf 1543626759) (lf 3162383) (lf 1044943973791891526) (lf 1543626759)) (node (lf 99517413531813) (lf 864791188510081078) (lf 99517413531813) (lf 99517413531813)) (node (lf 94905178124558540946620442) (lf 8265105202209998159902) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 977398781112287384) (lf 8707502788712033533960) (lf 977398781112287384) (lf 977398781112287384))) (node (node (lf 86321394720901) (lf 3440955) (lf 86321394720901) (lf 86321394720901)) (node (lf 8560118009301034123428) (lf 6715371526736136437776) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 8412670172896167502018) (lf 131952938975276) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1892547) (lf 101164465455116) (lf 1892547) (lf 1892547))) (node (node (lf 46732801187861) (lf 3482023) (lf 46732801187861) (lf 46732801187861)) (node (lf 97318524526761) (lf 8855220865286147522584) (lf 97318524526761) (lf 97318524526761)) (node (lf 12249124496039062568972) (lf 123157516910646) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 1080992019110232232) (lf 91269531746326) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 48932092846089) (lf 810737553727979550) (lf 48932092846089) (lf 48932092846089)) (node (lf 30239992635415) (lf 98966515908636) (lf 30239992635415) (lf 30239992635415)) (node (lf 121510599237781) (lf 828747553519894548) (lf 121510599237781) (lf 121510599237781)) (node (lf 1990771) (lf 13288603718) (lf 1990771) (lf 1990771))))) (node (node (node (node (lf 548883) (lf 1103514964915290292) (lf 747687706687225892) (lf 548883)) (node (lf 253979) (lf 774711505823563816) (lf 253979) (lf 253979)) (node (lf 135801968320663) (lf 116558702215196) (lf 135801968320663) (lf 135801968320663)) (node (lf 103367511432038939215151174) (lf 15973179502) (lf 103367511432038939215151174) (lf 103367511432038939215151174))) (node (node (lf 40133315338247) (lf 3391773) (lf 40133315338247) (lf 40133315338247)) (node (lf 100617059377319) (lf 954875284275494988) (lf 100617059377319) (lf 100617059377319)) (node (lf 4228243487) (lf 105564391079976) (lf 4228243487) (lf 4228243487)) (node (lf 120960373571738) (lf 792723703497785352) (lf 120960373571738) (lf 120960373571738))) (node (node (lf 87420906365067) (lf 3293511) (lf 87420906365067) (lf 87420906365067)) (node (lf 11068532857727317475340) (lf 7084369458605781860368) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1646665) (lf 8265060175009817395246) (lf 1646665) (lf 1646665)) (node (lf 15638241477) (lf 1044912087954685964) (lf 15638241477) (lf 15638241477))) (node (node (lf 6641530511650192507012) (lf 963849490866397200) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 8855301943827497320592) (lf 7896125281440327368728) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 13624729743) (lf 131954818023496) (lf 13624729743) (lf 13624729743)) (node (lf 15906726061) (lf 108862657576996) (lf 15906726061) (lf 15906726061)))) (node (node (node (lf 7158066364012550996100) (lf 1933532) (lf 8707836071577133973542) (lf 7158066364012550996100)) (node (lf 120956816408716) (lf 1008900885470511148) (lf 120956816408716) (lf 120956816408716)) (node (lf 31339638497305) (lf 6641611579735509680158) (lf 31339638497305) (lf 31339638497305)) (node (lf 1108004270019068054) (lf 891803996086911014) (lf 1108004270019068054) (lf 1108004270019068054))) (node (node (lf 92919001391241) (lf 3162407) (lf 92919001391241) (lf 92919001391241)) (node (lf 31338833174537) (lf 16107462768) (lf 31338833174537) (lf 31338833174537)) (node (lf 1441222253865320504) (lf 7895990184446622285868) (lf 1441222253865320504) (lf 1441222253865320504)) (node (lf 14832738461) (lf 8560117987306438590472) (lf 14832738461) (lf 14832738461))) (node (node (lf 1187857) (lf 3277145) (lf 1187857) (lf 1187857)) (node (lf 1062944631225090188) (lf 123154966773776) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 15638012103) (lf 109963242962996) (lf 15638012103) (lf 15638012103)) (node (lf 7986798631) (lf 135249460641806) (lf 7986798631) (lf 7986798631))) (node (node (lf 118207768879251) (lf 734173611149213724) (lf 118207768879251) (lf 118207768879251)) (node (lf 31339638464533) (lf 7822131141761518780444) (lf 31339638464533) (lf 31339638464533)) (node (lf 16174915729) (lf 10402988040) (lf 16174915729) (lf 16174915729)) (node (lf 16175194343) (lf 13154779204) (lf 16175194343) (lf 16175194343)))) (node (node (node (lf 10000375941) (lf 3293443) (lf 1071975470382039128) (lf 10000375941)) (node (lf 1368227) (lf 963865988708352046) (lf 1368227) (lf 1368227)) (node (lf 864792845495992472) (lf 7822284265248361283614) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 123709622509781) (lf 1044943975603830854) (lf 123709622509781) (lf 123709622509781))) (node (node (lf 7453250302387237781643) (lf 3391797) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 128104447402121) (lf 7084252365015470014480) (lf 128104447402121) (lf 128104447402121)) (node (lf 1728707) (lf 7896107278036934131756) (lf 1728707) (lf 1728707)) (node (lf 827459) (lf 1062924287440945160) (lf 827459) (lf 827459))) (node (node (lf 82814444134824463330082835) (lf 3195235) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 105015240155279) (lf 86871619387416) (lf 105015240155279) (lf 105015240155279)) (node (lf 1663051) (lf 105565330604086) (lf 1663051) (lf 1663051)) (node (lf 13282160193960349040680) (lf 118757188632596) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 7896026205551489900678) (lf 954870333855924252) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 134702591025317) (lf 6715398554930970476572) (lf 134702591025317) (lf 134702591025317)) (node (lf 64327135043605) (lf 882790748511567884) (lf 64327135043605) (lf 64327135043605)) (node (lf 70926084202601) (lf 12349079608) (lf 70926084202601) (lf 70926084202601)))) (node (node (node (lf 4764917767) (lf 3408145) (lf 8781713147352444665944) (lf 4764917767)) (node (lf 125906229469349) (lf 13087719478) (lf 125906229469349) (lf 125906229469349)) (node (lf 1466539) (lf 123155906297886) (lf 1466539) (lf 1466539)) (node (lf 761939) (lf 82472499068936) (lf 761939) (lf 761939))) (node (node (lf 112711552868493) (lf 3350935) (lf 112711552868493) (lf 112711552868493)) (node (lf 8560118009301034107016) (lf 6420241635954756255760) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 8412670172895966150788) (lf 8855247898978539700270) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1925283) (lf 127552744914956) (lf 1925283) (lf 1925283))) (node (node (lf 86321931657363) (lf 3309941) (lf 86321931657363) (lf 86321931657363)) (node (lf 106114751783081) (lf 7527082313574408159256) (lf 106114751783081) (lf 106114751783081)) (node (lf 13758980237) (lf 7896125303430559924288) (lf 13758980237) (lf 13758980237)) (node (lf 15906726091) (lf 108861718052886) (lf 15906726091) (lf 15906726091))) (node (node (lf 84122774184073) (lf 878307491057238046) (lf 84122774184073) (lf 84122774184073)) (node (lf 93696104730989123407855638) (lf 100066027552796) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 134705007206597) (lf 10403102742) (lf 134705007206597) (lf 134705007206597)) (node (lf 16577896691) (lf 134154915053656) (lf 16577896691) (lf 16577896691))))) (node (node (node (node (lf 1204357) (lf 16577880279) (lf 8560118002699601379364) (lf 1204357)) (node (lf 1269907) (lf 900812295390167080) (lf 1269907) (lf 1269907)) (node (lf 9076626847213796245654) (lf 131951865233436) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 119311441748167) (lf 16509788278) (lf 119311441748167) (lf 119311441748167))) (node (node (lf 79790579942186610048679940) (lf 3522845) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 127004935774343) (lf 13690830915) (lf 127004935774343) (lf 127004935774343)) (node (lf 1581247) (lf 7822338313941447966760) (lf 1581247) (lf 1581247)) (node (lf 6510321693) (lf 738665114269679624) (lf 6510321693) (lf 6510321693))) (node (node (lf 96216999387271) (lf 3457357) (lf 96216999387271) (lf 96216999387271)) (node (lf 97318390292621) (lf 7527136352371890192400) (lf 97318390292621) (lf 97318390292621)) (node (lf 57730333745223) (lf 8855401021365870575662) (lf 57730333745223) (lf 57730333745223)) (node (lf 15906676901) (lf 6789077437138304417806) (lf 15906676901) (lf 15906676901))) (node (node (lf 7822230220957683957892) (lf 10939924496) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12282405043) (lf 8855392002071987912728) (lf 12282405043) (lf 12282405043)) (node (lf 1679561) (lf 8855401037858544992332) (lf 1679561) (lf 1679561)) (node (lf 16175177933) (lf 135250937036836) (lf 16175177933) (lf 16175177933)))) (node (node (node (lf 2483101701) (lf 16510730430) (lf 1044926381605847078) (lf 2483101701)) (node (lf 10551960965571011592206) (lf 11543273516) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 106115288719541) (lf 95668115193886) (lf 106115288719541) (lf 106115288719541)) (node (lf 53332287348821) (lf 118759068229720) (lf 53332287348821) (lf 53332287348821))) (node (node (lf 7379382255801213173892) (lf 3309863) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 57728185999397) (lf 5829855753602429288464) (lf 57728185999397) (lf 57728185999397)) (node (lf 106115624272048) (lf 98967589650476) (lf 106115624272048) (lf 106115624272048)) (node (lf 6376054815) (lf 8707745983091911983112) (lf 6376054815) (lf 6376054815))) (node (node (lf 149534722326536) (lf 3440987) (lf 149534722326536) (lf 149534722326536)) (node (lf 34637770711055) (lf 7379400274593406222360) (lf 34637770711055) (lf 34637770711055)) (node (lf 128106595147913) (lf 112162266251316) (lf 128106595147913) (lf 128106595147913)) (node (lf 15638257863) (lf 1107982274886811662) (lf 15638257863) (lf 15638257863))) (node (node (lf 100615582834823) (lf 783715955829489692) (lf 100615582834823) (lf 100615582834823)) (node (lf 64324987297813) (lf 7084306414808068325404) (lf 64324987297813) (lf 64324987297813)) (node (lf 5839167571) (lf 882790748243132424) (lf 5839167571) (lf 5839167571)) (node (lf 16175194287) (lf 15839133804) (lf 16175194287) (lf 16175194287)))) (node (node (node (lf 13221666949) (lf 3449251) (lf 7969885260326791331908) (lf 13221666949)) (node (lf 29140078370853) (lf 11678277678) (lf 29140078370853) (lf 29140078370853)) (node (lf 516157) (lf 105563719991326) (lf 516157) (lf 516157)) (node (lf 123709622509721) (lf 1071984265065775208) (lf 123709622509721) (lf 123709622509721))) (node (node (lf 42333143965709) (lf 3408183) (lf 42333143965709) (lf 42333143965709)) (node (lf 101716168319113) (lf 85771570872336) (lf 101716168319113) (lf 101716168319113)) (node (lf 97926681079912863791333380) (lf 8265060173910305767468) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 106994141370981130044981282) (lf 6124958620587021942796) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 12013723795) (lf 3260777) (lf 12013723795) (lf 12013723795)) (node (lf 131403384971407) (lf 6641602569237720039448) (lf 131403384971407) (lf 131403384971407)) (node (lf 1925323) (lf 8265060179407863906358) (lf 1925323) (lf 1925323)) (node (lf 13282160193960214593576) (lf 9933160468) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 31337759301653) (lf 1080953531236483100) (lf 31337759301653) (lf 31337759301653)) (node (lf 1098979476296319140) (lf 8855220867485170778140) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 102762974726246480931749908) (lf 738675560569667598) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 16175194349) (lf 129755526299716) (lf 16175194349) (lf 16175194349)))) (node (node (node (lf 11208302727) (lf 3358995) (lf 1108004264179843160) (lf 11208302727)) (node (lf 6641602578041397330052) (lf 918839882200670272) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 4362575925) (lf 8264916056523206393896) (lf 4362575925) (lf 4362575925)) (node (lf 778315) (lf 90169080578056) (lf 778315) (lf 778315))) (node (node (lf 112711552966797) (lf 3506497) (lf 112711552966797) (lf 112711552966797)) (node (lf 11611234443) (lf 7822194185559232315408) (lf 11611234443) (lf 11611234443)) (node (lf 12027736542807803314182) (lf 8264961095818015064110) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7315726437) (lf 135249326424076) (lf 7315726437) (lf 7315726437))) (node (node (lf 117108525670547) (lf 3277175) (lf 117108525670547) (lf 117108525670547)) (node (lf 132504104607919) (lf 7822239225953552613400) (lf 132504104607919) (lf 132504104607919)) (node (lf 13758931085) (lf 8265096213702441074752) (lf 13758931085) (lf 13758931085)) (node (lf 1941613) (lf 135249997512726) (lf 1941613) (lf 1941613))) (node (node (lf 119307280507017) (lf 918821190502998046) (lf 119307280507017) (lf 119307280507017)) (node (lf 101717107957911) (lf 8265006121918684200988) (lf 101717107957911) (lf 101717107957911)) (node (lf 9003002018649834406084) (lf 11141341222) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16577880243) (lf 135255500439656) (lf 16577880243) (lf 16577880243))))) (node (node (node (node (lf 1204359) (lf 16577650871) (lf 1044925282094219300) (lf 1204359)) (node (lf 10478164980977407000588) (lf 13087604776) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 35737953558581) (lf 92369580261406) (lf 35737953558581) (lf 35737953558581)) (node (lf 119311441649815) (lf 747687706351681572) (lf 119311441649815) (lf 119311441649815))) (node (node (lf 79791760605869320014209030) (lf 3473695) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 8486322024707362447522) (lf 14228414548) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 12819226783) (lf 117659019165736) (lf 12819226783) (lf 12819226783)) (node (lf 15101305045) (lf 8560036922513145774088) (lf 15101305045) (lf 15101305045))) (node (node (lf 96217938911371) (lf 3391829) (lf 96217938911371) (lf 96217938911371)) (node (lf 130303739125901) (lf 105562780467216) (lf 130303739125901) (lf 130303739125901)) (node (lf 48933166948361) (lf 131953073193006) (lf 48933166948361) (lf 48933166948361)) (node (lf 1892455) (lf 101164599672846) (lf 1892455) (lf 1892455))) (node (node (lf 47830836387863) (lf 711652308504789016) (lf 47830836387863) (lf 47830836387863)) (node (lf 16308953267) (lf 117657945423896) (lf 16308953267) (lf 16308953267)) (node (lf 1843401) (lf 117661971955796) (lf 1843401) (lf 1843401)) (node (lf 15906676909) (lf 107763280150566) (lf 15906676909) (lf 15906676909)))) (node (node (node (lf 4630618117) (lf 70926084087873) (lf 1062950678941237304) (lf 4630618117)) (node (lf 855771350710796430) (lf 864786796906020910) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 106115288719513) (lf 8855247890182446678046) (lf 106115288719513) (lf 106115288719513)) (node (lf 53332287348761) (lf 1071957876786708536) (lf 53332287348761) (lf 53332287348761))) (node (node (lf 7379454317793767399556) (lf 3440941) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 101716168335525) (lf 7084234350616960499728) (lf 101716168335525) (lf 101716168335525)) (node (lf 1597507) (lf 8264961094718503436332) (lf 1597507) (lf 1597507)) (node (lf 12987084341976450695256) (lf 891787501600555016) (lf 12987084341976450695256) (lf 12987084341976450695256))) (node (node (lf 9731956873) (lf 3375457) (lf 9731956873) (lf 9731956873)) (node (lf 11142328850567594852390) (lf 85772107743256) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 128107668906181) (lf 116560312827956) (lf 128107668906181) (lf 128107668906181)) (node (lf 16040911015) (lf 82473304375316) (lf 16040911015) (lf 16040911015))) (node (node (lf 118208171532435) (lf 864780749122306076) (lf 118208171532435) (lf 118208171532435)) (node (lf 93091568025198314593222676) (lf 6420241642551826022428) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 16309215443) (lf 1107970729612066824) (lf 16309215443) (lf 16309215443)) (node (lf 16040943791) (lf 1441920) (lf 16040943791) (lf 16040943791)))) (node (node (node (lf 1006706695) (lf 3178761) (lf 8707908145663846449220) (lf 1006706695)) (node (lf 88255274414894044227608610) (lf 1080962874132160564) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 516147) (lf 8265060166213724373022) (lf 516147) (lf 516147)) (node (lf 119311307448473) (lf 792710509358055432) (lf 119311307448473) (lf 119311307448473))) (node (node (lf 95117487743115) (lf 3211577) (lf 95117487743115) (lf 95117487743115)) (node (lf 128105521225897) (lf 7379409277394614468624) (lf 128105521225897) (lf 128105521225897)) (node (lf 117111478853765) (lf 8855401020266358947884) (lf 117111478853765) (lf 117111478853765)) (node (lf 1876163) (lf 82472767504396) (lf 1876163) (lf 1876163))) (node (node (lf 29139004465171) (lf 3244397) (lf 29139004465171) (lf 29139004465171)) (node (lf 8781442908838841073806) (lf 94568200896536) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 51132458639373) (lf 116560447045686) (lf 51132458639373) (lf 51132458639373)) (node (lf 1080992019110461640) (lf 972858891963138068) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 48932092846103) (lf 13087506460) (lf 48932092846103) (lf 48932092846103)) (node (lf 1499191) (lf 7379508363183486566428) (lf 1499191) (lf 1499191)) (node (lf 134704470319301) (lf 10403086356) (lf 134704470319301) (lf 134704470319301)) (node (lf 132507057856689) (lf 127556637229126) (lf 132507057856689) (lf 132507057856689)))) (node (node (node (lf 13355835527) (lf 3162391) (lf 1108013060272865384) (lf 13355835527)) (node (lf 8412526040113556504708) (lf 12885450816) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 4094074909) (lf 7822203205952626606120) (lf 4094074909) (lf 4094074909)) (node (lf 1007699) (lf 107761266884616) (lf 1007699) (lf 1007699))) (node (node (lf 7527046286980976582794) (lf 3195205) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 15771984011) (lf 8264925050528321617936) (lf 15771984011) (lf 15771984011)) (node (lf 15503794375) (lf 7822284274044454305838) (lf 15503794375) (lf 15503794375)) (node (lf 7852630117) (lf 828759097855115276) (lf 7852630117) (lf 7852630117))) (node (node (lf 117108525703317) (lf 3416479) (lf 117108525703317) (lf 117108525703317)) (node (lf 106114751766673) (lf 7527136356769936703512) (lf 106114751766673) (lf 106114751766673)) (node (lf 8707854107422429315212) (lf 117660629778496) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 13429734148749317144620) (lf 972874286602321942) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 119309428007061) (lf 963859941058854942) (lf 119309428007061) (lf 119309428007061)) (node (lf 101717107859607) (lf 109961632350236) (lf 101717107859607) (lf 101717107859607)) (node (lf 9003002017000365523092) (lf 12349300792) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 13724904574675183108148) (lf 135255903092846) (lf 13724904574675183108148) (lf 13724904574675183108148)))))) (node (node (node (node (node (lf 286727) (lf 16443547829) (lf 6789149506826970382372) (lf 286727)) (node (lf 972878684850667656) (lf 10940039198) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 135801968418967) (lf 7896161312436369653788) (lf 135801968418967) (lf 135801968418967)) (node (lf 48934106488855) (lf 14496784472) (lf 48934106488855) (lf 48934106488855))) (node (node (lf 1122313) (lf 3490073) (lf 1122313) (lf 1122313)) (node (lf 88859811084653856798556166) (lf 13422362691) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 4362592287) (lf 8264961092519480180776) (lf 4362592287) (lf 4362592287)) (node (lf 1728715) (lf 135249057988616) (lf 1728715) (lf 1728715))) (node (node (lf 25839664226311) (lf 3211591) (lf 25839664226311) (lf 25839664226311)) (node (lf 59926403915789) (lf 7822230214356251344912) (lf 59926403915789) (lf 59926403915789)) (node (lf 14430036103) (lf 109962840309806) (lf 14430036103) (lf 14430036103)) (node (lf 6778560549) (lf 8707836057283482812428) (lf 6778560549) (lf 6778560549))) (node (node (lf 117108525670533) (lf 878307490117713936) (lf 117108525670533) (lf 117108525670533)) (node (lf 7084346957107568115856) (lf 7822320290746845429784) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 1630351) (lf 116561655005256) (lf 1630351) (lf 1630351)) (node (lf 16175177963) (lf 91270471270436) (lf 16175177963) (lf 16175177963)))) (node (node (node (lf 1597579) (lf 16376496348) (lf 8560118003799113007142) (lf 1597579)) (node (lf 86321998758028) (lf 900814488306475052) (lf 86321998758028) (lf 86321998758028)) (node (lf 31339772715033) (lf 8264916051025648255006) (lf 31339772715033) (lf 31339772715033)) (node (lf 135804116066455) (lf 1044925283906158628) (lf 135804116066455) (lf 135804116066455))) (node (node (lf 110511187370119) (lf 3260709) (lf 110511187370119) (lf 110511187370119)) (node (lf 31338833174565) (lf 15033720928) (lf 31338833174565) (lf 31338833174565)) (node (lf 1441187619047702584) (lf 6715398563727063498796) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1810645) (lf 891809492369981448) (lf 1810645) (lf 1810645))) (node (node (lf 11745222791) (lf 3424599) (lf 11745222791) (lf 11745222791)) (node (lf 792728653582860428) (lf 116557896908816) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 128106595147973) (lf 105565196386356) (lf 128106595147973) (lf 128106595147973)) (node (lf 7449927751) (lf 129751902421006) (lf 7449927751) (lf 7449927751))) (node (node (lf 84023517546404981246148614) (lf 10939990040) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 29140480991253) (lf 6641539521041959993372) (lf 29140480991253) (lf 29140480991253)) (node (lf 1974417) (lf 131956428636256) (lf 1974417) (lf 1974417)) (node (lf 16175194347) (lf 135251071254566) (lf 16175194347) (lf 16175194347)))) (node (node (node (lf 10000343173) (lf 3219847) (lf 1044943977013116998) (lf 10000343173)) (node (lf 303139) (lf 918841538044854318) (lf 303139) (lf 303139)) (node (lf 106115288604825) (lf 8264961087021922041886) (lf 106115288604825) (lf 106115288604825)) (node (lf 53332287234073) (lf 1044942876092203076) (lf 53332287234073) (lf 53332287234073))) (node (node (lf 13624254603) (lf 3408175) (lf 13624254603) (lf 13624254603)) (node (lf 128104984289447) (lf 6420169578360718196752) (lf 128104984289447) (lf 128104984289447)) (node (lf 1614019) (lf 8265006130714777223212) (lf 1614019) (lf 1614019)) (node (lf 15101296856) (lf 1044909888931430408) (lf 15101296856) (lf 15101296856))) (node (node (lf 11879456905) (lf 3514795) (lf 11879456905) (lf 11879456905)) (node (lf 105015240155303) (lf 7822131139562495524888) (lf 105015240155303) (lf 105015240155303)) (node (lf 15638012041) (lf 7527136373262611120182) (lf 15638012041) (lf 15638012041)) (node (lf 1908841) (lf 101165002326036) (lf 1908841) (lf 1908841))) (node (node (lf 7895918115861830975622) (lf 918820090991370268) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 134702322573477) (lf 7895981168451274506268) (lf 134702322573477) (lf 134702322573477)) (node (lf 64327403610181) (lf 738675560435449868) (lf 64327403610181) (lf 64327403610181)) (node (lf 1974385) (lf 129754720993336) (lf 1974385) (lf 1974385)))) (node (node (node (lf 2617368583) (lf 3244303) (lf 1107994368575193158) (lf 2617368583)) (node (lf 95119098552453) (lf 1008913531129298998) (lf 95119098552453) (lf 95119098552453)) (node (lf 1564851) (lf 8855401012569777553438) (lf 1564851) (lf 1564851)) (node (lf 1008925627905540248) (lf 81372987424776) (lf 1008925627905540248) (lf 1008925627905540248))) (node (node (lf 95117487743109) (lf 3473723) (lf 95117487743109) (lf 95117487743109)) (node (lf 8560081976655523119240) (lf 7084306408210998558736) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 7822338331541218279556) (lf 7084360467899201519662) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1892515) (lf 107761535320076) (lf 1892515) (lf 1892515))) (node (node (lf 83418980840616371656237074) (lf 3539315) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 106114751783085) (lf 95667712540696) (lf 106114751783085) (lf 106114751783085)) (node (lf 12249124504285601153036) (lf 131953610063926) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 1080992018976014504) (lf 11812388886) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 10330573028832560988180) (lf 819744752982736926) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 65424633159703) (lf 7084369465202851627036) (lf 65424633159703) (lf 65424633159703)) (node (lf 134704738771141) (lf 1044920335634071572) (lf 134704738771141) (lf 134704738771141)) (node (lf 7986913395) (lf 127557845188696) (lf 7986913395) (lf 7986913395))))) (node (node (node (node (lf 77978150488493595035746308) (lf 2023543) (lf 828759099465728036) (lf 77978150488493595035746308)) (node (lf 221203) (lf 783718705078321192) (lf 221203) (lf 221203)) (node (lf 7010591510958326464662) (lf 8855401011470265925660) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 103366625961301253300994070) (lf 16375832692) (lf 103366625961301253300994070) (lf 103366625961301253300994070))) (node (node (lf 22541666230281) (lf 3440925) (lf 22541666230281) (lf 22541666230281)) (node (lf 127005338443943) (lf 1008918473160097859) (lf 127005338443943) (lf 127005338443943)) (node (lf 12953575607) (lf 7896107275837910876200) (lf 12953575607) (lf 12953575607)) (node (lf 1810525) (lf 6789140484234552836104) (lf 1810525) (lf 1810525))) (node (node (lf 96216999387275) (lf 3342663) (lf 96216999387275) (lf 96216999387275)) (node (lf 11068532865973856059404) (lf 7527091316375616405520) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 48933166964805) (lf 112161863598126) (lf 48933166964805) (lf 48933166964805)) (node (lf 15638241445) (lf 81373390077966) (lf 15638241445) (lf 15638241445))) (node (node (lf 7822122132367603810436) (lf 1008895936393117712) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 8855301943827497287824) (lf 8265060162915189489688) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 16040681615) (lf 7896161338824648720460) (lf 16040681615) (lf 16040681615)) (node (lf 130307900154029) (lf 118758262374436) (lf 130307900154029) (lf 130307900154029)))) (node (node (node (lf 1089541) (lf 16376496348) (lf 9076770953051996094502) (lf 1089541)) (node (lf 990878240020267148) (lf 1008913530458210348) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 35737953443865) (lf 7084333437505344225310) (lf 35737953443865) (lf 35737953443865)) (node (lf 1108004270018969750) (lf 972868789379727398) (lf 1108004270018969750) (lf 1108004270018969750))) (node (node (lf 110511187435657) (lf 3211559) (lf 110511187435657) (lf 110511187435657)) (node (lf 57728185999399) (lf 16107044931) (lf 57728185999399) (lf 57728185999399)) (node (lf 1441222253865304120) (lf 95669054717996) (lf 1441222253865304120) (lf 1441222253865304120)) (node (lf 1810589) (lf 7305793433487435923464) (lf 1810589) (lf 1810589))) (node (node (lf 9346855575561) (lf 3342681) (lf 9346855575561) (lf 9346855575561)) (node (lf 1062946280693858444) (lf 131951059927056) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 13490512009) (lf 7822338320538517733428) (lf 13490512009) (lf 13490512009)) (node (lf 6912794663) (lf 9530507278) (lf 6912794663) (lf 6912794663))) (node (node (lf 87421443301511) (lf 711654507528044572) (lf 87421443301511) (lf 87421443301511)) (node (lf 64325255864357) (lf 8264852999531353325596) (lf 64325255864357) (lf 64325255864357)) (node (lf 16174882961) (lf 738675560167014408) (lf 16174882961) (lf 16174882961)) (node (lf 16175194343) (lf 13288996934) (lf 16175194343) (lf 16175194343)))) (node (node (node (lf 11074117765) (lf 3318163) (lf 1108004267401068632) (lf 11074117765)) (node (lf 1400995) (lf 1008901984982138926) (lf 1400995) (lf 1400995)) (node (lf 833265998702641304) (lf 7896071241543333707806) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 119311441764553) (lf 1044953871208480856) (lf 119311441764553) (lf 119311441764553))) (node (node (lf 1155085) (lf 3424565) (lf 1155085) (lf 1155085)) (node (lf 101716705222821) (lf 7379400270195359711248) (lf 101716705222821) (lf 101716705222821)) (node (lf 1613893) (lf 109962706092076) (lf 1613893) (lf 1613893)) (node (lf 942183) (lf 1098953084459974664) (lf 942183) (lf 942183))) (node (node (lf 10134659219) (lf 3309923) (lf 10134659219) (lf 10134659219)) (node (lf 131404458762415) (lf 7379454317788934766616) (lf 131404458762415) (lf 131404458762415)) (node (lf 1679563) (lf 109963377180726) (lf 1679563) (lf 1679563)) (node (lf 108807456308923179341512744) (lf 127553281785876) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 7896026205551422750854) (lf 1008895937198424092) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 134702591025301) (lf 7084333436405832597532) (lf 134702591025301) (lf 134702591025301)) (node (lf 102762974726248130400632900) (lf 1044920335097200652) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 70926084186217) (lf 108864805060676) (lf 70926084186217) (lf 70926084186217)))) (node (node (node (lf 4765048839) (lf 3440913) (lf 9003074076237361938520) (lf 4765048839)) (node (lf 99517413499013) (lf 900825483422752832) (lf 99517413499013) (lf 99517413499013)) (node (lf 1466523) (lf 131951999451166) (lf 1466523) (lf 1466523)) (node (lf 761931) (lf 6124994647185017716744) (lf 761931) (lf 761931))) (node (node (lf 95118293049477) (lf 3375425) (lf 95118293049477) (lf 95118293049477)) (node (lf 1400875) (lf 6641602564839673528336) (lf 1400875) (lf 1400875)) (node (lf 1630279) (lf 98967723868206) (lf 1630279) (lf 1630279)) (node (lf 1990851) (lf 129751768203276) (lf 1990851) (lf 1990851))) (node (node (lf 99516071190675) (lf 3162487) (lf 99516071190675) (lf 99516071190675)) (node (lf 97318524493969) (lf 7896017195049270280216) (lf 97318524493969) (lf 97318524493969)) (node (lf 112713566560397) (lf 8265060184905422045248) (lf 112713566560397) (lf 112713566560397)) (node (lf 15906726059) (lf 118757322850326) (lf 15906726059) (lf 15906726059))) (node (node (lf 101715094462613) (lf 900809546275553310) (lf 101715094462613) (lf 101715094462613)) (node (lf 93696104703966975552176150) (lf 7527136358968959959068) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 121510330671253) (lf 738675561106538518) (lf 121510330671253) (lf 121510330671253)) (node (lf 16443662547) (lf 135254426697816) (lf 16443662547) (lf 16443662547))))) (node (node (node (node (lf 1335429) (lf 16577880247) (lf 8707836070477622345764) (lf 1335429)) (node (lf 1269899) (lf 900812289283219496) (lf 1269899) (lf 1269899)) (node (lf 9076653869361651826838) (lf 7084306415907579953182) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 135804250415315) (lf 1269888) (lf 135804250415315) (lf 135804250415315))) (node (node (lf 79791760533807327459983364) (lf 3359007) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 100617059360903) (lf 13691805772) (lf 100617059360903) (lf 100617059360903)) (node (lf 12819292335) (lf 8265060171711282511912) (lf 12819292335) (lf 12819292335)) (node (lf 6241820749) (lf 792724803009429512) (lf 6241820749) (lf 6241820749))) (node (node (lf 96217938927759) (lf 3490125) (lf 96217938927759) (lf 96217938927759)) (node (lf 130304007577771) (lf 7822284257551779889168) (lf 130304007577771) (lf 130304007577771)) (node (lf 48933166964745) (lf 117659421818926) (lf 48933166964745) (lf 48933166964745)) (node (lf 16443547845) (lf 90169483231246) (lf 16443547845) (lf 16443547845))) (node (node (lf 7822230220957885309060) (lf 9664225296) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 12148170899) (lf 116558433779736) (lf 12148170899) (lf 12148170899)) (node (lf 1843405) (lf 117661435084876) (lf 1843405) (lf 1843405)) (node (lf 16175177901) (lf 11006902308) (lf 16175177901) (lf 16175177901)))) (node (node (node (lf 4630585349) (lf 2015422) (lf 882806693846089784) (lf 4630585349)) (node (lf 10551960982613777399830) (lf 13087637548) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 101717107974313) (lf 7084360459103108497438) (lf 101717107974313) (lf 101717107974313)) (node (lf 48934106603593) (lf 882806692436803640) (lf 48934106603593) (lf 48934106603593))) (node (node (lf 7379454313395251101828) (lf 3326247) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 57727112224777) (lf 6346364587667236257808) (lf 57727112224777) (lf 57727112224777)) (node (lf 12953567416) (lf 7084369473998944649260) (lf 12953567416) (lf 12953567416)) (node (lf 1843297) (lf 882780302345797640) (lf 1843297) (lf 1843297))) (node (node (lf 97316511015053) (lf 3473755) (lf 97316511015053) (lf 97316511015053)) (node (lf 61027123585063) (lf 7526974227183351070744) (lf 61027123585063) (lf 61027123585063)) (node (lf 14564270277) (lf 7896161325630509187124) (lf 14564270277) (lf 14564270277)) (node (lf 15638257831) (lf 8707836058382994440206) (lf 15638257831) (lf 15638257831))) (node (node (lf 118207768879239) (lf 878300893853155356) (lf 118207768879239) (lf 118207768879239)) (node (lf 93089501971846011145191444) (lf 8264898035527627112476) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 14430150867) (lf 972862740790706184) (lf 14430150867) (lf 14430150867)) (node (lf 16175194287) (lf 15973351534) (lf 16175194287) (lf 16175194287)))) (node (node (node (lf 13221798021) (lf 3482023) (lf 8560181070686570725444) (lf 13221798021)) (node (lf 29140078338053) (lf 11677491246) (lf 29140078338053) (lf 29140078338053)) (node (lf 499763) (lf 109961766567966) (lf 499763) (lf 499763)) (node (lf 119311441666201) (lf 1108013062084804712) (lf 119311441666201) (lf 119311441666201))) (node (node (lf 42334217707533) (lf 3424567) (lf 42334217707533) (lf 42334217707533)) (node (lf 128105521160357) (lf 6641539514444890226704) (lf 128105521160357) (lf 128105521160357)) (node (lf 97926681115941660810297348) (lf 112161729380396) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1892581) (lf 8559928838321111941132) (lf 1892581) (lf 1892581))) (node (node (lf 14161207443) (lf 3309929) (lf 14161207443) (lf 14161207443)) (node (lf 131403384938639) (lf 6715389545532692463640) (lf 131403384938639) (lf 131403384938639)) (node (lf 1663115) (lf 112162400469046) (lf 1663115) (lf 1663115)) (node (lf 132506789388457) (lf 828759098391986196) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 48929945346069) (lf 1080971123422527516) (lf 48929945346069) (lf 48929945346069)) (node (lf 1098979476296319124) (lf 95667980976156) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 119311307530437) (lf 96767426281486) (lf 119311307530437) (lf 119311307530437)) (node (lf 16175194345) (lf 135253084520516) (lf 16175194345) (lf 16175194345)))) (node (node (node (lf 13355786375) (lf 3195157) (lf 8781713156148537688168) (lf 13355786375)) (node (lf 8412526040113757855906) (lf 918841539252813888) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 4362575917) (lf 94569274638376) (lf 4362575917) (lf 4362575917)) (node (lf 1007711) (lf 91268592222216) (lf 1007711) (lf 1007711))) (node (node (lf 6346382602072256233604) (lf 3522881) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 15772000427) (lf 94567664025616) (lf 15772000427) (lf 15772000427)) (node (lf 98531217821732469624815622) (lf 8855256906177794457646) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7852597349) (lf 9396289548) (lf 7852597349) (lf 7852597349))) (node (node (lf 117110136283283) (lf 3449251) (lf 117110136283283) (lf 117110136283283)) (node (lf 106114751766697) (lf 8264961083723387158552) (lf 106114751766697) (lf 106114751766697)) (node (lf 15906480269) (lf 116561118134336) (lf 15906480269) (lf 15906480269)) (node (lf 59930564993069) (lf 10067378198) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 119309428007063) (lf 918841536971112478) (lf 119309428007063) (lf 119309428007063)) (node (lf 135802102669491) (lf 8855301932278463594524) (lf 135802102669491) (lf 135802102669491)) (node (lf 8117540287063797563540) (lf 1441819) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 1108019665060905138) (lf 15570305128) (lf 1108019665060905138) (lf 1108019665060905138))))) (node (node (node (node (lf 1335431) (lf 1112522164304265398) (lf 828759099599945766) (lf 1335431)) (node (lf 10478164998020038606868) (lf 783720904101576748) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 31339772813353) (lf 6641602572536254922782) (lf 31339772813353) (lf 31339772813353)) (node (lf 135804250415255) (lf 828752501791981604) (lf 135804250415255) (lf 135804250415255))) (node (node (lf 79791760605869320014209028) (lf 3522847) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 8486285992611741450374) (lf 14227767363) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1564847) (lf 8855446054063609479208) (lf 1564847) (lf 1564847)) (node (lf 15101305037) (lf 8707610875103090622472) (lf 15101305037) (lf 15101305037))) (node (node (lf 10671480971) (lf 3424597) (lf 10671480971) (lf 10671480971)) (node (lf 97318390243469) (lf 109960827043856) (lf 97318390243469) (lf 97318390243469)) (node (lf 57729259970569) (lf 8264961099116549947444) (lf 57729259970569) (lf 57729259970569)) (node (lf 7449944167) (lf 107761669537806) (lf 7449944167) (lf 7449944167))) (node (node (lf 47832447000599) (lf 774708756306296856) (lf 47832447000599) (lf 47832447000599)) (node (lf 8929043885775664726162) (lf 123155503644696) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1974473) (lf 123159530176596) (lf 1974473) (lf 1974473)) (node (lf 15906480301) (lf 108862791794726) (lf 15906480301) (lf 15906480301)))) (node (node (node (lf 2483200005) (lf 211114890494048) (lf 1098979475960266808) (lf 2483200005)) (node (lf 87421510402190) (lf 864786790463569966) (lf 87421510402190) (lf 87421510402190)) (node (lf 101717107875993) (lf 98966650126366) (lf 101717107875993) (lf 101717107875993)) (node (lf 48934106505241) (lf 891820483057057819) (lf 48934106505241) (lf 48934106505241))) (node (node (lf 1138699) (lf 3457325) (lf 1138699) (lf 1138699)) (node (lf 92919941079177) (lf 7822104113566684741648) (lf 92919941079177) (lf 92919941079177)) (node (lf 565315) (lf 100067101294636) (lf 565315) (lf 565315)) (node (lf 1585337444088922204) (lf 8560262102494514708488) (lf 1585337444088922204) (lf 1585337444088922204))) (node (node (lf 11879456911) (lf 3408225) (lf 11879456911) (lf 11879456911)) (node (lf 11142328850567594852366) (lf 6346391613663047041048) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 119310502109321) (lf 117659824472116) (lf 119310502109321) (lf 119310502109321)) (node (lf 16577781959) (lf 675621316556144660) (lf 16577781959) (lf 16577781959))) (node (node (lf 100615985488007) (lf 864776894858919964) (lf 100615985488007) (lf 100615985488007)) (node (lf 101716973740197) (lf 6641602571436743295004) (lf 101716973740197) (lf 101716973740197)) (node (lf 14430134419) (lf 85221279006728) (lf 14430134419) (lf 14430134419)) (node (lf 1958119) (lf 107764488110136) (lf 1958119) (lf 1958119)))) (node (node (node (lf 1543577607) (lf 3211529) (lf 1044942874280263748) (lf 1543577607)) (node (lf 88255274378863047984037892) (lf 12080930868) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 516139) (lf 112160789856286) (lf 516139) (lf 516139)) (node (lf 123709622395033) (lf 8707493781512778776584) (lf 123709622395033) (lf 123709622395033))) (node (node (lf 95118293049483) (lf 3277113) (lf 95118293049483) (lf 95118293049483)) (node (lf 128104984289417) (lf 7526983229984559317008) (lf 128104984289417) (lf 128104984289417)) (node (lf 125908377247941) (lf 117659287601196) (lf 125908377247941) (lf 125908377247941)) (node (lf 1876131) (lf 90169349013516) (lf 1876131) (lf 1876131))) (node (node (lf 29139004497941) (lf 3162479) (lf 29139004497941) (lf 29139004497941)) (node (lf 8781505959783715651726) (lf 7084333434206809341976) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 59928551661581) (lf 8265105215404137693238) (lf 59928551661581) (lf 59928551661581)) (node (lf 1080992019110461608) (lf 8707908119275567382548) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 31337759285257) (lf 756694358199435294) (lf 31337759285257) (lf 31337759285257)) (node (lf 31339772796967) (lf 7527082315773431414812) (lf 31339772796967) (lf 31339772796967)) (node (lf 117112149942421) (lf 738675560972320788) (lf 117112149942421) (lf 117112149942421)) (node (lf 16175177905) (lf 129755660517446) (lf 16175177905) (lf 16175177905)))) (node (node (node (lf 11208417415) (lf 3211543) (lf 11208417415) (lf 11208417415)) (node (lf 1368103) (lf 13087801408) (lf 1368103) (lf 1368103)) (node (lf 4094009373) (lf 8264925063722461151272) (lf 4094009373) (lf 4094009373)) (node (lf 104576584825608356753915930) (lf 108860778528776) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 7527046286980775231620) (lf 3260741) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 8633859947400709554314) (lf 95667175669776) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 13490512007) (lf 7896071250339426730030) (lf 13490512007) (lf 13490512007)) (node (lf 7315693637) (lf 972874285931233292) (lf 7315693637) (lf 7315693637))) (node (node (lf 99516071190661) (lf 3383707) (lf 99516071190661) (lf 99516071190661)) (node (lf 132504104607917) (lf 7822284261949826400280) (lf 132504104607917) (lf 132504104607917)) (node (lf 1663175) (lf 8855446067257749012544) (lf 1663175) (lf 1663175)) (node (lf 110016382146554406048989228) (lf 7969822184643240591382) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 119309428007049) (lf 1008895937332641822) (lf 119309428007049) (lf 119309428007049)) (node (lf 135802102669479) (lf 7822338307344378200092) (lf 135802102669479) (lf 135802102669479)) (node (lf 9003002018649834291348) (lf 13153894427) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 13724904574675183108148) (lf 15972958318) (lf 13724904574675183108148) (lf 13724904574675183108148)))))))
set_option maxRecDepth 524288 in
private def p34937 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x13da3ffc7ff114e25ae4b0896aa2bf0e54239515d849a1cf4379515ba14221728acc1570c32170a451c8a322af25ec42f5155a14225428a9c90512f221728a8c2f306b1247e4bb891ea29f131c29f914d809613aa8a5c6f30fe61a328a4c7310ebd210600788a112f2210226ac4bf09a913c626084f0a28f25e448251459f123ecc1558f98a287091c12f514180e602d289fc31708e544f63f7868ca2770eb437d803f04c144e637c851b0ea1236e21888ad12f2236a897c2f3019204aa894c8091055442e0a7818e848b06cc1224101894220e207ec0fd00260402854c4992151441e78786bca1ab207441b4fe1841a122c0cd82369f3f201440086f29e531ac4793c6bf1e1f12ac337c945128e23d2120c213048115a624a88370e721a84416876b032d15962b2866f0ad1255624a883891bf1844455c85511352216355882c85ab15543dc883908d21dca0cbc82b105a1fb438886f28323064400a8196817b092c0248719079a0b5413d40bb817a004405d484b80e602ea423c05509cd21160078847108915b6063856d01f5188e1b384b2881325dc442408d893e20ea045c70d09c9022612683fd05960a82003c05f00c2018c02e812d011a0224045862311563c847b68faf1f3e016c1a4824d10961c743a0873d000e0a6c204883a88671bec12f400780b644347ee800700020aec1618f8d1f821bec219484b80b644347ee824d000e0004787829f05463f0415d840d1f1a3f8c37d872108671d444a98955108e212c45188df04be10cc180830709463f7c3ef838c9157017c02e88ab0b0e3c42787c24d1fc122ae455805d0b0e161479448ab81160224046806100ba016c89488ab220e3c3c88685871e493c3e126874306923c9429682c71e4e44ba455d12901160224046806100ba3c3c88384c900b61d0c87485871156142c0dc8b8a9e1f44a4311808b01120234030805d1e1e441a7f0c2c307fa0a82787c3490e860934264805b1156142c7878f279fc20a82787c28d1a9d22ae126852b0a463c8c78f88ab21aa442c78b855f1e1e0aec793805306421c5413c5137893620d289ac5eb0cc544ce30d850a8bdb17742f6868ca21b093439b82c7053d0d4e0648353025500260048001221944c61ce8472a25f132429687350a1544b61ca841091bb445446e512b92f22542891d083180a035c5e55101829e072a7f0c1b9169d188e02f806100ba016c1ee8fe10c463c447b28f67069243a27f0c3dd01160234030806300ba016c00380011e423ebc7cf8349049a0a8c14d86d70dc21c7439e873705763f847ee8f8d0df622ac3a8910112a6211c451825f06020c1c8918fde8c47018402e8623220f161c78c50ed8ae21a32311c05b07ba43a4126874305421324096806100c6017489591070a46142c31190ed0afe161c1b88dd10d1a15c435085b2a2570f7402d824d0e860a84874808b011a0174894834b06920b1c15d8f291e4a22ac78b512980c601748765121898e4482893c4c70496015c01651258b6e1a32891c5730fbe1e82890c4ed0b2a13aa88fc6a50d1925b688d875090ef25ec43b495f92f2257a427c84f12d944762bf86230d19446e88a8952a2331c6c02b84e8a22f24ec48050a78fc2429a88ac97b1145444e300864aa2231fb440f510f86e216ca455c71f0df2001c00090d50ea2035c4ac825f10a7214c45540cd842e0332885c5c922150d061a3834108e5442e00480010df21c7c885510d8df2442e3a890d309ad24b64b0892ca1eb099c016485b913e1afc42d8948912f43d444b51098e2a1e82883cf1f1f5a0d247ce510585461cf43a0883aa2071d0415051019f9e43a47ce50ff849a0a8a87ec155038943ee0a781c4a1f31a8c11650f785e60d941af50f592fe24f2879c18702ea00b20c0c171030200b2878c2f306bd08ae354822aa1df1a942fb50ed9e36161c7d74243842604a412150df8422437a875c7c5107143a612687430545435638f90d4a1cf0844116487b92c221ea4aec97312b943964bd88fca1c71d0c15050e1927a248e4bf8922924f223449f48bb92fa22ea42ac855124d435e10890d6a1bf1ab411650dd920224ec45450db8d5615f2847c6ad211d43664678977111d435e357822ca1ab002400086f909aa1d44869c8fd12f6254a868c36d219d258e179835a8ecf1ccc3ae47658eca1b5c3b3485790ae258a867c4470965433622184b2a197115c1f650c988da0d8a863c24f04a211ca862c2f30655430e3cf882ea1830aac7ca50ab890642aa85fc8f1111b25f444650bd889a3eaa85dc265064d42e60ab8240a16f0eec47888cd92fa233285ac4cb099a1a32859c5b50c2142c61ca90af85e611ca856c17b095d42ae1c983eca153084c0d88240a14f0b741c750a58e2e13aa851c8a1214325e4456509f819e04c284ec1091e3523de42d88f69297210c4a586d49193259446448c592fe231284dc14f005942661098242a12f16dc2fc5095841a121c2558239212723bc848c97f112d423e10880f504594236242908b88f2082c25580d311ea088442cc8591125422610580d30442421e0989085911a25f44365083a106335c06a8af6a107034c06c8b24845708440be822a895f084411544ad895e1154256508184161a5423c821e8d8708343598487046d1b06361866b0d8141fe2128483095911c63b984710d19) (ReplayFast.packedGroup 6 0x45628b1c06f22c509161098244a2770ad489d4847898e211a311c4910c45022e263808a86a701ec1a950f9842243e20acc21502b10bfe12782fe853f093414f429d849a0a72113c211044d08be108822e84fb092c13e427b849609ea13bc24b04ed09e612582788537093414d44e7898e139a276c4c709d9142e264850a873f09441cf45c3899a170a13ac24b04e908fe109823e847b084c11e44e9898e13a2272c4c709c9103603f840ca44b1cfc912408980fe02221a1c24f0685443603d910ca1ab126c86a50e9810643a288cc4c72231430e35590c2a4cf15d4274526588da11a42085263805a1b9414f484b858a04ec4255261835200b292fc14101654976086802ca497146c925525b8d52064a92cc2c921c50a26392824922060a2292bc075049a0b141a4829ea4ab0b6c09d80b2a4a71f243a551bf8a3646fa928c13b23b944ae02091bea163063401180f68a6714cc264861b082d22b639188ad2256465a2bcc7130af123a624b90b09127224c232894711d1493e1d08192a40301d416491ea916f23b445b4905855e4802456c249098222b4482828909ee0f7430081ca87e70fcc23951b3809614fc8d948438e46210a926c7390ed61bca925c0412272434c8df43b1855e0ec28aac2af013e440e8aa8750881b09342069102a39347243a74845908a241a924c6870c61491e198810aa48b09341ff874105390a8612682a1053e0fcc1a0422d8d5a08b28f5c24d23d524764be891ca37f12fc37c91bea4870b0c871495980c21d444ac9232a48342fc253522f898248ba0abd13d0d1a055c2e1523f82a61a322efc5ef0bbd48f61248339050d135e25f84d6a4771bdc3a8523984920a22900c2490e4a48021a1c76f0685459e3919166a46f04bc04c42a380fe093420682a2a46b1c8c27a50e3849a438a919c03303c2026a918c121005948be30384f6a1c70ff4871522d818e1a32915c6f7232d47ae3a091ea92b3256443152298f8a0232913c8fd013548660fc92188a63020429845db8bb61a32912c4c90102189c285522385be487a005c00b021548863208b96a43f1f643b0521d8a9e1a324bcc7030b9a1ff2432c97910c9486e0fd9219808e02e290bc5e70cc9478e38685e923c523864bf88e108c9485624a84b8a427052c0eb85c9008205a2908c34508e5483e48491f4a41b025c43188ed121e13ce26084f2a4170f848f2520983f6011c05a492b920a25e4495864a925f093487145ff83da02e22fdc5fb0d0217fa441c14b0b92069c325888311da24ba275c4c709d524260858867121108a63548228a40f1c2c902c7330ebd47b639b82cd0a8247b2901c0410b92052c26b81a711f621f64bc887ca4030f8414451ff8d0e18a22bcc4c700a215e28f0c06323c2026a04fc249013d1dfe3b4877ea3fb1fd423951b18296069a298c735099214c48d851fb8b761a32886c349221947e637286e7005915e62bd84e88adf15e42b7868ca3ef1884346513389921ccc2989132a3eb1c9c27a434386860c5c06482fea3e707bc22751f180c6477a8f7c7f108e5102e202840b08e525ee2938760929b25ec4a686d492030934150484f909e24024b7c97912dd47b63868762a2d723f404b472d8492018404fc72d22d502763b587a080030274000809ea3d70ffc15051e9897e00dc26b510183de44028f1c4c723c5455e446889891fb455c47e51e7806e471a8f1c05523c54796124872f0511022639b8088a3c714f427551e190c623b44879162a3bf1304395860509ed47760ff82db017525ce250824091b7255c3a843b187c20ec446d8972a3b7004401087170bce13aa8ecc72507c225cc8aa91cea3af17a40c751d5862a11ca8e9d0e5120d47462f583cf0325473e37a8750a39b186434651cb8ea247268a38950a38f12fc38185c709ad453626485292299471632891c38b6e18b28e0c7ed0e2e1bca8dfc5c909ad46f633484fb0cc546ee38b85e7229d429626390a49103220448551b9a32e018c8dbc957236b026c430c93b10c146ce0fa80730171105e39f80770a15105620a8467082d46ae3858762a277091c89d4973849246aa458c8b110cf25cc43351b18c3a142a8d7c015002207128d6c011038d46ae392806b051122064b08880a3530b842a480ba84d709ac0c583daa34f13ec31450e38106438a8d2c17d0d5217e28d1c7b3106543ae24f90eaa343126c41b41cd839a3d1c0f08fc2839b077c0f28f4c8393073400e81c8a33f467c8d08f9105663f128d0c2b705723e2a8cfce831cf60ad473a519d890e1acc883519b96e210bc693422d81c208b28ccc5450d8d22fe4b288be918723e446151978e461d428cac2f1067d464e38d827c8bbf177c3465191818603da8c7c11f0059463624b840ea3171bc40165189829e071a8c3cbc9230b035c601495991da2562421c84312a1097e123803b060e097a8c1c14f032546060c483d6a2ff030c095517d818603ea8bdd0c708e61fd41cf50b9842642e4346517582ea45d2151c741054545e61bb84b891d7119447c88ea91af25dc46b5177898e1c5c27686a90be612ba8bac6a9095d45ce194832f05ea03e2121c49d048545c606180f8a2df16e43fb496992f625a28b6c24f05ea00b28b5c3e3051145a624884b2a2cf2174421c843120a13d28b2c01f0de5458e39784f5898213d28b0c4c100de)) (q (ReplayFast.packedGroup 6 0x4dc624884b88bb31764346536f8d4612ba9b6c39311c14d969b28562844711ec34b80d902ca088a9b5c447070212ea9b4c64d0d8d4d9e39b829ca6cb245444853638e3209da9b0c4cf0ac14d7e07490e6a4070154901535d891e10d4259535b8e1e09da9acc48f087a12da9abc0d702124d5611c8f7982623a6e438889c9ce3125c1f983629cdf3de4738806f00da39ba738cf791d3601ac7384f7980be01840318f78a6a7018428b872f0136454c27b52238a6a488a4bdc70d12f54d4698483af08614d3e026819504220894346509b80f2426a9a6c72f050d4d2e8af880ca69305441cf4357a65611ca003c07b06ad000604d800700014d1e463833e8faf1f5c3b05227806e07948e3d227238d4d16387875ea37f00cc91988fd237d49ae2e6926a8bcb01ec2f253438e4a1d4289cc72522714d060268195218e474299fc6e910194cf6019851d258d4c7e38d931ea677228c130531180a64c42927c707249d4ce6008827a85830b0413d53378fe20e7a960c71b00ae4b0299ac29f11d22402999c0530e320f4413d533180a2139a997c03303be25f2996c71b00ae13b2995c77105fd4ca601b809aa64f1ba436c880ca5ff0d2497f52378062017491b5325829e0f2c0c953238c3a14948555321859e0f3413d531f80ae13aa98ec57f2637185434652a9a552098246dc86111b54a8619c92a0a63317a442353178bc2175c2c1868ca62b1c3429c8960a627015c96150a580aa42924b0c05112c14b0e16092c2a5db1c34976458d8b1a1a32988c2d70e1e4c3e1e5827aa6130ebc984530d8e161d72985c70709a9456e3948031025e456a984c70504c14c1e3f085390ec14c163f08764a60715443b95301872a104a97fc13f0715237628687648863237421852a9a55205a297ec14f04814bee3948286a5f349c442e52f781060a828adc3390132456c14352f5828a1f841c852f38a861d92978c0c10672042a977c2a10dae09ec13c83bf06260d0423983f905354bb629384e8a5d71d0c14f52e9862611ca853c34d0962429a973c031025e4b9602e91f522a6025a971c07501714b860fa9140a5bf01041d68260a5bb180427c52db80d60f8491c52d9923e24c296bc71904f54ab69568952a5ab0e5424b8412a12f060c84b52d3835a0562968c07303e602e2967c2d9009201d496152cd8e1e09e2965c0430e0e4b1c1d692c99206214c13052c78b92135a962d27111414376383914321ba135a961c7370e1e4b06480829f04f623a413c52bf8e3609ea95ec7e10ec14aee18f8278a573075c95bd22f0c0e24aa959c14b018200e495952b580e607cc05952b38982211491752b1809209d24b6d13b0df625b2428c851121e13e2957c075058a02ca956d11504c14aae03b8535016d4aa643d88a6a54f012c2a080b6a54b05ec35684aea5471bec3a8526f8e4a49ba927c04309ae09842e2924ea5431c941588286a53f212446a83eca53b01841589232a4bb2cac59691898c6a2c9a1abc3570e7a43fa8aac14f24ba46222f2c35722a917062e087f502b1176e2f285daa45f01b4917529b863a4a263b79288a53322fc43a52978d7a238c49f5295872a0f4a949c741053d4a4631e8b2aa2df0e748b7528f85f61bca8e9d1d323e94a362f984eca5171dc4944c0c505fd434e869874aa50f124c25c5285974218f46d25283892642623e9c7310e121f4c3af52818fb2452293fc49b08e549f64748450a4f71a844135279916a0a2a93bc88d210149d61fa81ca920b01ac4825273879e17d292fc04524bd49c68a39162a3971c8c27a86f9239549be37c8750a4db1be4144526b8e06135a007c00f021549a602592678e1a13a292ac493047948ae24c823c96530e5c0ac4b11859a01d405b48679622068c594400f90ce003a3aac2c500ea46e23a9c7550d921d4a852c5f32149488e03b90888aa7154c066520b80e64412901c71309d147660a79104a3a3036c01651c18d4608ba8dcc34b22ab1cf414f512b89424262882c1c70396126484c50ab8e86142a844c7350a1525fe0eb920282af42d40ab488383ae220a150c2c3054125f628c91b892ef11fc84449758e4a45524b3c2af23b12596126910492c3131c933494f80e249524a3c1fd23a1251628a922a92771cc49114939898e470249bc06f241510ce12384328ad315a44aa421f8416087a119c20d046508e6106823884bb091c12e4263848e098a12dc24704b5098612382608443082c11042238416088a10dc20b04350876105821c926b10748554237841a08da11ac20d04690a2e124828a850b092414244f7898213da143c249050d13e626084f891f3146c895489f91f2227a44ac8f91129222647c888890e723e44394917928e2512476c947122d221e4a3888690a323b4428486391da218a426c93b1099243649d890c90d324ec434491592ca2452438c96510e1233e4bb88ce91c725f4471484992fa2122488c97d122123964bf88e4829b25fc0a648d392fe234a499c96112e91fae4b387ea8dab253c36a467f927219fa498c9350cfd239e49b867e91cb24c433f48e3926619fa232c8e508c921d647384649093238c232414d90ea0532007c849001d2136426800e90a321440074229842208a28fac06923e946a60ff91a8a3cb01bc8f244178992105a8f8c51723e1464e125919284bf1c0412f5159899a) (q (ReplayFast.packedGroup 6 0x389a719c2b1056e386a717ce3b056238a26d7cdb1055636ba716c2b9055a38c2712c2b5057236ba711cdb90566389a710c7dd0e6e51da6f3c21704260d240954ddf83da02ca6ebc32301ed372638a832504f1220e6eb8883054a37f470482b51be6379c6fc4883854a1a246e481d103f207fc0f98ddf1c4209348f594750c5a388c44190ab1c8237b47028e071bba3804709806d23bd220e126947503e607fc0fc8215042e143405591f9005a240426483dd1bda38146ee806d1c02381c30388829c471c2439b8e4a9c4338846ebc2a50a8e375c6fc4ddf854a01c403a80771bbe38861528df91bc2379c6f94ddf8d16377a6e4cdc91bf1377e3e985929b930a946f38dc9042a084c6f68073038e071420083fd1be637843ee8dde9bcf01247154ddf8eca1a2429a85490c51375e3ee87649b93377c15280bb1b92011c02585450a5e1a240cc862b0d0a17dc7028dd71c0d378e34287a10e2220aa6f0cdf5055638226e4cdc91bbf051c6fc4dd79bba524c7004dc9a8be066415286850d1202ec059850d0a8a151c297805b00e201d431592730bee37846ef87151c5609e41928dc91c8e379c72694931c9d372612487251bae372471a8e332566378a6efc6890d0a17dc0cc862b1bbe388471194931c4a0aac7274e239c9a0aac7114e219c420aac7234ddf9bce0aac6ef4e2b86424f3a6f0c6890d0a17dc0cc862b1c5e38b47158de12927181c2e481d7172523f647e9232a6431c6499043d18be60f42954c705076a4aa2a48c70f0fc20b4c3b0548f914644eaa33c71728cd5236851914289eb144c27a548b8fc20b7497954898bce2032a43c143008a02daa42c2a90131520e1fe829aa90337d41588e08a8ff424c2544e458a3e148472252eb81064baaa3ec8bf11e551ee8418ad4a3af085410891d6a8f3156c47254778e121d829a9c1db0c0e4d4a725c7db0ebd390672094770a22146c7254e419c82391c28a8e44a8ef51dc726545f8e26012c29d945ea8af515c70054778a1e393aa3ac215042e131c025802c9b9b0c9c3d04dc7842a085c6e391271b9951ce22282e2a8e31cdc3af54678a6e519a6e6c031006e3732a37c73728dd477e2e491dea8df0b2c3af546d8e121e84370875c9b8f00d40188dc6a803014ca00546b8c0213da576c0d915d951963899464a8d314dc2b994678bce1392a32c5730fa913de03184f687a30f440ca515d8ed64572939c21504221a14344818f24e60632a31c71328bd51861378326a317085410b86ef2315517e2b984e8a8b7018c159945aa8bb0ab4a2dc1e5013547e610a821723f11d363e4874ca8ab515412f545980be074c04a54579c0a14447045455915221840004db59b6a015c0258dae9b6b36d40248e20a8231acca0851b18c020f7402f81d32361514e39b829ea8a3186c209544f8b421d72a26c4870951512e88a89530e9908d60ce8234a8931a9c89451df8c0a24ac8ef52c18e86020c9605447879a09daa22c0d90441510e3208b1ea8831c4c38885f4a87f093c126835881971aa4065868ca87b1a549be543ba1ae0134a0241c1837a070401654398c5e18c42db8668a8030f44a0054378f221e1c37954359006201c3795433811e04d2a18c49903860902a17c6e30dae2032a16c695281550ae24c81b1047950a60d9823ea84f06cc1205425893206fc11e54238d2a502ca10c9270d79507e34a940b283b249c35f541b912e1b02a0cc6c1026221ce4398948a82f024c09a54158e2e4294275941381e208baa08c2390623225c35e430d86221164186540f8ca24fc2a06c1030b2549269248592a81711fc06982208fab1f5404e54098b6a18e42e954078d5e20b2a02c6af095d500e23b93baa0173a4c80d82b12015500638c827ca7ff1abc85653fd887e0a4417153fb8a0e164a1b0c7c506bb0d84234835ca7f305f411453f78eea20b29fac7b527d94f5640e93d4a7e734b420e8d4ea7e305f42fb53ef836e081a9f6c49f10714fae35190aca7d3435c9f3c57711094f96350882ca7c71d0414e53e18b7e05629efc4910715434624890d0a7bb011c05b53db888612da9ecc07b05354f5e178877901b20c3a9eac1b908254f4e24a84b6819b155c06653d182f6089a9e7c71504f14ef624893bca79b20ac416933f8e224cfc3d053cb8fe6170a9e4c3fd00fe43ea9e3c71504ed4da634e9368a78b159c33a86b8a787095418583b988c60ee29e0c38309754efe38c8715105d437e07590de917b22f41de53bd86e643329ddc2f1061d22f646788bca7731c4404e41118aae04423c4c7930f121bca9dbc43b09654ed63ba832ca73b1a8424d882d106e20e43c6939c81bb039c06e53b385e60da408d87c5093e0d7a9d8c26507a5037606e802c8223044406653af86f2099417153ad872a0f5a9d5c71309d54ea6350882aa74f1a8c87c84af009a037c0b6802ca74b235c44d53a38d424e029d0c71709d14e7e39e829ca73b1ce40cb539b8552408a490c89512414e66351935ea72f1c5413d5395892a12e49c9d0d70d5e0c8c416539184ca0f529c7c36726e14e362db862aa71703a486b43eb85020faa9c4c6550d8d4e1e23383d6a70b060c1eb538380f600b246cc8c911b14e063cb882c90eb0e4c140887511920cf29bfd13d10194df60af821ea6f70f649bcc46d06514dde33a8566a6eb0624257537386e6) (ReplayFast.packedGroup 6 0x129a974c3bf25d152f602884eca977008c0e554b980e208faa5bc6ad0aee439aa5ace791f3252ce03a829aa963032417f54af89b219742fd54ad86520efc23954ab8f4652a6250883aa94f062411754a58f821bcaa51c8170de5493e354924ea9430bdc981549f84c2428c91c53f18cba4fc2a4ec6b50471526e2438238a93303d419554978212066c11954958f764c0aa49c8ef094d520624c8472a577013c95d547783461ad411b54758f460cf2a34c42f0959518e236832c8f5f0cbc19682f3071d1ea63d487af0de5517645f830ea8b70994176545986d609c4a2ac2f306511ec606b94328f571eac3d886f2a6af12349ab52ef857a4bba96fd2c725bd389e01f8e268b5b151c2d640cb8422032aa25c06128b9511e28b945aa88b00eca2a51bf8a3646fa97bc74325ed483e034920ea2b7019c8ad4def8a3637ba8e5c511239547e638b91f8851f0dac14754158926444a72ac6b11ca9388638f8e209bb71c146ed44f580c613d29eac49b27a94ff605293fca81f16dca0742358d6a08d29bec03328b14c1e23e937c800300c40005139855e44e294ec52125394a863869306a4eb018495050dd80864372107c15524e90536107814c8fd720843f543b183aa0ec29e7c47f24e54c2e021930aa69b01bc9a653c98e32511a4bdc73512f5479e28e91e6a4d70104935538383de4f229bac6a926e94de635086c685831c3c160532381024c8a0a8c3c902a1388e38b8e22a66f1abc41552698a8249a2855c0832155464e02b9192a5ff0844417879b0f161a342de86f2a49b12544aa924d106d4b7e0808e4f21521ce440f52c78926509a946c6930d7d0ee61dc8308a4e71a6ca22526d8d364904a225253a1ce50ec07d524f895e439c06190f2a48f061c1175213851a4632906c477094d47e627286ad282947c634c940a9c6f1a6c71b51df893a04a411e46218e7e188428551d781d24f42147c28f0f62258a8dac19b0d8545ae35886950d79237e46f8236a2cb11a41bc8328a29b108c2564e9b84723a6c09951278d6a067411b50cba12223bc44d88d7084a432c253511386fa12e2871c1030471395e08c90989cab18d48594e4f894220da726c66f0d7d392e0d88499081d391e3d981009c8b11b413283289c830d6c1af80c3270538f69bc83d49c7704c4435886d212224449bb82389c731e7c4424e3781aa088271ac49f0f6a20d2719c4630906129c718c3df067538be03a82c5016d38b602482d11c5511762a790ec87e31c448ae43ef87e211741f74e29806a1bec4be4e278b960ed40b4415182a24cda712d0e5222a493a711c0552519388637a92529c3f488c29a870d229a37c49344e1b80861c1c26b4df18d4a153c89245ad8e6e0b3458885ad0ec137be157926c9bcf01cc0a781ed039537960ce819f189537766e1812f1ba1376e1da82609bb31c4ca344dd7a89609826eac2cf07ad373e1f082889b97010c38391429423085410b8a0f142200b26e4c79901f136f601091649b7736dc0ef91b5115136e623588389b6f1c1c96f4db59b6a2ae40b08ac89b6b05940b18ab29b67228443e81a69b63058c1304daf8df213526d5c81d0c6136a6291946292f3148c2b991188017002c6fc41cf809e3722005ce0b039e002a441cdf3055237d2432c0531c55073e3ee8709054a11ac90287d31075002e705884f11060a9410a82131b62002c12987151c560c840299447002200bc13b83a110ca52046da8db91b6e36a46dd86f90a364b1c2e488ff10f624b44b5921312f236ac3f38dbd080207140e781d122252196705800b054a36c4715801108d647ac8dc883a8017002c716468980f6379a005c8831b5e36cc005801100f63754344812d025e375c6e74689854a213c6d888831b5e372c6f78db31c9e002c0418e4d0c0e145c713803503b6017c906400b854a213c6d888831b5e372c6f78db31c4e00d472781db00be1a248f58e570c5a3764005885d012e143428b90ab1c99002e30481db00be0a948a3886510fa47c472692eb125e0cc41a483dd1baa002c0d34dd9910636bc6d98211025a379c6ea812f1b9e0c8c2bb80fc9b970854344821300fe10341fe90e30c52073a6d9c2b71be536c64418db11b66388c7194db39b6638946dc4db1910636c442782a51c560c84029804f002200bc02b91b90fbe4bfc6d688831b620a946ec8ddb00ba372c7278e3b1b9e391c28e81e5018204bc04b92e510ba3934432924725d5372e02e8e45057237946e58e371c72078447c812f22d536c67148db91b620abc6d94ddb9c7a0ae472a4dd99bb60ae46ec4dd78422085c6eb4dc780aa475a6d7ce311b5e36e2427ce210b42386c7168e21028a1f7c1528df10e2a38ac190805325e60a9413b83a1042e08548938dc71c0238246ee82b10572147c6fa8dfd23d6511c7098e0f0fce49ac42789789be338b471a8e2d054a37c270dce2d054a00447158e1e9be3522c70d4dd59bb60adc6ea4def9be20adc6f74e2d910636b2710c8831b5a1f7c15282150d0a1a241098e210e2a38ac19080530022015c13b83911c5a511c21a84430bfa38047078ddd038a17346f681d3172d38b615292f31bfa0ae47044e299c5a38ba710c2a51c3f38d4a4585431c37388470f82b3055a386a70fce290552387a71acdf3056e3822719ce3b056e387a711c2b91c4538c67198e310552)))) (q (q (ReplayFast.packedGroup 6 0x114059559da31e08f2acdc6830b2556662a78592ab2f01cc0e254b584fe0a74a5a873705723eca259c4b31b0155ae02280b49d4355ac750494f80e204ac009894eab2b023c1408e76ab27023c2138e7a96c7359409694d118da3e6c1408b63011e066c73d8f6900e643f4a8a55918ebe4524ac7c7331069563603880b72b17004c09555898a8e1d92897cf691e3a01e487e912eab0b561415982ad1f0d561673b82a71ce9559eab382af055a3a0aab3cfa1057239da7f5cfe91fd61f247f3551391a6222aa68c427173d1a2617b94e886a734046288109191604b45c1808f29a209fc3449513072a56141a98e62aa27322c6a584272a2553465c194d1072a103ca8a8e631b5a11cc03c82f5025554560399567016553466458d011a965454a68558782b60812aa8c2412aa24262ac2d2af2acf09bcab346898d123742788c07b00fe3c42ac1c7a31071558eab1807303950d4e1a98472a25f37f478e847300f244baac0d39f27c620d2abfc075120155f624984b6aaf70ddc25d55799dfe3aa40978f32aaef0a4c20854e5893e5392a2cc49d215d1e4e3c99458a16718e485955758386104aab9c19b07d955c60cc8240a94f1aa4a53556f890a346aaadc49b103a556aab6c07f249155ae74a82ab1d8d55a624184250951559e02383d2aacb558c0e550cb907e432a5bbcb77085e10946434b7796ee108c5a84b89811e024c5c4496589422592ab1c397029e0f4aab0c46d07b1557e08090990f46040c19f555d903a20eaaadc7b3107555665cf842f19411e961e683288f0b119c3d24781a482086a365c7850d961e02aabce392aab304c6cc84791f49554e22c84a6a8c7518c1e954e58f821eeca7255518352463aaa7c2fb29d138ee34b8e3a8ee715543dc8772852b1efc14a883b0e660ba2aa6c1012a9712842c49098894b4ffc2525549a41a51f6a3e940287cb424408483e50cee08e2aa3c00b1b8655165db80d5192d550ea7d8e36aa83346c636949d1b4554f685a8196aa7320241ec551f893e1f041ad87412951129687584a49f4b490471b44a5894a3e9468d8c132a3e224445f8da719c6034ca0187750ef222146cc551fa892338c8f88d9eaa1334441408d58a6cf2024a574f439e86304a7d2cc1308f23e9471c94c5230f3664a9a909581aa421a7d2c479094238e46cc953501aa2244438951f02613d0e23c94cb094e23c444695349303042484a47a5872e5492252c4a508722602252d0eb094a111420d812d29961e94aa1838711e2223409694492a7e03f4aa091871dc51e9625284450602532c20d87c707421e5c41688290d1e0f341e78e472a0e274c4e78bb717d62f4ca91828126ce4f647d18f871e861ecc16a8701007e3e94a1a82630ed21c743d288a0a6cf53349b38f18aa0f11e425388f1111a0884067877b08d20cb2936c80f23452606252883f89361dee3d98838894b43ac25244d388f249b2252d5390f8e0e84096953d094a5424a838c131a3620fc4c094492a7e44546cf95351b32224406a88bf2a8a338c07e82f128060c243ba877b04c220a401784d3100e13b4773554586f609943cb91731c8a05fc1e9553da99654f4aa188f1111a04b4a24953f01fa55048c38ee4aa87129c90684791791550623c94c71c6e47c466a553f8f2a2212a9ec3010f8e3eac1bd94490f2e3f1c442953d0f66468c7e493e30ed23e6c3be872912b554f638086ff1f1654ee9968fbeaa73532c6098479095651244788d9f111a47c4a9a8ce30f322212a9bc4791c6d256e3d2895aaa6b304c71b8d9882d731fc0848c1882cf06dc281862e800705ac0018166aa671a04343857caa630944a73552f8f6a0402a96c1b323bd53ae3e294eaaa5737e4474552985ee11ca1f2c20d212223141f288e0a4c306bc930552780e202daa92d18f213131ae6358d18a9c703d4a715523975e04245e955218942547e0819098a31f04948c751a58ca216dc8d25231891a08e2093c1272461547610a8397215d0476091811caa3709bc0bf83daaa330614a0955179e624f6480f55159a02352c64593d9084e5442a4ec109091a5272a89cf1d27b23e6aa88c2811f35543ea01950d917e2242a85c103047d5426650950788463592a82cbd31c6e3432a81c26f22e1432ea6591a3101e346c6b28b9f18da066c8659496aa0345fc008917c853f01fc14f54ff82e6061401654fd9aca10945cf54fba17e12aaa7cc1b123bd53de8498238a9eb12142438c32a9e71dac1944c6b821231aa4b2c96500f642625ccc2810846407a5a5cb9903462d2aa78c46d07a9047608e802ca173090485c81ca9abf2ddc6af819d188d53be1cc87f6a9db0f541eb805304f128be42b88f2945b28b451786f2910f221c47a54eb893e52a4179812923be43dc2068362864b0624354822f064a0f6aa74c5550ee5539e1cb802ca9cb42bc86383990de50f9619d83e50465538e356822ea9c3073c1ec54a39036528aa6fc2f906c5537678c8f1705563c92947d0c7251e11caa6dc4870906311aa6cc04f2599532e24294caa9af439c257804d22f9535685f84aca9a70a047cc54d185023c62a67c26505cd533678b8f25056e0aac73194b31e31532e2418cf4a1e3127c87854c9873211caa63cc091c6e3642a62cd1b021231b2a61c6db0dae207aa60d46307b1257e0478b9e8f4b257c3d254bfa126) (ReplayFast.packedGroup 6 0x153c0ab4b8990124f4ca9f8d1b1d3a11fc06982f122e6224444688bf11e20c3c3ba9191094a20fc5c45191905a1a3c93e8976a2ff45fc0089190a4fb04247238c50a49b0e54aba5205891a2314ac1833ea2e711fc8f894c6a25f1e0c4aa501387ca222a802d50d061138c644c889d109223247184e9d86a6338a74cd4b108e53a2e74c8e8b056a3a723d2d5671cf63e6c1588fc486a71e9499b87a5104a0d4c8024fb7a7263ef21a9c7a50d5e08441a9849b218e42d47db5005ab4653343d294fd27263eaa7dbc3951f6e126ca944f438e62563a412c3cf28091e9660990eb2892568c23c87a5218653341a98825111a23c48029391072a2e223d2cf4306a60d946fc88e90f4a53346c094fd20260f0c88bc49f215d404e1b28faaa00b10dc5c44f439c723d0a7e4c62529513ede24d8395100e50d4a5195769e870d4cad18fb7083610dc7a14fb7ab46304c40487f9299a0d4c1328479104a2244447888d10e2247c4788b89072a0f4c0ad8b9f1b32367c34d80d5281204c46d1943129892e26a7e94cb094d299e2da88df8d6a237a452c2f306ca0ca23c1c7b92b750d4e3d2812d06a61e0c5c488a50eea1e5c3cf8323071e551c4748a6708a12e3e1548ee0971350141e78b62914b0d4c3d288a5299a1144474868510592dde8428134914b2294414496f8d32555a452c7a506a61e0c096838f299a36041e6880708a20e5420d882d0d0a1a3c24d8e472342431ca9494f52a0e274ca51482588f22ddc34c94c6902745fc00891708f071e0ca6683530f4a37e493e4783a99a0d4c3d28df90f06204ca0290d707820c74239849b08a1204e3c1879f0f2e1e743d28df9299a0d4c18083a1025a20947dc8451072a126c2398e8d063a3e241ec8ee30e0a00ec13188a112de204c452954490270f74975924507fa51c47d78fbb1ece3ecc391860b0fce204a452cf891f32451415492051cf2106402392b4904b1e0c3cf878d0f4a37e4a6683530836209422888a50936431ca5a94f52aa922965c18b8917e91e0e1a987830d5e50141e7882e8f0720a41a994cd1f6a37e418083a1025a0f3c1e68f4506523e24197803f049e0bdc380826311422294454914712ba445c5c791730ab21aac3c187691f6e42d4add4b8f901200640228051286a39e47d6871d267a3ec433486630a1a180428084f71f5d2e261e788091e8a05846ba47cd925e164a365c1af047d12ce259901327363aaa259c7cd05620adc80243c789f618aa1a9c7a506a653349268dfd06020e84259855921861e7c7e3849f215e0f1c1e48f8b1e8e1c0401f8263114a25743c187690f8a3f22259c4b306a653343d2924d1bfa127c8578b8904861b2a5c4d40507922d8a365c3530f4a53349268dfd11d21b2ca6d955496ef11e4a63821f1c6e05845c74b638d5e435c191882e8d970d4c12187a506a653349268dfd11d2352cac98b8318a2534c0cd8f6900e643f21a9c4b30f4a0c041d0812d071e1f1c3cb9515299a0d4c1098b63072a11cc8ea95bf06260f549268fc70d963b925b1d4cd025a1e94259838f16a22d8c5bb8c8a96c71e9409684b3071e53345a88b6316ef532c3cb8e39280e55525b1cd012b26352ca59951096a32ddca688c8a86a75334a8a812d0f4a12cc1c787970f8e0c041d083532ab237f47e38b51072a11cc8ea95bf06263b941ea86cb9f1600ec3808263114a257436585590abe388c7df4b51825a1e9425994cd2a2a0d4caac8b63190e2d440b58c19033644ba5b1c12d0f4a12cc1c794cd2a2a0d4caac8b6329662e2473d55958d3211e4aabc161043d545625993932a2954ae1558f9aaa2b1e94a668d812ab21204aab44b3896654ac09684b32b2a5334ad787a52a2a564e6458b832b26352aad7c2f32b5e01c403a83588f871f0c4808358ab471e946c055958966119c24e8497299a534ca8acb771f55534e3d2812d19162e0c6a5951518a153363d28a67894a3602259c7a514ce12cc7d584a52ab152d672781010e7254f2926d5591b01299e3d28fab0936299c2528b7694cf322c6808d4b296a534a3d2c7a5134b1104abd47a5a71e32849e984350f4a12c41bf95b9134a4f6414d947100fe08f45338321298a5332533d3d3086a26949ec939f21d256da4d2d3d30f4a56e42588435088604b45338775062e002c23990c70732493400c80211349299e9e98443086a1e9425889552b7204b4414882d10060f0c3429529106e431c39c86f31b7a00644d2ca5114ce269405995948f4b1e9425c5509879e08ba746c3bf06351f3674682ab1d2d1e969e9843508d2124ca248e392b721e943cb8fbd2b8654249cf93d928e23edc78d8fb30f9a31aaa84cf992b465422ae1c4ed265a014419355a386020e847d695c31f12451402187650ebe1cd428695a2ab870f341e58fb90b9a3d123d2c7a51051570600c802b031d56fe239831307a55346a688d64ab6f566c416554198263664adb9540ab7b20e441b87b9294556ee3df9434ab73201c3ce8828ab6f03547bc55b581aa0872a8ac08f0336109c7b495151cf556ce8c7823e9713167c5c455b18f1253a437955afab3e518405955ad872a103aa5cc073297156ae0eb8e6a86370c6c2394dc99b920c9aad4c24100f24262ad3c18501de089aad2c047044d568e7cc8f891f5a3ebc8b18707120e445413155a19f323c6c19c8fb6ab3f)) (q (ReplayFast.packedGroup 6 0x43665f180d51a65433e1cf8e3b8046005407c4df788420eda68cc4792a85344644695ec9813058c60442e5849609341724c6b8b1208f262ec7f910512f260b295de8bbb084c355854f0d1a42d4861879f0b7617745e490da9867011407c4bc981e6038c0dd959c94a3124c8674a03883a350a4e9c88b1122234c43883e92a1604c24e7c81d2451231e0ce81e6894b04b4995446386965454acc43a59b0210ac5cf415da1d60e920a6c15d02990f9686c821a874b338c68d8c13118e12941d28245139e350c246810901a611fc10582f1230a2f243d1889911e208e433586771072502c24d888b08c60f942538d4a939f0bc41228c3b18a253d45e488f1241a20fc90943a5825a0e341d28c12874f126caae43a5825a37ec6fb82f1048a034c771917f1e36042461d8c5129ea0e9c478920d08c60e92252cd7f094922e624793b6894b231c45c89d3175e273c5e9952305e21254902886b107220dc25287bf0f72300c35581969173034c23f88c7048a280c61d8d4119d604241788495240a57e445c93ba9407280c68c8a51149e231c61980d308fe125462e845f091633d4afd830f11822164a8288850f3656f262eca51149e30cc41c88370f7e1ee40cb86ab0d4e343468894c51c75280e4638495107220dc3d187bf0f7231748c2848d13fe280c0cb868f12ed31760848c6b13fe280c0cb86ab0d4e31743bc9172918f231c671518585e22f249a348c7982657f44638d1a9793034c44683a70ce2502a463cbc9118d0e96069847f0416502c10d86710749231e46384851b01231e08087a305e2034c8c2940b0ce20e9c4639299aa420cfa8c2c2f10942222c462955e874b0eb41d292990611118e23d8462979351745e48245196611f41098493218e555c66a8e37112221c48c29521026151767238d1b0426124c8639557048a4614b0082f108f64614a2e560197c6350467595f91a6611fc939d3bb2a1a49caa2ecda72a6a3664448877928b911964678464abff082c6b28b9f02be0e4c449821aabfb09146a155fb8eea1de44428d0cabf31dd43bc88851a6557de21d84b6874f11fc105888d1176212410d83a70611484e61d841d188d432e865888ea163013485843558736484a064c3550191118e445889111c222fc23183a3061157d61cd8472abe71c3c13d55f183724712af7cd43085a2e7aaf6c47d0d32059410f55eb890612a2af4c047031951de2459476abcf0bbc19555e5911a087a95fc057257d578e44788cf076d4e960d186b507da4e9411b55e1abc2347c2148d4aabc3107c2118d24abbf43641dd55dd802a007405955db86560ca402792d6abb3009400b80f8aa5754ac7e255d7809e01341e955d5a39a3ec2122d0eb0489574e2488375097157462688ee6ab9f1c4c2a54dd59baa0f62ae6c5932b9713ec2d955c98eda164aa66d4cd105d571e8859288ab8b006c00880faa4231244342921112a9570e013801901ed56fe2a7859509d6436aaddc8090d4e20baadbc0451c5d0d46895849d09720d4408054fda9fa36023e6c7cd06c556be09491df0f8a48a4ad1d5990b2a489217cc2f901c2154aac9c483094d563e387870b07b531960cf819b18c9560e37486e1103d43be26c90eeaaef1d0440f557585f20332aa4c24f049a0d6aa52c55522494f9e9d283e8a5130f4ca8382789baf1ef4a5241bf8b6e193c35284d90be906ee0df81bb00590d4e1a987c380fe0d621e0c04d009e0f6a1a9c7c306bd09161a9812d2b06375c1c6824521ae55d4771424586a6091409695831bae0e346fc841b019e4f9c3579405079e0f044178775251211cc2408d811a36552467153e7825a0d4c9f380fc9baf560c1a98245025a55dca9f8825230a3b8c1c382c305ba0b6c16782a51bad560e1228353025a110424a9583097139de35291249ceb3a0c73b82ab1ce9560e3bd838a9baf435c3e38353074254fc8c28ee11dda396c6eb8edeaaef2094a9f80fca65703f47719185a30a2f2406a8cd4904b209499b40c981924caaabacce301a6304a6ebc7250df600d46eb547da8fa5512ab3c6af0422501ca5a876b020155663ba8828aaaf1aac442878b296946160699184aa170664a8554b9a97202d2a8cc6ad2a31551e2df868caa4b42d4a92554588ee12aa71dc7791c7546064049180aa2b1654855547584fe51d2a88c71507a953b644d90cb8812079a71dc0d71c75129606b8130848b091410886af280e12942508101218e1daca5a44a5825a53b41a990cb071a091499b94072892084486b92892a221294a028fab079249fca7e55119aea3404628848d02121dd40678e3b0aee35ba865ce472195541e1e9871907ad432ea769507094a432aa83d4ed1b0152061ca9480a9db091410886af266e125486390b5225d534e0f3815b2809534632b85b2a99b0f5438a94eca1ff0b94176807521fd531e9448472848b09146094e9d8d561e5441742459a360914a24882910561dd43558e9d22e711fc06982f122e651c6a86830ea73701e40e2534b82ee0f5a6bfc4950ef52e2624a93da848b304c9e98353025a2024401880717120e3474e80d3048a36047d58df91dc653f407e849b26964a244424245901212946808d7f1aea1a641228c5124fb04244bb4245894a11fc0698d01101235d48f88891117e4eec3bc8d6f0d561a644bb84a10426040c11f82452323) (q (ReplayFast.packedGroup 6 0xd5c41b87a31e6a328478095f72b02002caae90c72a7a1aac3538baf091a338c12a847b05e221d423d8beb1aaa3564111816511792ebeafb8baf184e311c23e825505e2122443ac2811c3a21d22c7c44f096d0d5e87589550f7236f424a88370b1e084425c9359096e0df41fb835708e64a2c17f822721ce004c92d54c78b3636629dcd3372772501a9cbc32b00a64e5aa62c2f1067922f6448888f117e233c18595430779163e9ac88bd248a163aa2ec43d0975002e34293f7001522f645e848f09713d063538f9f105522f69ac8c13173e49146de837d2aba11f41b9815f28ba338c12a8f410322346c35382f1105a20ac3ba87f9117a0c2aa2ed2451941503e0b295e32bd949166de9149870248520aec15d250d3cd62498e569b7b024c596494fa122234c470823306660fa2049c245012510ee922939f1065024e21d940f1e6a126c867812d093e0e3c049844b1b7a040ca8b9337280e1c44650894f207645243af873310653cd60498211218e20e479a8836a81f12540498211218e20dc4aa8f358f721efc798c211281d163eaf78ca08877517421d8093298e53749ff954d08765174a6394dd01264cdca03871104221abc875812d1406562c41987b90f7e163c6de94c5266e501c3888f35280a08ac0f781fd101a3c4c79987ef0c1218b46d14dbdaa9a5314798458f8b1e44f46de558ba9ba1c443f6956784562032a6ed4fd048a42f2a63c0930422126c41b883910361ee46afc6af218e54f25a5cb4b1abd517621d9214a81f1abca9e53c78916517221dc43b012604b49c990eb071910ee0499337280e125425b836d06ee084421d940521ae0544a63539b8d52503a6ddc0371b75480621d8441073d36f61d28dbd0de547ce038958b016943f6203847298cb58249cd4b4b98ca2d2a1abc02307360d5a867d5e1190e320c20e8c8a9df71aa42fb495f894208448639566894b11347e64407880e580a0aece4f2afa1284120840122560404108960308e603241bb91d523e6089a049c24502ba0a9404984a51a8643acab98fab12be126c225495f854a20e441b895f1f66491477d8f9911060ac40248e789df73ecc8a28f8924020adc73c4b8f9dc639e40978f1a92bf56443e990fc929f0a9415582b1201e3a8c0248883a5ae09ec38a8828894b4854049c15d054a04b477d84a511060c4c9e38367092a05741528245129e113c41b82a5092a09144af95fd171e11cc3fa839f002a09ec36b82450fea0e7c40f81550b7e024c731c657078d024e00e8015054a04b405b80931cc5257e24a821323fa4b7a4a7c4a511060c4c9e38495087a253c23983f7106d253e25293c706ce0574096821312be36b44a78b8fa98a3742441c15d054a0914b0384a506ce1254ac0954d025a57f4a6e87652b221b6c2ca8547171e433c4418dac971f398cb05812f171d582e78b82a91e31433e86791d4ac13008c00e812a971f2e3c76f514ba16a452ab03c495106e12949e3815d054a0d9caa692452bfa537421e815d054a1d944af85471cc7531473154dda98a5372afec58912a9024e0498d8aa78f0574152812d27a63bea780c41f1ac936f66de802702553bee875838e894b57f4096815d054a0e4412284a50d56350c77d8f8926c64f1c4134efb84aa338a72ecefb1cba0ac478055578426431caab5605892a56443858709105157f624a84b9025a057415295fcac070554b00c7f5073d57fe1c993a589164e92afed0eb071557ee353882cabf30954645557b888e55eaafbc20b041a2ebaaf3c6a70be90d56081942a835706ac1aa55df888212daab9c4291b01491e35480ef248d55be06a8b771c6d557e9c99286a1fb1c2c4144ce180fe43f2604c15f1811327e64f825519c14f7e9ef84b6aabb4d8c9e38828aaab033c86b55438ff255620b5c39302d5550623a83baaa6b11d423b8cb2aa470c8c1c655158d524492a85d5c52ad51b2e8c786cb0059541639f914aa8bb226c46b945ca783111c9e054f585e211ec42454b58f325262a2ec393084255ca9dbc545241143fe36b871521fd4db621083baa6575014a1d8192a3230db41bb94c6a30f123cafb50d9917621241d4830a82bb43ac0ae5087883a52fa5e4c0cf2bcd05ae23e8bc882bb304c0ae816b048a46448c38c3b19d6349486c8d33021211e48435187a3224db40b5815d08fa4caca7a8245230d2f265e495eca6db05748c890d5298a5502995cd0118a235bc084932aa10f421c71b48d1821237421d2c025003e04aa0aecc13048a350c0ae816b048a23441d294cb230e464671c815ca30f280caaa43a5874a06c411f810308fa38e48c349d38f1a1e74a5145dd8942084c86389d2874b12841d2956f2aaa50c41208213218e430c35585dd232123466c0816ba1d612540ae82451c7223448bc8bb71906325c0b5847d26571a6c06a9087044123460ae88d11941294621083ec91a3304c1228d431a360ddc5288e39092a12d420d88b911a235924e9c82d0f1a52d2468c393091211f46cc953501aa22444e98871026237ec199932a919712249b6485988fa082c46588d111c22164338930688cb057c23e820b268e0edc3388464a68f11f40af95e3260d4cae23e8d65091257fa909c6f329461efc41d520d903a4712902c7972bb620a2501cd81140635928c2c39d082145fe1b2828d092e258a8b9c52f0169) (ReplayFast.packedGroup 6 0x131c264850d0dca1b74290851d0eba415ab54c4c9098e3f447ed85131d014616359848b23095a9e2648fe52d4e144c74486dd0dca4af47de56a7898e3f62b52c50d0dca1b743ae556184ca558485d56a386d64312b50c5a115114d9606a9364ad3f223c48f85d0ad3b385cb4dc6c521690fe62a3930487e70fe41f956998dae1b843d0521980ea4862b4bc12f0129483e02f920ea3d70b0c8f5474f8df61d3a907c03503b20acc04d5041818204bc9074ea5a0823a92b4ac8092709135637f84d4910322047b686091fc5220630386051ee921060a58840834b069444084f8ad271504386893aad2332846d387491b15135e02184d6ad1f015c38d91209bbf01cc6ef50098a5e051c80444d5807a1352b46c1dd256d5a2e4a8914709e9438687086ba89eb1c8c27a568980c600cc0ef809aad0f051cb3d568583fe5a0a987c053261d5a0e0a380ba8e5b0ab439647d78e621f5a45bc7db0ec10a2e45b828aa8a324bca2890aaad03017c0ec9328a64b014c992475392a61d4a421c843128947a637c851f23d14bc6030812f25e14fce9f98d68826f04dc8be550589925412b3fc6f512f90f4602b83d089ab157c26a53298a3e4ca23a6c6f50e9959f6a2f8ff8acf701d402482bf016d59e6362931aacef1be42889196aceb1c3c169832104ed59ce73a82b705623e1ab38d0ab2cdf15fc892494f890e11d41c984a7129e23bab36c161219625bab35c37f097159a624386b31e4d447e2a7911e84c700fc38282628bff01cc02385feaccf445498447fd88de11ac20746cf8d9e1ff2b32c0710169536616994d8a90b00d4a4254d9863e5362b31c60122c14af62a392bca2c31cbc8b052bd85be4af2b30c3dd2afd3e6e7c58f9b055239ea6a0d4fb2101327e64f8d40acbf0874b2ec9270d75596e0cd848b062159668ab8236acaf4c1c8ab9126a70b0e5421c9384acab1f44b29c8571285593e34a8ad4ab6f18ec36055b58cde1b02981c78b260541163cd8805105d4106822851f0a32410299cc29d05361b5c99c490184ea09dc00886d7120155d634d95b4a6cf060c9b353f18d524fc2714c2b71c51511e01a9446845b084411641ab887e06aaaa7c1412b6d525617d94949bb700fc6ed546f8e1651baa1ec47d2879048609095748f7b1ef4aa748ad80de22b297fc6af25fd4f3635093cc9c83552472043b988f60ee29e1c47b27854ace03492b2a2ab01e48aa497f897e25fa826c61d2c9d3cce799904d2041498e1269262996f4f3c65b52d382de4b4aaabc1092aad59462439126a4630424918564f8102142aad8c01b002203da8c2d0070d7d411e2bd9184a08b41142899046a5174a2c2734eb98de60bdcad84eab88f23c9a753ceb11d723afa752ceab1d4a1444753564d8dae142ab25c47f043d47fe8ff8592ac931b04b23c66f09595916011801501f5590e0a9818eac73092cb1c55038652540c19556418d5e20ba1e0c3c122e14d2e9a583d507b609440c58784a697049408f824b04de463ca98934aac3b587458f44fd89fa1d12a40c213290158fe3cb95baac7b4294a31563ba9fe12ba830c0cf20b311e41105055a0aa41642899060ac73093c1945637a0aa3ac475cc5111d71415628c851f20a935ae34986911ad558d634986911a1158ce0cc862ea97753fca9894baac63018c8e552d38b7e4b4ab17d3cf2c5b223449f86c0ac571a4c3488b20ac53409c2565627a2321394423871707b5414e35794d6a04b11e423b8bca9ae740945bf863d1ae54096321863517013dfe7bf905307ce4092b12c6950d261a445ff528b80ae4a2a546c6930d222a32b11d435105d4a260c79288ac43092c12682e8ac3f2bdc56193cf15bd2e8e06a8ba2ac3b191c560552b872a126c20752d3872e4b4a9afc4870955202e40583d49b134d7c31e86471b114a46a958f8a8bc74a4456045d98bc61762b0dd4a9094248941205619927e2234af0cd7119964f3c5fc54f7911a4f3aa5ec71309c9461638994bca04f3154af08c1ca02b126c40b9184a01301dc02480b6a00f225c11b43118d660c4411b4ead890e53da748cadf01b22b0a747c39524fd3a2e7488ead1d1e0aac15b8e8a9d5b3a4415c82af1d153a3e74782b1200d3a467488ead054e0acc7454eada04e0aa47564e91a02a40241568e90ac2f05fc0b7918ea517014402a94c0a0774a2c5ce8635172d408e0ce8f6e9d2f40ec80f902305723a5a81dd03b1d560abc751503b85620ab481d54dda9ba35f2b0ac6430c8e361ab09c2a71f11584606b80d51781583e8488fe0a9cf084486394e708e5510ea218b26ac1b1adc92e560b88ce20ea826c339209958265a6864318c5581e634863518c551ce1329472ac07551461555fd8d6608e2afbc6b3090e545aaf7cd770c8235a2af0c4231895562e5c286431aed555e246941087d712241f5551790b608e2a6ec6351aed52ee117802d0d020562572c6870b2510be217842515c94d7e5ce863b17154a2e31e86431b3949ce35891068c1b1ac4306525b8c7a35f2922c01b2975444e354935e9e0357b48ab94769c3b0464a14494f891a08344a74dbda79e42fcaa24d5f8dde1b744064d598942555a5d7c119225522f606c877924e50d5e1ab8d4290eb1254889435792aa1ee43df8495106e0d5c1088d5e86af12546de911321d6346c24a924521d625543dc87bf1b7a))))) (q (q (q (ReplayFast.packedGroup 6 0x552c1cf802101da0a8c31987a315564b7451b96d70d8224fc44684c7097a0f0c35580271fb2415c06844bd8996131c4e084bd08fe1a544f682208ddf121caa246eb88364c021e1c6c1127e223437593cf07851bae4eb8985121512f64e08a25279e29da1e1c9c92d9e27da1cfc02101da1bac36e839f0f42165c55596d71c2e42d2068c9c32d9e27c2010c7db004203444158d5f092a4f4c9b996af07863a9c0058a1c81a303b4068839f8dd61b7435587a081a31a1401087db092a4f4c9b988291d4e0f0c6af402181da1bac36e802127ca165c3d04021892a20dc15192dd01da1f6c4c38495004212dc24a802b0dde10f4223844309720e2c6af839f242220aa010d5c3092a1bac36e80212b82198ca7b86690c02187c9e984b923d603442ca87a081a3132425e88851ea23f7c7778f731f462a5c51b803901a201b40a58249108a45824c3c0ed0eea221454b8a370ef22ac24c2c9d70ef22722418d40d0d711f6e96e80ed05461764109800b1bf21f6c5558a1d07020db452c8a371332277450581092d911f6e15185d90d4e20b437585971bc5009e00c84cb098e009c2be85ab01ed03b696e80ec82574cdc2f5940481db1f6c555812b01da0df42c496d72256166c53840edaa961f6c555812b242a5b5c0768a708fb71694095c12b150616744188a8882571f1455882a30c661e8c55589dd02565b5c360894911ee1f6c4c3898508f2290624284aa8fb72aac31996d70d82252447b893f111a1a5426584c70fb611e471b82210956242c06784850eea436c52347db955618ccb6b86c1127e223449e88c50d2a290448587750fb6374c22c833f02060424b634dd38996131c71b822114ee27b606790da8fb711542468e3713da1f6c53b412b93321f1452c849505461f144ee86ef1c7220dc095821325be1764331861f18d504ae013801901f22aac37286dd00560084095917924c61d7c50e8a9714160354359848d02123b5c74d82b11da92a0e35090b492175b5cb2a86c091bf056c067821c8bb3132c26384cd0bb61764b2f48bd82c255d2418c6e50dba1324263875d28ad1f6e35596cc8c0711fc45e455b86ce1f6a151c09f151216542c4912b14161f1475d8aab11be5b6c52c82a3091a3aec55586b3041a132489588df098e3abcb6c85a11e423c7c6e98239113222744388a97154a266430181310ab6238a151c7c5225629642468ebb15561acc264809f098e133430086290c5620c454181990546074411b9091127a1afcb5e96d91e423c7c78c916114fe242c9ed892d0c9617142e38d5f1e555b6e3e2858922563c8cb6cceaf0b422964505810913315b5e53f96bd907a2ac2541cebb155613240158021099a5af4315881d038929c654185a114e15b56243847909555b0e34a96c2ada75944849944c9d4f1bac01384b908e60df417f48df8d1e3a9cb5f466d8cda237ab67c6952d9d5b46b2e95ec9507131c82b8fd894e35afc54189f1138629c441e96cf88f259a24e6c6950d222732b65c63d112e5942536d2dd14d953de2868669013d19be33784a8a81b53dc49f4dab899213340dc8daa94db29b44ee96cb0d2a167c544809f0c664fd452c84852d52282c35988971416132426582390f665032b54ce4f21525aa2536d6cb09461adc2cf89ab1512027c333866921aa1a9ca248a6d089a42d453184211bf95b3610990b4ad971ecc4aa8a7ead931a544bb56c7a25627b2b62c795280d5b0e35d89272879225e44b86baacaf1234b2b56c1886a12dab5fc6950d262722b5ec9ab0c7a2a921c2c38524295aae86f938b2d555aee35794072d6b54fcb5a56b98f2e20a2b5bc485094d5ad63cb9252ad6757b449085d2ad6303aca5354558f2e5152b57c381088212eab56c6ad01d608bab55c7a1280d3bee26384cd1df55aa637286ef103e509e2509426ad4b131c26688092cbf1a9c2fe40ed8996131c3cf80ed21b558de26384cd2bcf1a9c2fb52dd84221abc85a5151a17e087a82bc4c91fca5a9c2888ff6a09f09941ed4fed9fda3f0c1d78f8e9f3756147cd504b82c2597a81cceef0f9e3bb275dc59d1d5d3ace4408f6e9d5f027c5444ea7842242d23edc49122a1027e04f8ea70fb63abc2648eb30a363f72759c4c9098e3f3a757c4c70a1e14547e947db8dca1b7426392bd0fb6143c7d647db89923eba04fceb31d4e415c17082cd05be3aec1529039204201bc3ed88a12142451c8f2809f07ba413c810872f00de1b9437792dd103d1f6e2638eb31d4e415c16f904305b240443ed904b054a372c12f83011dfe050ca0395c28fb73abcaf387db1fcd579e75796a51fcd415e7f38eaf9d76131c75750558e3e1d3275dc4c91fb53ace2648fdb0a1a1b9436e8763098e3f9c757c5111fa13a9eb5484c709923a9c757850d0dca1b743ae8ea70992131c75787db2d563aea757d0550a2e148428e90569d4f3abcb558ea71d661f6c75dcaab0c8257ec5504ea79d5e3a9c3f08ea89d6713242638ebb0a1e14547594ea78992131c7534ebf898e1334af34eaf8dba1b942868eaf098e1324b1b875d1d7d3abe36e86e50a1a1324757850f2d593abe26384c90a1a1b9436e8eaf1d6214543ae8eb2ad575aa4b55850f0a2e131c28a8eb30a1a1b7437285a30eb93aee757851b1d755aae2d196a9098e132428686e50dba5aac75796ad8a361d7475d56abad52) (ReplayFast.packedGroup 6 0x3e241269145054a005c00f82a91cf24ad48d480b701664aac9538f671f6214340fc8faf1f5a01ac3038f450e0e25faa42c24d0496584c7cc4a33819e435c5195483941a034c4d84a3393b2034c5194a5187262942a3fc41d2bfd50de3c3883908d253a289bcebb226d133640c883282d710740b5435f892e0bcc1af821108e60e6c1ce84cd01be03bc016543588ea10a425350979012425aa09c28d22594fc61af8ea706b14f7e1af954902394ec600d801101f14e9ea3f8236a73b1e7ca4c534b8d36058410e84d11122223c48a891f2683158c33d85d0a60712146de42fb85f64c0a192c809064a56ea97fc6932cd14b760ce863d06214b0624e8117047921ce4398132a55b18f435e528f9b6220da93bd0992b523aba931c6b12235498640c88150de5493e31e916aa4371acc918521781a651c4a1652138306413a908c6af030e504a266c2f30999176617985d906d213361ac90c5099a0c9a878c7c521e1221e0f58887095147ae0cc91d1a1221b0a67bd0eb19ed46b6a768236a31f1a8441b8db1107145f634c81652d653e363df87b90de53d8e1fe94b29bcf00d41548061291a48e24bac7330fea1bca4b3c093131d22b605580a700591bd615786f512ce25d41448f631f2a0f74039814f1bce22b43138f8c8187030c0268018a2db5354a05515d8d4212bc87c943b2132090406180189b631ce4416876b032d135e01f90e5222a36c426b515583a62a0a39dc76b0e761bca897c05d00625a5a88dc6910d79401e35990070d75440e41e8310916f1c2445b473d8e7a0d2c1f9829c827304e48be50f59d1e207a823c051208e13b484dc717105d006600c909aa1e70064b1d4eb980323ae285ac0192c45415e00c9530a09700649a55035803252ea80ac0192c2d402600c94e69e8300647a04fa3803253fa4e9c01913a506ee00c81ba8d9700643654f9f80324982795c01924253c8600c95b29baf00646eb478380321e0a3d4c0190f513c6600c959c9df70064aa8478580321e1277cc019225d3bbe00c95bc824f00640934ed78032463a08ec01902393b5600c94e49d7f00649474ebb8032528a757c019249d390600c8e409d4f00648ae43f180320fc274dc019274d1e2600c87889bc7006497f47ab80321eaa0e0c0190381060600c81809ba70064a1b4dbb803250d26d5c01921e535e600c934081bb006406e4d7580324e726afc01922a931ce00c916c970700647cf4569803215a20cbc019032d1bce00c86f2805b0064016409580be076404a48db8e4a018437d82b3006a2e0c91c88db01361084956934291b71bec46d4b838e4a1bec15991028ec71d743b187e105c52ac62a79118827b04f4a9346cf8dee1b3c91d41f183e2187429285e90cc92aae02992c2954b0aec9604aa185a2402247ec8fd26792a5e0fb853728ce485c2b8856b23992a3603a82c524352a2602584e6950700d402f809a94ff053c0f680471c491d3638f911b0e9929de1838c7294e323dc531c41d2bd5296e1b28369016d296603a82cd2435289616292e294170184a4249dd8a42324a4e6c349290527060a091dc937753d447849b785b65a0a4d5c04700e607b405a499988565b4a10ec161043924d600c832b0652030c87a46e588da0f4a072c01901ca47422d8cb53190a10ac64644bd9ae612f2266c0190e2a4572264c0152359131e00c90151bad12f66ba8d790c722e0a151c429095900860bd93b0803300640108aab0b6256d40108aab0b620a8c50586e52daa270200cc2a3141618cc0108aab0032131c25e84c913ba05f477d44c980422aac26384bd0d661b942d886950992056ca0e9080899318ccb1b44c780422aac3598633003216c437284c9099a18ac0cc86c3212224f449a92dd13321afc2639367139924d60108aab0dca1334264862b03321b0c44d88d70c52203c00c8dab13564b7449a49ab80422aac37284cd099218ac0cc86c3212224f435985b113431a5435f49358dca26dc49a89ba933318cc75744c780422aac00c84c7099a2a349f896be873f182c7ed42a3ad52006204fc117285500ae48f891280330e7c00c802114b22aaa00cc01915565a7475d4019938208641518019013e1b0200cc63300560064b1b8ebf1012063204fc09f05460e7c34a893f111a502c4cc8a25134250f452d96a52b76056c3cf957514ed266634a893f111a252447b82a308f2087c0ad84ad2d4a298a04fc09f13310a8e4d582a302c22a82151c6e5054658b484046e5873e29fa36ed277127d1766179836906bd16c61cf8a58899711d421584a8804300846dc8a82813f1684544809f15563aec37285a10dba132c3ae84c9098e515cb4d409f8dca168436e84cb0eba1adcb5094f7013e132426394570bb1132e2d08a890b4216c4555809f0cce53dc353839f14b2132426584c72d4e515c8924a6da892198a531c39f135629fc2158a6294b329b4b6b4a47856636ea51bc49b1071287608195a093ef023c0994985891e26124f8c495096927b67d38ffd06723cb24ebc0e9064d27260cd9184938710d49e949c1a5ba27724c3c47f12dd261621a9300921752dc3d048459d420aa415b90348fb7083c23944bd954218d455243c3a7be12ea1cfc02112a90a8e4d58643154100861518aab0b460082151ca6d004103b6b16943c81a3190c825402784aa3be2010c39f27ca)) (q (ReplayFast.packedGroup 6 0x1d74126824b09661bd45428e0f14352a16125824d0dce168c36f859d0eba1bd454282e914352a16125824d0dce168c36f86a10b3a1d7437a80170b2e13a400f86c71396195428584b303a207dc7378a85218e36b47008df51c0a515c70492f926512a1635086c71396196c32a85a3025a1b9c36f824f0de211ac415880d088a43d4914838e93971a842ce86c70b2e269c4e593691509272e12785a30d42165c37386df0b3a1d740968017003e02d46f796211396383c7128251083637241b28dfd08e61b1c332944909361132542c63313b22a4c54e8a8501aa4d2a712c6a10dda1b7c3d0882c9c1f1bb436f93e506ee1e826f7c24b049a04b400b801f016a1b9c36f875d0dea286a3a9c2130ea537260968017004a165c07c4a5f89422792526c103213d29263cf832c9427486c4ffc1091ef1263e23c84ab11de23c4848888d044219ac34a89ff149e48c44c749b19426277c4d896cf1431291623c869b043d290e4d380b1150928e684895fc9467269c2128a68864f0cb43ef83269453034c06a8a28931329144f98109131128862da917c942b10dca094a0d8d663f824e2c213138927f67618f8503a63d724fcc6b30d2a393425449ef890e120c4f349cb8dce1b7c1268017003e092c05a875d05cd271625090c6933f12543b1499b854a1b9c36f875e9327403c75182a9203d12ce126824b05ce12cc7528a148ec7093c1288df908e51d6e3cf96388ea7124c863472d802e093c125802506fe3724b1c46f5ace639d47d082a91f2116a688e91fe89af264c0848a5288a726cc06b89c485cb005c01280f71c725762059c36b28a90026128824b08a600243fc83d514be04b41258a3308a60024172899b01650b9676f83af1dc902ce096801f08a6093412880b3002e02d4725800909ae4b840f681b921d6092c3fc8fed025a1b7c00b83a505ca1bd408489ef13fa18dc31d89f90b5227fa37ac6df002e290c52686370c76292452785a98bf6165c27444d788a6093412880b3025a005c00f80b51c960024125918d074a0b94a518a0685cb3c741d78f168167114c059812d049a0944172840f231a123c6f78ebe85cb092c059824d08a60ba400482a51466007c1ee82e51dbe3b847728e5b0e0a0ebc01a8261114222a4850886123ca1cb47748ef522664894775850d28950b9609680b308a6092c12682e905c6005c01280f71d7e1d6c10894bb2932431a004c453016628cc1ee89cb141a123c24c8497025a0e941528017004a267c51084d70b8a17cc3b1850d1bde02c42a382e5071a1f1c3a980090dea3bb42d480fa8deb14343e387530fbe28e437a4753849a005c014824b1f0e3e847ce8e250ea5002678e8f231e4a3c7c39280089bdf09341258e0e8ec717cc09686e70dbe09341258763049a005c00f8025016a08ac6f744d7825a267c51086df049a005c00f86f1004a203426b84eb1d7e02d40bd8def83da03dc76e8ee11dca3bac773806b1bde3b8c16f8eec9d7f1b9c36f824d04961d8e3b182e889af04b4126824b09ae383e17182e90eb60e3226bc025025a005c01480b1031e135c86b4a3980ce1bec14446f5849a092c7c58f871f223c5c7c980670de928860968017004a17ac51080f7044a0094096801701f615dc4164a218dce1b7c12680170052092c86b818f03f60ba42a18762933f04b41d2801704a2092c01283d3280a03dc76f8ee51da63b641d6899e941b28cc0968017004a279407b8dc3218d10c61d6913b03c610c2004c0091bdd279610890c693973ee40968017004a28cc77980f7297603ec70790c71d3a52624cfc9e5021228e24cdc017004a135e2ca80fa88a704b400b802507ba28cc0598437087e49fc86b824d1dc2092c76f82a50dbe005c01486f1031a3b6401f8453133e0ed426b8ef3133620340b28ee305ba0b6c7768e5b0e4a018491c88af116a439443091e9253a3b9c2f38eea933f0934770824b1dbe0a9477182dd05b63bb472d86fb0e4a0184a4f44d7849a3b841258edf054a09641da815f02c63bcc4e58ee305ba0b6c7768e5b0e4a01840f0809124723bac45785e709ae3b9a229ca21133e057c4d940b3946604b41268017003e092c0128ebf141a497c20d845301ee3b7c77091a90552396c95580b288a704b45198ebf24be283400b824f003e00941ee94bb1f320e1c24b92ab2012114a92fca0d049a005c1258025257a03dc92f92911f5652ec97a525f802e009407b80fb141a093400f824b2b0a52ecacf8a23254a10a45104ebf94363afc519812d002e009495e80f704225214a46925ea90b52147d5525f802e009407d824d003e092c1c8925f1f165614a5bc5a9016d497e00b802501ee03ec356824d003e092c12a94b72b0a497c8568a5ea96f093412592f525214af6126824b1dbe3b841538ee49d7f28cc09686e70dbe093412583dd1d7e3b7c7708a1b1f320aac1548eed257a396a75fc12d002e009407b94bb04221b9c36f86f104a20f74a5b8f991d7e0e1aa5bc211296e1b9c36f86f104a2283c75fc4971d7d52ee108948ca96f04b400b802514660cc4a5b927f81ee0844127825124fd52de6e18ee3291a0e1a6fec12d04260e946fe54a3821229526fecdf91bfa377416d8dac9d5b3ab42565499892e0e32a46c48f218d114e1528452a55704b421e90eb070d46a609683dd1f563e661268f990496) (q (ReplayFast.packedGroup 6 0x384ca2580971f9604b485392e88a4f015c293908925da2ab66f8931e954f015c16c854102791c067a987011f4e44347dd470194f63eec09d8e870552018401f82470e1a384c260872f0fc204fc98a85391dea16247fe8aa7155a145c7f7948b1f962e3c7fc8701060e097c3b48de71142252c1ee83e1228e1f947ba858309f2287c3008a071a8213948ac90ec9a83138432d85b2971f14e42b9931701152ab615491e0954f077c0f08fcb29163fba54ecfbb02763a1c15480350e1a004403c807d1eea3f8c9a98fef0a7a478c8ed84eb1ea640042e281d31527052c9544a91a4e23f8a542c1e503be3fbc8f18f5294ff376c800413b80e204ec16f92a694f7161c7f14a698b0a3ff252cc61d1fdd294e15c8e868693151429d80bd9fde0a942868fd70a5e3f8c3918147017a3e9c3aa8ffd06923f2c15a8f951c5a3fe4710895312a243948a388f9245e3d4c4e28f7486931d547fe872314a6011c7a988f911f6451c91791f51eea3cb41a48f6294a74abc95a81d103f23dd495b85c91ea50f2e03a804925dd02f639182a505560abc7ca8fcb009238b405e92b51ff240047ba85c7245e4adc48381d721ca3d4c26a83cb1dea0c7c9584a4f949e1c8cb3b924b12a23d4c8a389c5245e3dd2527c6f905b60b441628fcb1f2a3e9c03592cb22723dd4524cf5314fe254a51ec07900fa220251dc1e103b63d4c0618f74946316e488f4a29a80a4cdc2f593788adf08442db856f2735287e27484eb0ae215ac50dc5d70d19286601b851d238d283e28e9226940f005400881ca940b012497149f38e621c3c169921e91630ce497888b126990d6624b8369287e0d624f7d43d124e493a2ecc1bb23bd0e7624b839b073a03742ec4359892e0bcc1ac829713de037410a95f493df125c1798df9226217624f5c479220d279e23c88ef11e2424444686c303ae087a485c2b9265d01ae035890a93cb194484b499988ea266210ec6990439278e109945893bf0ae4b4049d5837248324bac6b326ad09461288974938b011c6ef49b593ca45722a4c54914b126ce1649218935b07bc99243f985be0fe24cfc6ab2089098e1da82628f1f1e3ca50499588f643624c7c4891c612626ad490b892cf084ca92445788ae38ca485c2af1b9d2346242947c912752f494547858f523ae2231c34908c51d8e24d8f2a8eb71c2487f475384a21e12396c49b1ddd19be04682fb24c1135e930883688a712541d243df83320f1a1d2d28f12a903d6861879f01ea538c99987ae870f05f4a714383a4521f1417d8eba86db0bcca5a43338cde1af2172c47708f226ca127c00b1f79007e005824f04a2125470b84728017007c004824f04a229ec24a84730972002c1c08a1a803f2ab441e801f154d03e6243908728ed00a600486ed0dbe5aaa00fc5a50013265400489e5094204b400f8029004a002486b8a5305ca259c06789e501f2127c50242e58d5e5ad2153c41d0726550207bd0c11f4d007e00486af025a009400f8fb724a5007ea9f8763001343ac00f80f9138a00244de8a29140d002609689c5074a007c00480f7107a0b9426b89d51da603540698a3081ef271400f80f7090a007c4e28029025a03dc15389ad0d2a093c1258d19131e422c4f980cf14922782153c12d074a042479740f7936a5b3c4f1401f80522a9a004c12d002e093c128824b004a002405980f70b32114c6e1849f08e50026723812d003e0a9c1b680090b32114a004c12d003e0a9c1b68009074a03e4014824d1dc23b4c6e08dc50b3226241998109149e28f44da8a1f14761acca9b89ef09a60f84b2c433393d6278c4d689e113ce54dc4f784790666134c1ef8892854f005c01280f72bb20dec3ad401f825a007c2cc95d8803f04b41d280f90052005c00f82a706da0e1c22994b7171d0db6127824b064d0a9e09683a5049a092c7708ed31dbe0db408482a7149d0db61258edf074a3b4c1268ee113c6277c19c82ab1dc63bc43ec8eec854f042451e89b5141e121c34a8479054e490411040f9805204b400b824f04a200943a9836d2a7e574cb5d872d01f2267c22983831b8611cc25892bd1432283c50989de8ec7435c09686ed0dbe294c7db890a86db0db424a89e486db23443b1899f06da04b400b802501ee124486386e70dbe09341258df31b86520c3af8de08ec712441b3876291a312544684a31952238e45184a119bea374419c8e0c91a3431c0968753074a005c00f82e5001612e425b8ddd1b5a0b6c50888d113bd297e06a8a1294ab11e46a04a53a80e0b92502ca07107a28145098a5294671a1c2c58628940f28f450989ea934f11dc4c044d789ae2812259c6952119071623e8e36805304b401286a1096600a49d1953f24a500a625989e5093e297c54289a700522a1400f84b313ca126c0e28a931466501c09683a5153a128c3508a69140e29540cd81091e2a3c4c22695232a112a7699b84b294bf297c2594a8589662a1499b4a93952612cc350812d004a4e4c2cb9252952712cc99b86a1002e00a453d936f0976251c3634a858dbe1bc49f595669453034c06a8a231c7229ca229ca2908a5290e06b940293b304244e5d0952a6d12ce35086c71396196c0e880170b2e1b7c2ce84e91b9204b400f84b3016e27645498a43153a0354ae844b3803e1b9c350859d0d8e272c32a850b002e165c36f84e90b46) (ReplayFast.packedGroup 6 0x3e9c9a88743058a598202dc14725c1015e02b80331f9601c47fa805b1f4e1d3446d405b80663f2c7a981df00e23fd489d88a910c2228443e82b5027a14947dd8e13264642ac7ba86010c2a017c0a5937d034e04b41ee857f2cf224bc874845d221d015e0198fcb027a3eec0388ff51ea6384c39187250e3e3f8c7d38ffd0a4a2a9499190ab0eaa0d2c7ca8f750c023a1c874913b00be074c0a583dd1b6500ce7dd80711fea00cc01cc72310a23f8a019c13d1f7601c47fa8f531c2600e47d382c304763a1c02d80331f2a015c38d8aa525de4aec13c8fe300f601fc77a83130a323cb47ba873d025e074c2d6405b827a00e47d38fbb058608ec74380711fea0adc02d8ef50ada14dc2f0456d80e23fd409e8fbb058608ec74382b71ea615b443f91150aea376ca3390008bc33eec01c8fa7058604f411d8e870bc246e47fe80711fea0adc02d8ef50af23fe43b487c90df63d4c01f8247142e1d3c4a99115129a376c13087e520020e8438b94888bc301c47fa82b71ea604f4041807f1fc63dd428c915510be14dc88a91db14fd08ee025853f03fe4b8a02dcfbb00723e9c161813d1ea6016c80091bb1d0e08ec4209155246e3dd47968f11139908ee7dd80711fea3d4c2b685e110fd016e7dd80391f4e0b0c09e80711fea3d4c6ed88a110fa016c2b6823b1d0d15b628682c30a323f8c921892f215646c47ba405b9ea6376c88a895300e24a8c7fa403980e23fd47a9824900723e54155887900b63a1c2b680511dea22c48008ddb114222a443092371e5a49c453d48b18ada014477a824900723e540388ff5055621e402d8e87027a3d4c709884122aa2a5c7ba484190be178688a85e08adb092401c8f9500e23fd4155887900b63a1c09e856d20021c5c2f3853709d515b603080711fea0aac7a9813d1bb6228429b856d1521016e7a9803f027a3eec025853f23760b6c92881ff236602e44e08a1720023cb47ba805b1dea376c060884090f300e47ca813d1f761d3474382db04751d3628680711fea0aac13f80610a323f8c2b680510b0a3bd42f088a121421d3414345e1827a3d4c6ed825f200237647fc456d827a3eec7098da91ff221e418083071dea25842ba81450dae4cc4ae2856d0bc24c6c285487980e23fd41558f53007e09fc21988a121420a1c2c2874d8b0e27b201cc13d1c2600e42868431a63e17842eb8ab10d1908ee286968480733eec09e80711fea00e41588e870a7e47742cd911880733eec02b871b059e09e4709827b25d24aec77a9321200204f40388ff51ea600e4743853f2d0900e637b806100721d44144895112ae0f748508861050e026c04c9237066207440e9812d1e5a3dd411d8c64827b3eec0388ff51ea6384c7f7813d1d0e14843a68fe308623f2c42888791f2a015c9908aa520023e9c37b82b112b121e60388ff51f761d347f184311f9621447f7813d1d0e14847a986fb056e21e44ac8fa690f301c47fa813d1d0e0adc7dd874d1fc610c47e58f531fde07842909243058608042918b4e90a31c9438f8fa71ffa020c3ebc2c3237110c63a68fe300e23fd47f7813d1d0e14847dd8f5305721f5c7ca88db12da10c47d3871f07ba3ff41a590e88faf01c47fa8fef027a3a1c15c874d1fc614847dd8f531c262a947d38725253a21844ab91cf12f23fe23a6cf531fde04f474380711fea1484031874d1f960ae43bfd1672d111d360388ff50e463d4c7f7813d1d0e078429080331f76384c3a68f9500ae4c8480086f70b9625f495c82b11eea3e9c03f92ee8e9b0784714413d9fde04f47ca87d71fc601c47fa87230e9a1bec7dd8f530efe21447e58879121a255c3a882ab1f4e1d547fe8e212cf921e60388ff50e46012c9178f750a764b42428c2b512d91dfe15282db0efd1f5e7f7813d1f2a3d4c0388ff51f76012c3a6852900ee051c2c280b71ffa0a9416d871f0eff25b47e5474d80963eec0388ff51ea6143428a8fe300ee517c0a385851ff202dc7fe82a505b63f2c3a6913a827b3fbc7dd80711fea04f428a877e827b3fbc7dd813d0eff2a847f1413d80e23fd4391871b1f760b4495d8ef500963d4c29d8147027a59ec05b8f2d1f4e01cc12492b31ee91c068b18fa68dfb179c98f46c99ffa149e2c28fe2875b37c485540719f7601c47a983ad0a4d16b69728ffc875b14f4796931529163bd47e5803907f23a1c54285ad054a0b4c16383ac8b5b4c5477a87e10e1a4a843eb897b0e6e3ff47f18fa7055a22c2293c0711e5a1c347a98e131fde149c7438e1f0096150416f926912763f8c7fe84c100d21c9c98a85ad028e3bd47d380b70072030412480731eea22040a588508a4f3fbc0388f530066078429382a505ba0b4c1638fcb075b3e541d68fa71e5a017498a8ef52d2e217c42e91152142096c130825f06021b247fc828728ca27b2293cf2d0e1a1f8498a85390fae25ec77a8ffd1fc6145c97340719ea6149c008807900e201f403d8f751d0e3f8c7d381d3029600cc54e8f951f760b4c96695f30dfa3fbc51e8517171e454c8b046fd80220b4caf983a1259a0c047158ff90a7a476c98f911913e6400480185c50ab23ff437e87cb02d21dfc4ae88788a4f1c047ca85271fde14f488c8fbb05a616643b245279c261c047ca85271fc64c4c7d380571ea62a9c743803303c2145c7dd82d3259a57cc97c8b8f80c2)))) (q (q (ReplayFast.packedGroup 6 0xe6c016846d28a6125c70992cf1f2a15247f780011fae2c4405c810f073a00cc7f192232be235e4088403389de143c3178c8f1a560954666400180ae3a1c0008ff5006647b47d34033806600047fa91e31fde015c743854100b63f8c13f806f0e5e01c42ff8f7511023eec09d969313da5a0c0fc84f91f96243c1f0828a80e300047fa80571d0e0b7c7dd400180ae3a1c29d800080b7015c7438e131c3e14a40008ff480af00cc02b8ff500b61c3402a8e130a7201ae2b585df09d5016e01980571fea1c3402a853909d1015e01980010a1a016c7d380571fc61c8c08e8e23200214dc7f7806b1f2a0adc714894503ca076c4a88fcb1eea451c03f83fd28d64402035c033023a000429b8fef00b63e9c02b8fe30e46143438d806b00e24cb403f8fcb0b8a5a347ba411d8002143401985370aea15cc7f78ef51ff204747ca82b7288a07440ed813d1ee904762b88575000214dc26d84d900b63e9c043803300aa01ac038801d00fe081c873818e80b7000428680330e4a0ac408e805b10be217488a91470282136429b85230aea15cc7f78fe31dea3fe4917825f1eea26b47ca414180b621844ab82b1000214340198e2320021bdc9a1405b80c20ac4000850d0066016c7ca80350136074429b85231fde3f8c0ed8f75027a388c4219000827b015426c85750ae2439c885405b823a016c019411d856200042868fcb11b63eec7ca813d023a3bd418f91930aea0514996937501f904f639280010a1a00cc42e88612142255c482923b1eea40040a78e232802423c1e8411d80621434a25811c80d701ac7dd4071857a4c3a035c03300aa384c03582b9056e3f2c9778f9480d7015c7f1800100e23ff43eb8fcb00d6047629b8fee80e3015c7f18723049a0004286803300aa384c0388fef00d63f2c16192ef1f2a04f477a811d1eea076c917915315050476126803300aa053c9c183fd05360cc408e90411e5904f60388fef0002143401985751c4640044a28e2912a228ec8a391f51e5901c629b800080d700cc0f28e291f2a1c6c15d92bb10ca3bd47fc80312cfd015e29180008077030c77a40018066015485290010dee015c038803b1d0e00047ca8035261244544a9806b27563fe482a8ffd027a465c293413d8a32149a035c0011f2a01c401990a52002015c01d8e87006a4c2488a8953114e25ac1d785c50bd21b3c2908fee800300ec7438001049a00cc852900100e2015c37b80551c264c7c88c85c50bd20eb47f78fe30a42079439192b712fa2e2c7ba803102e2060c03f8ef5005a038c8c9403b800200cc02a807500763e5438d931f057e09ec0c180b8807701ac7f7800100e2015c01990a52002384c09e85ef007644544a989452ce23f8a01dc033214a4004984803b028104f6019800100ae01549d58ff9027a097c0a0cef52a9e3eea09ec03300aa4eac7fc806b1fde42948008057222a254c4a290550d9101ae0008033151a3eea000c033214a400403886f71f4e00042f4931f1f2a04f403588db1eea3a1c0f68140827b00cc00085e9263e3e547d3807100ae4294800813d1d0e146401a8fe3261207c44508f752142241209ecfa7006600042f4807103f605047ba8905115e445409e414180aa13ac36f814f00e607f4016413d806600042f4931f1f2a01549d58ff9108e015c12f85751de900067d38033214a4004038805700aa3fbc00085210a2a3a1c7f1807728be16147fc8ffd20aa254c4a89115214224147ba813d0bfd00060388747006642947d387252002015c37b8055247601ac649895312ae3dd488a886100023a1c039813d83da02d47dd82d102823e5477a803b2611000620d803319263fbc04381e505d20bac0008b8b263e3bd40c1831f232501c60198fcb00e23e5402dc05b059e3eea038cfcb00e204f47d382c31f7507f602a8847045a442a09ecfcb03fa01c402b8033214a400437b8e111c2a1c947dd82db1d0e00d4030813d1fde4d0c144895312a2255c88a90a110c210cc130828701360ea41d9848905e2076c94f413d8066384c09e41fd80e200cc7098fbb05b63a1c2908fef027b07f42f4813d0476211a038c0331c2601c474382af1f4e0ec429085191fde3f8c2f490ab0c2a117442343b180ae324a157c0711d0e00d402b8033214a400437b8061055e07440fe8fef0a4246dc9a142af80e23a1c02b82af13ba3fba157c0330bd2211c709813d047715ac2b8923e827b01542f48847031e15d42b890e680e300cc0fc96831f75015e01982a500ae3f2c02d8f95056e0aac74389b31f4d016e38d930e80af0a94019805505720ad41578e871f2a3e9c502871b263e060c13d403380e23fd47dd813d00663f2c2188057054a0ae415a82af1d0e3e547d3804b2376281438d931f04f209ec03a8a5b270a52ca02bc0571fc610c402d8f75047600cc7e58fbb00e23fd47a985252002242c1d88e871f4e012c0a38e2e8a4b10c402b8fe300663f2c09e80711fea3d4c8dd85e71d0e4c7c28c9689291e3e52218c0571fc600cc7e5813d00e23fd47a9850d0a7e3a1c15c80630efd016e02d823b827a01c47fa86fb0dee3e5437e900080b700cc7e580711fea3d4c02b8fe3027a3eec4858e870096016a02bc13d1c26149402b84311f29015e09e852500663f2c7dd80711fea3d4c01f82b500ae3a1c02591bb2002016c7ba83b103aa) (ReplayFast.packedGroup 6 0xf743a192571e5a42ac3008075049a000c7fa8a8d0c3a3d4c7ba814b00ca00f47e5945103aa0e6c0d3802d10fe012488a913b1f2900f6aa78ef5018200047eb803d097e384c1e591dd1f2a04b4123800e8083051c8ee403b80763e540208ff9009b38b47dd404180763e5402480031fea00047eb8fbb05a22a840a396831fc602dc02090e509aa3bd418f95c52b624a9413a404180de241c91a403b80763f8c0018ff5055601044a890a104fe16142c38f2d00ce01c2020c0031fea00049378fd6807700047eb80031fea0aac01d890d12ae59da01dc0031fea01bc91a4033a3a63ff2001c00300763a1a001c0011fae01047e580030a3a016a001c0411f9600cc7d380011fae015c001804d1ea601e47ca870f05ae4a047dd407980c21c1c15488fc809b000c02b80411f9600cc7d393111f2a3eec16e87d900f201343e98ff880f30b743859280809b3eec15480011fae1c1c3198061006e384c80085c723ce286486e88fb120607440ed8301060e428443188531eea3bd45058261029e013409683a1031a064c1c5822506620d3c1a285f5050a11cc2dc83dd2691000e02b80411f9600cc7d3806100023f5c0018ff91f7601e404493110dbe1c2c7ca90010552171c8f38a1921ba23ec0ed830721423dd477a80c300e102267fe80031ff21da40008fd70dfe00cc7d3872900ae01047e58061006e092425f8e111c2a01e49888f950552022480085c723ce286486e88fb1206076c850894b10a60a1c91c87e904c20cdca7a88d514a102260208fcb00f20b7400180890dc61f843af4089879e20342f8882c80f300cc7d3805700023f5c0018ff90dfe3d4c99e88fb228e018447e82a91f2a536477a803703c2240c4318097025e0444796400380ae18cc0208fcb00663e9c03080011fae00dc03c82a505523e547dd9311039e1f74b3a83211ea63bd41d083cd0b92078480085fb24d623fc481887b10c6000c04b80d3025a2d64221839080f3015c0208fcb00663e9c03080011fae01e47ca93111ea623f43819001079a59d47dd407980663e9c7fe872900ae01047e5806100023f5c01b8e130e0e3eec47e82dd0fba3d4c0448ef522b63cb42c38343027e3f8c9a98f7503de01e418092c5228501e603c838b06620d341438473116a083c486966281131f74191804d25ea05142bb838b02721244a6f80fa80b73fbca458fba80af3fbc7dd804129163f2a020c0331f4e01840008fd7006e0ab402b8041116a2184486944b01363fbc0ec8f750a6202fa02bc0571f2a00047eb850d0a263f8c39a80b8808301047f180331f4e0ab4030805b0b0a01c202dca7b0083015c7ca824b00663e9c156806100023f5c01b8937269a47947ba833107ba016c48788632896010404d80991fde3d4c0e8812d00a6053c0448ed718c9022602b8f9500663e9c156806100e2150c4f98fba80b700cc380405780663e9c156806100023f5c01b870700ae016c42f885d21ca44548a38dcb04c24c241d183ab011204462c380bfa2c63f8a044d0010e160c040008fd72616156470d9147214200cc7d38707049212fc7088e151e5a01c43ea8ff9060a1ddc2c28fe30e5e4d348b0894b066a16d447587ea80e33e9c7fe89ed25f5016e0198fa700c200047eb8057148e3d4c15680372896483c7f78f750a623f8c0198fa71f7600047eb87070fc2150c962826126120e84800930d0bd650ba02bc0331f4e3eec156806100023f5c01b850d0a2614747f18fef0e6a14c42c387e11eea4c341f090012612228485082850b0a27b2019c033058e3eea020c5132d1100ce0008fd700663d4c01d8e8700823e547dd910d0fc23cb402e80571f96237452340579f761f840208f9500ae00ec74380331ea60224088948b28de3dd447f8fef2002052c43d8e2680833eec020803b1d0e4434a6c8f2d025e3bd2020c05700763a1c0008fd700663d4c02087371f7644343f08f2d00ba016c42f90e5222a01c47e580bf268a3e5205fc2b31b6d016e3f088dd012d015e01d8e8700663d4c0ef81d31f9602247ba403b87f23eea019c0330e6e00047eb811d1d0e00ec2a1852d1fde3f8c440806301120a7c7e58057141e400438580bf0ebd00ee01d8fef017e4bca01dc11d1d0e00047eb80330c0242ac7f185130e6e22dc7fc824d1c262204044807f053e3f2c555805b00ae07947ca8f2d288a00ea08ec0330c0215242a392231fde17fc4404033806604747438547136504760008fd701123dd408888ff125a02fc979946f1fde400428e81db0b8e192a088c071017f1f847dd407180023f5c979946f1fde479c8004033806601c205cd4911f7501c69828fba80b71cdc45b8ff91f9600047eb8e1300ae016c7f18083215624bc2c28aab0afe125c7fe8f9500e214747f7853128a246ac30a85db25aa11b41cd9001269e0ebc77a832d14ed01c67dd88b71ff21f8464887cb2005016e39b80011fae00dc2898fbb06961f84a488ffd0ec23e548fa870b120e599c8004033806614b47f140579c260acc7ca8fbb00a64b34af98347078a42ba019c0331d0e018c2868fcb00023f5c2a18fef09e6241c48790e510c6479ca23900126663e52019c24d00ea011ca298331006617fc0a789c50a1a14d4016812d021e3f8c05f8f2d00d22424279403380ea514c39b957f092e4b542098547008e093403a87372afe)) (q (ReplayFast.packedGroup 6 0xc6407d4391ab762024a70438381aa27fc918435f907a5b3a17cc54f133e484410886a70d1a28c40e782fb0b7601c409382f92b321424016434f924e07121a6c797280d0d26983951314a10d1e26184c511c50d161a28421084a349a1a2cb71083a2e12072c16d01c90d0635382bc866f1a84416806f8ae652f2021c04300dd0cd6a7d8220801312543558008866340c41f38f84860b423c2d942eb88ce4322172c2e505d62cd40b28b8685d7057c0b18bfa85cb2f745b581611a510b263b595c884c30ed43ff8260857f1c443b68070801300241d242bd8012114a15ac00909ad0ace004866e855f00241c142ad80121762061c00901850aa6004913685430024456429f80121cea14ec0091f190a2e0049260851300246d842878012463a142c00906bd09fe004927684f7002449a40e58012039213cc009098d0066004801884ef0024879427580121e1212fc0092169093e0049034849b00248a5424b80124052123c0091e8108ee0048fa2845b00247984225801254120fec00913a506ee00481ba83f3002436541f180123e7a0f2c0090ec507660048f20839f00246eb41c180121e0a0d3c0090f51065e0048f18831f002477d41818012259a0b8c0091df10506004872c824f0024093413f80123b5a09ec0091d7504ee004953c82430024757411d80121e22088c0091bc503fe00487aa81f300240e040f78012060206ec0091ba502fe0048dba817b00246d540b98012037205bc0091ae902660048e9a812f00246af4089801224e2041c009170501e6004856880eb00240cb407180121bca016c009005901be70d8707259101968f7882a8093127c24d829c80130124004405d8b9600fc549405b9146376a02bc5db0cc90136412844c801300241274029a01600a481982a91d8900a615b82ab1d3d00967f0909320fd002e23a80f8801300242d3800a802f10a4269400b8016005a00fc0d92a1e4f3a00bc05b003e015c02480090b4a2ebc0148009002e0de44d840178052092c7cb86ed0dce1b7c00b86f1004a1e8407f8ffb105a3bdc34786a1009a0c1c51682e52cd2278200fc049003d016e2cd800880af00240a38049049a092c4cd86f4809b288c4de80d914e501262d38008807b39841838ecc80772114750900d0562407201cc1091da500de13488a480671aac417400fa73e4f8c419400380ca0304007400180023f5c0018ff500661434288851f0a363f8c7438fef006e3eec01e8aa101ed00de0018ff500023f5c019851f1d0e14447f180371f2a2a847dd4037806e3f2c019850d00023f5c0018ff50a223f8c02b851b1fde147c743803903ea07ec7ba8f532276228485092db1f4e00f47dd4039806e3f2c019850d00023f5c0018ff50a223f8c02b851f1d0e01dc28d8fef1f7600f40a38fa7241202d47a980152276228485092db1eea18742c39104806f000c7fa80011fae00cc28f8e870a363fbc28681ff136e3eea019c0391d0e00cc0008fd700063fd437c803710ba21848a3895709ea016a01bc0391d0e00cc01b80031fea00047eb803b0a56161c27d84ff1fde3cb402e91bf26523d4c0e881db23b23dd201dc0011fae00e47438033000602247fa40399f7600cc01b80031fea00047eb8545028e14bc7f78a4f1fc500ce0198ff9007600e4743403b80763e9c15280031fea384c15c82b71f763f2c0378f94807300dc0018ff5000200e47dd403b80063fd415882ab1d0e01347ca40339f7600dc00080031fea00cc7d382b1007500ce01b800100063fd40198f95056e00ee74380398a8a02f2019c03700720a940008fd700063fd437c8e13006646e47fe871f0f924bbc0278ef521a6135201cc0031fea3f2c1a48a5280670a940018ff500023f5c709801b002201ec03a80831e5a3a1c7f182b91f9600e418f83131dea1cf401984d4807309d413c83bf0dae1b641a0829d05fe0fca01bc0011fae000c7fa86f91c2600ec743803700920a9415c82b1056e3eec7e58fa71f2a00e40378ff900e21d2c4a990e51b5e13542ac8ef5009e0c7c0a295c525dd01c670982a500063fd47dd82b91f960ac47d382b71f2a01bc7fc87cf200501be38a83211c5609dc0098011077e0a841a086e105fe0fcc14d404980de00ec74389512142025c7f180791f76384c02485870b0a4bdc038409780023f5c01d8e87000658c47fa4089ac623f8a03ccfcb00023f5c01d8e8700063fd4037895112ae5a2c8508fe310c2277c7ba85850b0e3cb402e932900e2079452c90aa80df00047eb80031fea1be48cb805b8ea23f8c02bc0031fea1c7c534404980c2017c7d392431ee900e600180391fe900ee01d8057192500ee02b80031fea01247f1872300763e9c0008fd7057e0b247ca8fcb00b659dc4b68a4880b73dd403680031fea00048e58fd680af000c7fa82a500ae3e5415a8fbb1f96016cb428fee80b700ec7d380031fea015c7ca82b51f9626cc7a98fbb0eaa3ff40248fe30e4600047eb88f911f6451c91791f51eea3cb40f9884a80af00ec7d396871f7501267dd803b1f4e42ac300874300ea09340008fd700063fd437c82c52a9e495c49792eb1e5a0f74090803d1fde015c7a988f91206214c02d80491f2a44ec7e592591eea01944bf405b80ea0934512802d03720e6c9f04057808e17fc01681530c5900f6aa782c525d604841a38331125e) (q (ReplayFast.packedGroup 6 0x149434a87f9017e298419b89212bd90ebe3538083104d0eae29283ab0f8e29f41f68a9500fa0ebc2d389968a8305842a044d589aa1582293c07d0a4a1a5426284c10a4d16e62de94ee8b5b36e409d868d0b231db4416457b90320a2c05f879d04e253022bcc7a7286d15ce238808305161e7441744718aaa1e3423844e18ca2085a26fc4df09c20a741f981970ae3568ca5443ad890a346219bc07d097e13140b285d4842f1a9410b407d866e01f4554411181d208ba078c0f9047901f603e89da81971ccc05ec53b0ebd01f603e80bd019503ae053845721ad032e06585950c66061c2b680cb0ade0844357854f0d1a16fc15e8a7d284e282424386b321ae033c07580f108ae510c0db862f10320a240888ae523f2049c1d68a130d22292a2b7c2110d5e153c34685bf0b7a13ec2828507022247e422b822721b605ec388880c88af0384078802c819718cc0c3856d284e282435782bd14fa121c359821108ae13b40658687075a47dc2c28832875b12fc26284c1098638fc72188e3113208e40818ae5051258cc1d6453b8e161c24b2040cb8c6615b410886af0d1a032c2bf8628819715b410886af0d1a155440c8074817b01f411586a9042218cc9ba89a90c8e18f45438a611546501486b85b7057a14ec065868d14fa2824063847508561acc24380bd274e140c0cc938c830f061c4d4456d954618d454f41878c862a7a065c5b702ea061c2b680cb01f200b4281938c8adb16dc3548211047e439c91680f88ad3245c0894541897e131434885d08a5356d425544ff8b6e1aa427f88092b760624a5385790bf901f603e85248243207429483a680fb276c03e86af057a29f42a08a9f12be28240908aaf08a7501c3c3879108a5048624386b30d2220f4090845b1e4d15064ed854112be28222a0c6af042216dc346853b057a29f42a091a513521524535881d074e15a40cc85288ad3121c18886931be22a522a4c6b30049150635782bd14fa121c359853b101220044028a6108ea0a741d38a6b083a4e9c0cd822b135114ee35482bd0756501c99b8787010614e63d684cc8a6b15bc9fc40c3a506124c86b940501860902294c58b0c6113fe35785b71012062432785f880fb01f455144f98d5e0af224ccbaf132d1176250881d24990e8e26284c3041a1acc94b41d98b7e06f40b98b28822720f4360407d93b6149403e81130932501435884bf098a13040ad817902fa05b422e84ed1516174448d89230c1e066425f84c5098607644fa820d0745126603e940502b605f486b80cf09f22a7a22ec33708ae2a6434b8a8e821b043411f44578d221a4c54543a39c062392089d0df07450436089810d00590f4626284c108b90e8e03e83372d8a13fc35883a2875729f441e8aae8747501c25f822b280a435c0ad857b1bfe380c54f84bf098a130c34883d080fb01f44d4434782265092090c4c50986083494b407d868e067403e89af033e26e424c957080fb0d1c0ce83a3153e28240cf819914d648aca02812100fa0eaa1f9c3f3223d0fb6a9f8aae875712fc2608fcf0bd23f6a1a3c5250d620e8c26284c10c1e24a4444834713b60eac504957d0836534a1d5c529074614941d589da8767115c1f643ab897e50141d5933714f204ac2f98fd08757130426286b10c1e24a4444940502b6079ca1d9407266e12fc41e842b07565b148bb83b28a633cd44c545298a4a130426286b10c1e21544a086c087e716ec09f434789821314358860f1252222444f820d07e608dca3b8461068e1a3c3498529137e00244e345298a5214be53c8009151514a611b848d090214a45328a3f14ea267c1574529895e056c0f3841b096d08a605e82288a1347ec09f44ed8d5e411c11380551c4613b4389964087470e8c284833713a21a4435883a3135e13142608e4f101e149e870860c8a4b0cdc5544523895229f21f7c28107dd142628486910d6212fc26284c1266e501c4af87f90e22173c48d89230c1e067c0a089e88a130cdc4af8a0087470cdc26284c3041a1ad40ce83a31252215444f823708c224c4348869713a22a3ca9f90df09ff024c4c844f9897e131426184f8866f01e419b44f98d2e00ae2b1802b0ba113d625f84c301aa1a6c2b144db80de519c41344d7821204c226ac919112a4f3a19bc33714f90d1e26284c1068d131e89585912c35085e2a791250b6e085c10a84c7036e141c9c644c781ee00b427085f689232024861445d834651dc455860e866f0cdc2cb8a9488a70a2c8d1443189ce1394008964c87fb1394a5e909a87a34b642e843b38fbe3eb219bc337280e1dd499b87f907661a8c25f84c509861a5c2b08913123e173c31986c6876728a454f433787a2276c9bc8633066e07441f98aa30c9a0eca1f9c6b5074622acb28433793b60ebc1e89379066e1ad41f985a513050fce32a85a513190cde4ed83d126f208342ce84bf0d420fcc4d4865b066e380a1f9c69b097e131426188e7122a4fdc2b043d187a2276c50484a113690f9e0b1888687a30ebc2d28996879711e42159241260d0f1624f8286877f0ebc54a43b3953e26a425f84c50d320584b4f959487630e5421c93d4868f0d1c492860e875f12fc26195370d364d921d6c20d098a130c33f889f046d0eae54d818914b90ea62ab802c874b126c14343a3898a13040ce860e86970ffc1a5883a873b) (ReplayFast.packedGroup 6 0x1f1436a836282ab05546d14571842248444cf8a3107e60a742b8823e82ab35f438d81551b4a20f438141558e362cac0aa912b0206337cb648c108e3735f4595815512be435c067871b1b4a20f466f8c6908ee284cb348d170d220be46ce471b9b4a20f4365ccdf08ee1b2a03ec5bb00f91c3e23b869301ae1de438d928d0cea159c48c88f711861c3a38dc477127e252445d88f70e1f0c3c22f95448de744d47f846e982c6079a187c0d70ef20c3a364c0911d510556875815501262caa0aac6e90f3e35f43648155098a56ec37946e99afa1b2459586e91b491b2687586c88d971b2c63446f18f3a1e3403846c99656024c59586f10d9220f44af8d1518ce1c1eaaa8a128e0340ec33190508d931bc4595815512be17ac84784c526ea34fc23a84ab11de424436492ff18d11bc64af8b2b2aaa1bc20aacb2b02aa4e4c0498b2b0e0e1c3c41e8e390e011c3e59587030e0f33fc5f98c4f14be38e46b6470398d25b3c60847019a2a303c6ca8a5f18cd1bf65a58f688de333fc5098c4e82ab368c0aa838f12be35f437886f28def03cc14f46f39a7e2e7468b8c11090a1a541e546f18942084c376c437072a4e44a948807100607920aacda30942084c595895f048256a40e5815523aa0a7c6d28d7d0dd320f4373cd171b2e0eb46084225a986560c11246df929211d453846d588161fd4abb46d382f6413a368c47d04411b3e02582088d9b03546cb46cba5fe365a2b4c4850ad11b2662d921b1a1519fe2fd84dfa23e16ec51884a109bd19be2a792290cd74f2c34645f38d6631a22f8c5f10be510ee21d8fa88c9748c4307d157285917f67cd85fd0f49183668b8cdf18d225d46cb45ff8bfe035c06a8bc68bff334c0698c008bfb1c3cac84233876608cc297c80f113a424441988c911de1e8c29743b3890e10940cd8233113a226c84888c911ae23bc1d945f78ef22342275c42b1a7d138e24384e283ef00742e1400583ee13aa001c005000517ce00286d48be3001442645ef884a358a2f5c487090a30c22f0c0d50b91176e68b8d630916525a2ecc15f02c234da2a0c49d04261e64179836b0f265a8ca6480f30a81175604881348b9f4cc442391c08b930424098886b10da4244488937724610db61b5836c8adb0bcc1b5849d042638d43da951f08e6258c3fa840b103d15a62418cf28a8303fca8e93de8a63516ca67843712c914beaa9833e8a4f547447481ca8a4b0e4c1f54523a99243d227ac3932a260faa271c4831889131681d86631f61130e8ab943c8983066c80344bf8942084c4aa92df019247f47274499aa36063a0fcd3d9053601fc92a4159ab4e42b49e8817b0d02037c0f8824108ce05640fc43bf819e089a1d1d3c71fc10cde3358675101256ec2fd877526c10a7e35590c30a9e1e7c34687ef2a6617b438b912103ef00542e141878cc63fc20bac4851e4d05a613883d4819b31cc06640f585e603d41b2939c80fb05d4877400da81a4a32002c00d02d2001419b807d0a4a29f40fb829f030e2a7c70e952d0c82265c52b8a87075a165454a429f83ee001453e800d0c6605a4250821300fa16dc6f8829f10321a9c1df9125132e15542ab811901060a2c07884e30be90a7e0fb800d0c6605a410994a90d4e28cc89241f78a4a2a8c3588169175e265c03e800514fa11e40b483370a4a1a5479383bf090a56bc52b400d800a29f40b4807d001a0efc24c400d801a2abc03e800514fa11e40b483370a4a56bc52b8485095615a447a400d9c8e05a2002c0051412003429292c703ee0d042b641f7801a25cc19b93d303ee3fc20b4c005141100361a0800d000a0cdc292807d02d2002436089a3133a3cd449f8983122213d20b4c4a3000a0cdc292807d0d8224fc488891d02d227ec29784f50a6105a6292854100f900361a08168800b01f42928695066e0e8c002800d0b6e1a9c31995fb288220ac400829f106613342d6429f85120a7c314400d8a4a0cdc03e8695001a0e8e70c83a2801b0cdc2608fe5066e12fc7ec800509f600320b4c1870a49003603e85250d2a1acc26184c5041605a433f889511ee1184006847f279e148c29285270c8214ba293ca6f00122a02291c33726bd118671c83ed89ca52f41e8c71710510eae38b84e4801b14945158641144d00162928005001a15b20b4c3371c31003629286b300fa1a5410584c5098605a4006815b043e222c47286a7066e12fc41585f31c9105a6353807d08fa44a4530400d8a4a1acc0b48949001905a62928005154618f44d486330d6601f434a820b098a130c44f88f728ee29ac006893d11ca118411b819904060cdc20d843d0a45003619b807d13421492002c00500fa149434a833707560e8a002c07d0a4a1a5419b83a308b61acc35e893f111a087c230891d127a248c36984c50da2130455192dd07a21834408897110ee25a400295ed153d001603e85250d2a1b4c25f800d000a131436681690ff6173a1d5c6a7066e12fc4158e490bce394a19bc3ab092a0fb419b85250a4e2824359829d0dc61ba412382b50ada2a8c1e88a6b027a4682293c3ab092a0fb419b8e4f0682203c2e485270b8e2a8a293c5250d62149a2e4c3ab0a4a15b496381868b8f1ee415a44d5901e20da1f6c95507550cde29286d90dae01f434a84bf0986091c54f833710521dd43ce879b146a135454a433780fa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xa8631585b30b7e0a823ecc34d211e0ba43e5c6570f0906de0db81ad0f951f5e9ff82e985d216a627f84a48a8b193c2d942e985d212921e4c78d264e5902174c6af12be423ca0290d702e6033c12b83c90a0e1f54174958b2c12121c3598a1326aa58d408186bf09ee47ac49e42e98d8224f484887d5074e1adc4af940502e6435c12b8507019e423c1a686af042216cc2a2964708365064081859309ee15540cc807300fe1b0c813826505d214ec2a1828b0b511516360893d2122257c1e4854518a91f5635781c10f7e590437882890b7113de9248593102a20642aa86f104bd0f26a0281732876435c10882f3093e42bc1e4964116c61e7476a8e40894b4354252834589ee0d146a647cf871e3ef2391cc550df31acc35f893d2122151690d8d048a573414360893d2122486c62a44f7868a1f3a15ccff10cd2150c29b85450a5614347fb8fd91d123f9437c82b90e46472427b47d38002187c7bb411d86f61ecc8d184cd102a047413a87570fc5129686a84a48f9f2de42158d208bcb17943cc47cb84ae435a3dac423157509de31787ab0a0609dc87347a98f524e6a3bbc17b25a61dda3d5c6810c591ea69d091a48f4b1e4c5934799872a10622a9c55300591e4e3218ac08f1321cc36047858d6e16ca2a9cc730aa5140628080708f071bc4b2047818b7a1fda1b6cae50c5503d61b680f48eff11d4531471b836e1c6a3bbc22f04af037c12b47638f3a20323aac7972d451d463498d708e9b1a443498d9283271a042df90e7095e03bc0c9474b80ee45ca3a1cb4d099630fa39dc6910d2631620b3c65702cd1cb61bf84ba8e3706b401644638cae118a150c2a10a95118e01682a127dd09de06f8276863b02649c7831d1c72118a373c6b310b6486a231cb2b0786118a18ece4f02021ce404c849304260c7485492df242a44443fa86cda27e20a218ec31d0d9a04047278099092612ec2008c6a8d9b02642ee86a716560f0c6088e3906ee365c6ce8b9d193a0354373431d8d6e177435385410cc62cac04c83c31822393c08087390926084c71c881f0fda1fd44148473062e0c743668efe8dcf023c5bb821c8bdf2e74a1e8d3e8787026410886af0786439ca02882d266e4d640a886e72ba64a6c2f747038b2e4cfa373c09907864cdc357882d045642b49ca93e9267d18362bb964087871abc04c83c3105a1834345c48f0fbe12e2306c6af01320f0ca02933721ce5aec06282110be305442f7c49508e50f0e2f885ef01320f0c412844f091e12e41c586af105a4cdc38890e704224fa482992530faa031473845f181321abc416933721ce5014108918702a2485424a91908bdf4e5404c45eb827a38d22edc01d0022064a2b4ca131a2d150681d8da283034bf40c041299176500a04cc1290b460262297c42b02be1e0204cc0990b2e04a21d9d09108ea10aca49409982520f1404c8da486ab12140cd82328133365c04c8b2b1afa0d546088d1713b231a21aac1290d42304468b86030bba337a04cc1291afa2cac4af85eb074a1a84415882d18d2358c1aa8b9d27fe08ac69f933f083a02621aacd170212358c2ed85ef0a5e0eca04cd3792876501499b8099272600744a38faa8253368c094859916560d542a090eb0c191506723812886ab04a41aa8e4727021a143cb8b2b08c602cc1b596a30f6e013c3f193b122e2138e961835c88c7365c6088c6914be345a1aacb2b12be43ac35793810c190cd681d8186851f11e419a40ffa18602cc38c87952d46013c17982130a82127496b8473051e1fc407f878f00e10d2e23b9106863f03f42ff8ef684b308b439f90d729ae494c063859284af03bc01641298252368a110c47908ea2f820f8c25704b217c2094c12902ab1b2c6be412989c6055459581f1044235ec6078695063e53ac66e908b090604a4a158d60863f303cb678c66844307c427181551656088418f8703182256bc34a84790bfe4164448888d10e223c409884ab0206120c11f81b119761c3c6a9431f844207c427194eb0e05088659581f109c62fcc34a8221198a034ca16941f112219d43598915189e56bc6b687790acd088627181f105e62fcc34a8b2b29d6313c35986bf127a24fc4a19091111a21c418f8d6d0f3e430c1a58455091608846a480cf055e1c64196434b8f8a127c38d82391bf2040c2318362863f53ac62787c505e6127c06a8e37038a55d4098813508aa348c0ad81030e3643c487b836308de1a2c6ee831f0f9a0d2c1e9429f853e223483041f19afa138c0aa81f116561c0c60886950ad232b4b648355211515a634a908d19bd07c66be8b2b09c6055438182130dce0a7c06780e301e607c411f8103026221b44468c110d2a41621aac3550ad1138e6be84e30d9720f46d244e38e5a1f149148b2b09c635f435782110e76121c35986cb0a9e0be4346866f003a435c067862102064d52365c95f0d951cb62718d7d02aa2cac39d86b30e5a1a443a184771302345a3a1ccad19b21cf650983bf82fa0efa396d5f72cd2042423b8cac89c71cf424f821105e611cc6be895f165648a43e2872d0daa435c1cd8363019e138c08181310e7628e4435473d9afa2cac847873b1b2e1a4cafb81091a2d1cee4af8c688c4356642ca86208e5f43ac67f472d893e0844179847324521f1436a8363024e03bc86b471b893e11cc11c81032452) (ReplayFast.packedGroup 6 0x5a8c19495030fc64ec413784e28063064c003849f05e601ec018964f048648a44e787c5102a206407c86f10f7a097c05f828b0d0609c401b87cd065a033c1e0841b095a23c447a888d122e41642d4425dad7215e429c80be832709742cc825d0f8e064c003830109b2194432b83271fb21e5cadc96b91ff6200c37f8275034e1c747ff876912b61df226cc25d0b3e001c0c986b7289219a212ece3904b910be2ca866884bb064c3e580070062064c35b87850a1a193c8de8fe504ee241c88a821721aa10ba10bc3a106020a941328f9704ba372c37d8fd90a7a3fda0c9c4d9032600c47f882170a031654a2144d9832600c400383011fe24354b0e87a50f2610bc28684d9054a09947ec90dd1f2d0a868d7910a8327064ca24800683273fc4150803103250a86280803100f62b54a138ae306be0a82217c4511f9a10bc3da8aea8a03150c00385b7101256ec353878d0f3a17d42fc828b240618a42dc85008a8700c43eb432789ca1c5c44940f3851620ca031c5b70c5202048e14031800e00c4b1f8031000e124401880070d6e2024add878d0f3a0a2c2dc86f10b6e14142a286288063018c00380f900c603cc1938030867f54dc62f4327ad9e11e462f8e37111a48a44e788f11032205437887bd051600dcb14406381e600c4b678479064e00c4478888d01e65b3c03195370677166462f406380625b3c079847900c60c9e5208c3480c703cc01886952d9e001c478888d2a6e416484080cf02b6317c86188070f3e0704adf878f00c615ec41d40f3848603cc00389730a9e084c35590c30d1a07047e442b98e6a18ba079c03108f203cc49f8949111a23dca9b8a411a1d03cea18803108f203cc2558483090a33e2079d12b020600c4a1388f1111a4204a9b88f310e21b0409981e1172100c603d80f30062150c49e800721220ae407cc7c50566201c86140f3806216640188543129223dc00386b70a9e090c256841b22560c9c08f833b12e603e407985950cd23ec41c782650d56430c3cf963d0af90cee08f812525a6092c016826f01e61e7ca314327806201ec12dc5950a7500c612d84fb00f600c42a1894310e224f4848800705720bcc3e292291032205437887bd0516097c138959b149a0cb215ccbd724362eca12dc07b006214ec19387848063150c4a488f700f6090c256841b057213ec28680072256154c22e8103023e2594a0c8789010e00c44b980f904de3e6c5eb8103129223dc49e88c5090a12ac22c833b067e52ac1d0830112e6187c07c8fdb04de49c47c788a104b50ae63c2807b000e150c4a488f70d6e14ec30084ad05724b4c2c8942885731f1c15c45918206092c09f826f095a50643c4841b019e021cb1380588a8701ec2a185910b2a58922dec6ab04bd164603d85910b531afc3598bb28b231b042a9c07b0aa6190ca138b3c8aa701ec606454380f61b0429dcbfd0c82303227ec1cf056504ee2c8813a89e71a543488bf089e314447f244719eb2173482144618d0216f4415876310590d768b8835c85d31a543498c04800f0ba400383c78f2e57ea195cd7101aa2fe2174c0070b32001c2cf807b05d2001c19583278f6650dc875883310724e04b5c8ff10c360a2c234959b0e32204c193432b800e1eccaad943710665ae42308fd9023a0a2c225870b1f9a3fdc28d93f285d3391c003402f964e57b456a40078c0200bc2e285b7094a074432882e90a1a13ec1e381b91fe23f944958006860b13742a542e9894a194410b878485432cbc6c18d9b182a0eb468e40698d4e0e9c3dc87bf010620bc8b786f0800f13cc8b184f100d23ea43938f2f000e3ffa133cad52bda2c2a0d6c6b30d7e461449e91d11619038e2de86f0805f38e425287cb1c7200ba04dc13f01c5018e234832b065a099c1c7402fa1aa1e1427d84a500f6180403183c70b7e3fc47f2802f08960a82031c4fb0c0206b47f88fe5005e43ac3e7402f8a1a074415280b11d12018c279890f10c6026c919802f032a3d52150c207040602ac0ca42778c0213c4279872b00da1f4a12bc47902e905e62c2943881c7154c071802c80ff36d45688abf02be2c1a03dc07b00fe16dc3549247070e19440be87a9045e037c38d83c6814f11d40ba407f80f6029c0dc881d0d6e556c86b86af211e037c03f81790a0e534431740a7869a029a0c9c59f288505e6016825702f1029e03d83050cae13ec0c9817b211e09dc1e3862f0d0216f440c8777014e081422284ed0de2152c903964084ef0ba403d9427211e58ac0cc8ae3230a2c4a0c9c30509f601ec32b86b7032618bc2ca84ed0792435c14580df0a760a820bcc179045d064e0db807a80ff08442df816d2a8e18c49f0858b2c1501ee2d4834d0d6e01fc86b82770cd246f4357807b1032185c14485ac80f71abc31886870b7a16fc0c982570faa4fec41d807b08d2150c27e86f129d2097a13bc07f060a0f1c13b86810b7a064c40c82890de21a2412f414f889a0d147e1407f8fb2186430f86b7237a19a4a02814f26561abc86b87d504ae20ec238807f0a86119c3a280bf04be1e0437847d985d21f5e3d28ff0860b1adc182462b8d66545a13bc62d04ee064a174c2e9036e1f5c2db9247070e194431584fb0f511f5e17487d70792435c06f908f09da06dc3ec87dd0c5a18bc2df850704ad1f7684781b7069a1adc145853b2b96)) (q (ReplayFast.packedGroup 6 0x1a43ea874d014e34d2003c0cd04ba1acc34986bf127a424402685c7236a121c11b8199129223dc0038179103a126c24384cb0dde19e20bcd545194d001e066804d04ba121c35986930d7e171c49e9091236a08dc0cc86b7000e05e467c40cd899a01342e3825d0d661a4c35f894911ee17e424384cb127a42448da82370332033465f881d093619e625686eb1969033612e804d0d2657dc24386b30d7e252447b85c7099624f484891b5046e066408186b7000e05e46b3835f17da033469045c78b8e2d9a066c0e90199171e026825d0d661a4c35f894911ee17e45ae86932bee121c35986bf127a424411b819902061adc00385c702f30e9c40e81788beb48845c545c7800e1afc4a488f70b8e03a40668345095903363ea80cc84bb553462f954d04ba30d2283c8f70bf10976266825d01120e347de425d809a553412e8507099b1ecc2bc8833099a205414580dd0be9141e28383a70f4631bc61585f9145e16a2283c507049e23d448b86c10c8e15ce2d08c568a0f12143498b43167e11dc17885f9260605d447888f5166219dc33c891710921b041c98b4109fe582227bc47702e9097602684852a9a097427b83a7103a01a4b0486c11286252442b88f7169a51a42658507183630f421b839504ca07041ea4507a8d21e8c24287d1095a1d0c60e877508360de413281c11c7913de5a6824f11ea245c36086330c8e582462b85b70d4e469c40c82890ae5093e83f8c4a835b553462a404daa9a093c044804d19f62d7c6178afb19521a4c359941f0d7e2f3c49e82110d5e435c84892532c8a3f8406380c519e21a3474785b726550136aa6824f011201341d3955b0f460e3462a81ad162a162484e41ad8d661a4c35f86e712862bcc58d88570b510136aa6804d161a2af458a8adb03361a4c0d6424f9a0a093caad8d8309ee55341278c55074e35c435987a3251a250c42b85a9199513deaa6824f18aa12341d3881d0d6e01a46b5958b062206640bc424faa9a1d4462a86b30d7e24f48488b85030b3f846a640cd844e1abc27b818502e6141c066824e82f316840bc4689ab720a2a252cba9260e30da12ec25d09491a1e3498b248d0720f468e464f890a17e42548425197d18c614087492051186e9e793071961186665b8be68bf31214aa245f58b7e12922edd5951a25171e12b8b3c8b7f201c41445a98ef21f422c8c0bf1051163e5d78c548afb191c2ea82e58d2621b443889111286159c33a86ba809b013435b814fa34620543d984cd0af2091c06e81b7045a20a440387170e16167c1a2844d032219a47df8fc51e8e053c28d82e4809b02240268d710afa341466589750c0631544af8bf88afb0e346648d0301ae25d47718c5312be03f2026c089071a3ef441e8d6719ca366c5d08483084a134c7d5804d182915ee793847715ed156eac7875e84fb0d1485e405384fa014c02782268aa70114ad2454589c64dfa2a1c64309810f3674683cd105114e639b86f080cb501c3578064811338e4044452b8c8e341a044c00701122552032c0650de113c6a5684b4896f190c6c94315906e0ad430f95ce852f0bdca794273892a171a044c089242a001a044c0070112125441b87bf0f720a2c11682731c76435424a82bd2b721a148bd4273800e0ddc0f7827304e2220a0f7c79d06590226003846905ee13c41898317062a0bd43df93db106e001c25b800706fe1adc1a0882908c2022414b81f303de016438d44f189e20bdc23495b90569143641688290d4e50ba278c469000e0ddc86a858e852f398c2d9428586ce156c14b828489c71a9c89240d18d2a034226cc5b72bcd12be1cc86f086bb1b9485d40858a060212155d01120420aac82441cd839a399c73d81e31d010b0613294f12175092e9d8956a842f43a49ec939f05364f8cab6416b8d66225c90d40498b021a32003c007009243543cb96b9069a57ec3fc825d163a2c9c5898ad502d62c2a024c0490b32001a0dbc579051601c43d688328093001c12e80070f2e501c024836b0f6e02cc3aa87e3009e0b041ae4049800e5ae49c086a7264e50bc3cb940721aa391c8d1877b023a0a2c234844b00921c64385832d0b3e033c9d894871d1630745098c8083671a5432096d080db0e4c0af936c8063121c0364007800e00c40d2cb1d027720f459740319c7200c407cc6a72bf620ac3c6808300f71efc2664031806201ec87595b909b2069407c407b80625534875807b01f335c46828bf914be315203dc46121aa084435793370d1a50bc09d88330b1618c40db84af0bb643ea018c007107a00c407c807b034b1f5499b9407099a1e3405f40f9ab72136203dcd9b18de305406a90eb14263472018c031000e20f46a28c6f08ea121c86a90eb1ace347420e806da97e486a018c007107a257c86a84d91ace36846a28c150f3a31740b54007800e51240188b1d042e001c03d806d0f6e166470b80f8829713c47fb406d80da085c018859f2bde14aa036c2170062001c11886010d6e167caf78ff10cd20744a1481b3049616242c38f771eaa3ffc7f2814b00da1c9c0d24217a1d600c410b8b1c89b30404727881505390f06681921b18a5085e71c821684ef1654af74217800e1e1428684fb1fca0f047f88277120e445410b87ce878301ecb1280312b16509c39142758d4e27920c9c0cf283103e63cb836b05e6) (q (ReplayFast.packedGroup 6 0x2c023f4c63d0d6e1f961a0819100fe1f8e3318f5c88b71ec479a87d8843b082c2da896f043a058422d47dd8f3a1e340fe916f03c91f6634986b10c7a1af449f888d1a4e50f45fc46dd8dba2caa3d8c5f30f621a4c358863d0d7a1f5649f888d17664c1c61f47b18d261ac431e86bd1282102419987bd19de057c3d845f38faa17cc94647d7a4b635fc94247d5927e17be44685ef18211f4e39c85228f9f198c7b74347a7162caa0b9c0e92b4e089c1a381730f9d028e0748379086e099485d86e505ea08ec0518291275d0cde3608633066d1f3e63994808f8751240c3435b8daa0d6a3c7c19f0f1d116e2e8845b28f11bce3799404863f2cac18e831e8f7b18f446343db989e27246a442c184ca0b0446f83da8f6f20249d64777978211ec3bb8bb48a4f1f0c2934353822e0d4c96047b197ae30441998bb28dbb3cd46be4333891a4b720eec4790d2a1acc24381dd0d7a0ccc36e831087470e8c6b8478f811e109c0f4478997564c1c61c477784aa0c2a3b4cc05260e34d23afc83d17411c9e35394412bf51ba621086e88e271de4389471d958a4c1c577471388ee36f422f87cc87a31c4c1e846ff96ba4f3c59e468988ee4bfa30fc1911db1045627c80fd0ed1043e087811500590616359893d212206120f1c6af280e5a6405341dd88f2078c37f944d111607748e841e3a10211e437f81e3289901364a488f7127e223449e90910d26186c02686c28bab10b48cd457d86e64d7445c82f30f79158e60e82551855150e98393cf1969001e875800689f7003461544f1a60e4f3c60f44c1886a188a0dec495048206f49418213242a4f4c4aa88370192205440c8473080e4804090838a8693594c35c41a7834e23049dd42e589120a04a6241a78d26245c47693c481a30a0412a900c8087151489e868d014e069c2828ae4800f010c687800700861a4c15e83410d5e1e3c5b382e501121c8c3938bd701a2344a172c043000e1e3c5b382bd0d5e0d0486a88750e461d7c34986b305ca1aea18ac927074d0b9649e893f212222347f0875082f359749e74043800e1ea400381790112010c59282bd0d5e335c1788b910f123014a058549111e1dd44678273105216fc3fc806d1a69010e00390d502f2022426082bd06821abc1a48d7f00862cf40038179011243544aa84c106820af435780fd069235fc02187b7092a1c8c13987b901ae20dc60a8bb30ef215f41728bfd026204d43d884fb0206021c5dd823f0eb2187c18a8f068087035c1788603279e11fc2a488910eea22fc41483090ff22e849e7888d127e223c4678891122a21c406b87230f62175435d80d10cea356c2b1806d00850d2615e86af068202243be8cdb16ba2f2c06a80d182c2034410e86750ce622444478915123e0d22260c2bd0d5e1ddc6bf8ad50c062cba1a4c5672a86174a0bcc00702f21e245c884890692001c79a8c5e86930d040cd84b7200d05e600382bd0d5e05e41a48f3517650d260bc80070b4e1304301834909e23cd46154349892a20dc40790d510ea32fc5ae84890691130679a8c6e82f3001c15e86af21aa0d04246817917da30342a18b3c82f3001c2d382bd0d5e0d043e784f10e3a123486a81790c061c8c2608cbe89e3125441b8819102a0af4342837d0d121bc417b84f08f9f0af435790d5068221d438e848d0d6605e430187232d8632d23e6d3cf01b251c21a4cc2b196a55c41a447cb8b4236323dec0e913ae4e5c11343ef884e0fba3dbc9750efa05aa3dac0d701aa2f2a3d4c68f05791e4eb16940a8f1f35fc0034789a1aa355a3c0cce9260e2f422a6c7a30ace1534ae6477d96ba190c66d477781122bda3b4c75b1ded1d8e8c182268eb7035c5d1444188821d6a3afcf3518691d465e693cf194d1d1607e87271ded14ae2958b668e572e940768c2c8e4f1c9c06a80d717791c9e5768ac68beb58542fa47238c86344c6068cdb0c06368238ecb3d1742180c5ae46dd83aa1b72230c5b708c11c5e41e96488dff1a544f346eb84225452139c27312a901b623e806c89bf084c26f4021888a0082369c4450da51aa631a9262891f123c8af44038806338218ec089063919e624b8a148c5310744a745c7890e4e9a2a4c47f242d1336243910289871ad4b6543a78d2a1aea1a5c69106950e8e41e8d9a84bb391c5d041ad890a121c61a41218af204820a7c6432cb5048605380bf0d0220a43c880dd051653ba066c69508f20cca053c0bf1055001e0038121107a029c35b80cd1a39048668280a7800e5534053883d0242121435b814f035a16dcafd944904ba15e43c881b7836e1b8c123425d8d6643546cd8d671a8a1a4c0cd83a3200e203c31986470c5213ec6c641ad8d6e04840a790d5090a1d3406681799ace150c6d0414f819a2e82090c6b718de033686a814e8107529404140a79ae206b42468b850d26033410886af266e501c38880a70d26435424686b31a9a349c0cd83a30a8a401c4078633146620ca053d0d509fe562c05340cda1aa1acc066958b1a9a2fe4a248fe10986349a066c69321aa1234053d00703363532034c6950d262f42026c47921020754a264007800e343c266800704ba01345c8854900d2366c24386b306be335c6028d5708ee17e4108966911de1d3484885b709c608dc0cc812080d3013412e8007172215246cd86b306be30146ab83a7103a) (ReplayFast.packedGroup 6 0x24f48489651127e2234a9b93070f861cac9d98ad6831318f435886bd127a4244b28817508f22eca061c4a301324ecc68b8693090a030c608847914aa05d4255815b02c223c447a8d9d1222245c19b41779762087463041158942084c1ca81772a520f641b3880918f9030e2758221095217bc478404d800e013408a81890186257c92d912b02065844a0c40c3822a030c349804d022a0624137863d0d621aec49e8923094204b400386b701fa25541a08e4f0cc6203c7848c6b01ae03540cc8e55178909fe922823e84df04b400386b7078617fc1a080fd2076198c7844189822a257c08a804d025a0c7431e81890d261ac435d894310e204c68958103065604c20c4c18900990456026811518aa09bc026812d022a1a4c0dd863d0d621aec49f88bb127a4244a4e92dd08be120422a90eb19520c3c3bd83c084df013408a8c550d26013409681bb022a18f435886bb127a424496e819d046a1204081826f05e61f14914836321ee10341a38ded081509bea4e8d04822b1a4c09681bb0c7a1ac435d893d2122062408a812d293a13e487587448377001c1e1831e831304b40c3c31d0c7a1adc0038ff10682198a0c2c3950312529c8c08437072103a656893cf15e901fe0e484c9072a10d40b995c6809b0134a2480070d6e0cd2026c04d12be013427c8c550d2603a402684f9030a1ac431e86bd1282102449e8923212208d408187f7033a1abc31e86b124521f14407861309de164c2ab9253280a056c3de85d5068a01fc2d84185809a13e408dc0071af901fe08d8184809b03a43498007009a2cac07e826f0d6218f435e893d127e223448e871d279e0d040c8807f15a237ac76d8de90b6a51e42e8404d975e013208cc77926ed043625095a912e644ac109895527a603243ed404d81d21a4c0038119021a0134358863d0f621af449e893f2122223445d84a50c364b7411a965b17b62f045fb845f020618643bc8777030b0dbc1468360809b2fcc62786b3009a4a32086c6b7021a18f47f885af0ccd04363e38bf3189e1acc026810c823303a46bf8341000e046431e86b7030d05ce1c088b8823343ac1a0819102321adc39187e2823317645f08163180d043634987d70d7903a608681730376046458e800701d206144b9912b140e025c1134185800e03a4a538d73050a1a4c35886bd030a315208cc10d02e606ec3498007023202645868acd0d6218f4b2d924f15b624f449f8213094244ac4b995a9111a24749228a0720ae087400c8b17101256ec1ec8e8d07ad094618986e48233116c1ed84a10d26001c92d811906d20de44b284511afa1ac435e89411a9a10240cf8c8d06f2109c0f480870bf904661ed84a10426001c08c82f3022e149c11f4119800e496c22d83db09421a4c4b28d7d0d621af44a0840904fe099408c897305c6106c0f481e7010e056c2988f4304a20a5c05f84af26f509462508f4329524444ac194c304a20f6208cc199023208fa13fc6930d621af44a0840908a235340cf8c8d084e07a40f3808702b609fa257c4af07b1116e72383da85c7558c17143f7ad7215e472781010e7202fa1edc00727660f6a1a3c63d1a9a067cb2d834687b71a4c142863d07ee596c62a4347982e109c2288f688377001c43a81bb04262cac31e84950d6e2554a248e4f0e7205c441485230cc60c5c828427f9d2e3d0c2ad41bb965607240dd819d1eed06ee56c819f1eed05ce0868693000e05cc0dd83db0d6218f435e894108120d1c5868b01033e596c3748adb162e128413f4347868e4ecc3fb43f799e20ccc62043db83762cac142834781d225cc8898a070ec50a1634983da84df026456689ef160106ee3ec8d7c82e713e400381730c7a1adc43a87e482e721d4595410d8d26001c1428395021a130447489e3042205cc04c8acd1bf22b6c31e924f06ca4b74703893f15ce1154427888d12de56ec58b417391d20da46fc410d850a1a4c0038347021a35f4358863d0d7a24fc4a08409163a2474108839509361a4c0748173294e09bc113815b28121fe4b20831b07aa106c3f8410d868e0a141ca8693000e35f4358863d0d7a24f449f888d123a04345668afb043a0ccc58b8adb290205dc4b982f50376062ca9c410d8d2618f435886bd127e2474446893d07ee52040bb82f5021a35dc10e8bf886cf0e5424d843706cd04361ca8809021a0f621fbc6930c7a1ac435e893f123a223449e83f7043a09bc40487dd2b7509be626833319f905de132826e821b062c0bb81bb021909bea4082f509360e54109952904e209bc09e81bb2952179411f43f7979e0ccc5d44367a72202fc40d829322590d1e4e182858d26001c1a38367050a4e2c58e42858afa0a1459581030d6218f435e893d212208d4a758ae286cf0d1c349800706ce116c358863d0d7a24fc44687eb0d2618f435886bd127e223449e909106b2040c08b823509490d9e1a383671bf2445c31183f72451116e9d98b2a868f1a4c003845b068e13e44af87e888b7116c2f986dd0fb11ec6358863d0d7a24fc44684a50ffe0ccca1e8bce8dbb106c9e945f3800e1b742f9445b800e116c3d887fb1af91ffe61b833319cd1fee4af87f78d261fa23f8c7bd18a91fa662a83331a091ec69c586930186001c1a38ae306662bfa22dc693000e1ec436e86b10c7a1af449f888d08b61fa43f5cacd260e)))) (q (q (ReplayFast.packedGroup 6 0x198c7c24137826e316a1add6251aa62fa46a88c43009a058496e893f08aa5792199c4a112e656a4ab2425997d209645ff41798666257c0bc4333866613e401281dd000e0d141ad8d351ae2266462f435b9aa6316c6988d6d03361acc23a85c684c31c141304221833e067462141dd83ba257c110430b893620eca3a84188443001c0128d970c7a1b04003802504420c2c6cb422189f20776012800703ba05e46028d97249e24fc4a4888d11ee0d6c840959502b60f74110843728d232621adc3471ae1037640b813d01ba16fa1a3d48112aa10d47278771103604f405f85bf0e2a53c20bcc025000e301434a817883bb009419989c3180a009400381dd0616493a199c025000e0d1c6008bab17be26645f787a9066643ac5e841dd9ada077462d43478d2a00940038d97009a24fc4468789066643ac3c0430b927a42446b8965118bd05e60bc8d9685c72c946c98cd723e2301214bd5bb10121dbc1ea831b221108f63538809299908d60128c5e8443355c3db8d9282f3013449f888d0ed1053e00380251b2d04de0a78d8e804b08844af8007004a04dc0bc883d1b4a20f434984c318dd0886012813702f220f43498221047a08d212cc19f216508f631e86b1107a3054a248da12cba565211ac63d0d623054b618d4484430094003813702f21b2a10ec42b08ea129a0f3c6af069a15e43d985a704b2468a0bcc137000e128c35b877b1c8e126c0e481790c7a379418f41798946169c04c415188ee5ada09bc06512be04dc003815102f22fe434981e70d6218f435d893d127e223448e861b279e0874a248cc282f3054409b82e30d26001c5fb8d7b19921ac431e817882a304dc032800717f21a4c2ee86a71ae635f435886bb127a24fc446891d043a35da09bc06504260b8c2498221250e55f4aaf9407266e501486b943b0e2204dc3d0823d0ede11cc1fa81508443001c032810d0232393c40783410d260c74358863d0d7624f44a1892310e2088456a8c0d1caa06640cf823f17da040c4fb8bbb06ee22e2110c94310e224fc48e888d127a088410e89a5164e326c06a9432823350540864065823213e462a82e3023213e4a0393370e221dd41088693000e1acc03287a10ede1dac6be863d033a1aec803893d127e120424690911246244441a8473046a203c08186110cf6159c067822702a210141b18d0480cb046427c8693000e501c3c693370e22084492d8d7d033a401c240848d091634146a682f305521f0403241e7998a180c397411985c6046462a8693000e2fe43598d7d0c7a067435d96c3200e24fc22a888d12de05de69394491aed0466003829703ce05dc5d9869306161ac431e86bb127a24fc446891d09e24f3c10e81188617309430190eb186105de0bb8c6683cf001c14b86930d660d6c31e819d068e1aec803893f1282117c22a848d0916223445d88cd08120d845f68bcb17ae1de41878ad502e60dcc5dd89f126ba106c5f2830b03ce0ed49e143618d264f3c2a1896f07210d1e003829706b6067431e86b306c20d9c4e18347113222349e78ce486cf1b741b34391a892336a1adc007052e369466f8c110c0643ac68b42978d260a5c63486b10c7a1aec49e893f111a24741ad944917660874631435b8c7a1a4c35887d50d7505de5d8863d0d621a4c35d96c3127a24fc61e888d123a51240bb4297a7a6106c34986b306b618f40ce86bb200e24fc22a848d0916223414b839128922fb4b368d5c87232fb4b618d20852f10d49c7829686c312548758341106e2f5c1b08c0a86cf0d9c445888f2122102489387bd091a057c8758cec86cf067431e84950d264c1c8758341106e33b469d8361901e1234533435b90ea0c721a3cfe1224e123467b433782be432a171ce4705c509fe08087a72a5e393c25082130fda1fd4b5c847305fe52c413f42e3800e1adc2d38d7f013218f43bd849b03920b8c18fcf6f14da0c4e1a2844d1ed10b8e0cf819d18810a5e677930717ad0a1612a824f85023e1a110c93f123a223449e9307043a34f2061c4692409013635892ac804b030c4af80c3009a001c35b8025044218f435786f3105508863498cdf18d2028e23b9668804b084434980250d6218f435e893d1292424447b965128d2307405182f3093e445c91487c506ca0d6a051d469183a06b43a1824f09361bb2012c4a301324ecc25180990d2631a468b86b3251a05d44a4802508ea23dc6b194690145062621b95ac822b15e42f587911059028e64e80a31a7d030e08a80c3009a1a4c0038bcb18221ac431e86bd127a252484888f72ca217e45d9824317ad0466a248c22822b013423c80c30d26001c08a924f127e252444688f7279e4c1c52295952ad2056c08c822104860622110c1150d62077427d41898ea232946559469101231c421b93ac823329140ad9595279e11e434984850952193c2a18cdb08361eda08ac693022a391c66f93cf01b2224448a8da50232003208ac1dd18d1030e02680070d26030c31e86b10d7a252447b818904261284a75822117ae53ac349863d0d621af44a488f728d224fc48e888d127a11e4a9b821d148a4164ab4815b019e0a1408a85db15f231e440483792ac10a1698394eb19dd0886a34848502ea132c83f847917da2f943768bba8313030c349863d0d621af449e90912ca22ecc34980c303121adc31e86b10d7a) (ReplayFast.packedGroup 6 0x4d1a0c6c01103190d4e03f887506a64ecc03f41e38726078a1c0c79d100a5902071c79d0516168433494390c5a141407143539b02052403f8d991a86346c242938b06a6304a1abc393281d0c7e353831e8293166c2d3814904ff21d403f4273a71601fa12cc0dd020204843d6827e847b15e472781010e720eba03fc5a700fe369a0b8c47f27ad020e25f912a80ff01fc79a808280ff338c1ab807f02e24ef4041417180fe0d5c9ff859b076e304a03fcce318da0d5c041807f173e08f424a8837101e25543d1800909f205c4875827310520e0412c83b787ae366212ccbeb17a62edc0cd825887030e04220423d81060024041807f06ae12544aa8171106e1ee441494c30f4101fe1ab8395010610d427c90d502e608f44f8807f06e654ac4c29293003a00449444083810636021abc08306ae360210fc48308ee129c478820b02be0e4c10f43b384aa3062041c083298d0e66144882d1d4e44b2181c6fb26750a663558439072a0a6441794cd06b619e214cc49f100e0a62159c2b30f161e6c27e828b100616e2159c6ab105e52542de88070f820aca17dc80109f9087e466888d043e086c1db83bb0ce20c1c18189948533200c1cc81cf225a0bec14c80be87331aac14482fb02790d6e3c5879b02790d56415882d0e220502164c79b0b790afe47786772c1d078e21590b70439020e6d3808319c631b44af8c130c0643ac68d4083894615640a481d106b653f4041848721d6338c6a18d651a36134c1aa8c13020608443579407266e078cb4c880303820afc3b782c9106647dc87a435b89360f740a088370dae1b641168c128107128c2ac8149090e020c1a9c69b0795020e251855901060522147c289106d020e2ac83a1051e304c03d82110d5e4cdc041840c851f121c6d183b3224d014e35793bf00a509c6233846d07324fc2134c22302ca578a12fc255190d06de2bc840b036d06be109912b0942393c08094b10fa5048603d812081bb15e48d0881b01b905260a48d98813f0da4179809e83531a6c147417f88f20d6a0b4c2f30652431424f951d04e239043e087bb1daa1a1412f414982fe360208bc395103604f405f816881730bdc3b9409fa582027c24e8117035206bc1a980b9029105fe0bf93b307b611e40078baf04d2109ca6d8d1b1a8635942268367094e328420d8379015a56e4a2d94730e6e513a226cbaf18da23bc4789091111a51dc52283371b46056c067827506ba16846cf83271b161d94b4884d11fa5109e6a183c1ab720502176c5a10cc2080a134cbaf074231b40d682691aca280c00583c101f2368a134cbaf035a0e841348ca12ae60f040a0879d2bf509a61bc80ad087e05043ce826910521c2c17643dba716304a0bfc17f1b4d0526056836f029105fe87583db084e003a0b7c16f02fe00b2213cc1308331abc856822b081b501c99f9336881719442db872686bb0de41ae44058f72070414e83f5851616e21aec265088a0d721e0c4790782490452243f1abf61e3412343ef906e07049c343dda1d6369c1edcce307af180c68d43c19a8605946cf41bd89a23c12086c1bd02190d9e24283638846129a007cb9f0b46003a1add5ed08524902137c0d9200a4f3a0a8c485083a0e4c4dd8150801f2e7c03c800f17422e445ae83c506b609bc5b3435b8d4208441d29337280e1c443d0876b0eda20cc34695830c2e4de219bc69b20b1003e0078b90863f20bcadd95da85572e1459e83ad158100de3ce803684fb0bcc24b95f4801f1a841e285dd105a1dd4007939921f228a406782ab16cd003e350882b105a4de46ec87750bba0f1405b800f06460c8413e8345089a3efc7728b670aba0c7c5a68b3d0bc22b0218fc44d06f2051c979919f16a509f6350882d0eea17741e294490b4a09f45b342e58d36178213ecb3d15820354155400f878a02dc5b385a5001e09f4350882d0f1a0a1c234882b0bba0f1405f880321760b9440981c12b410b961f8874110650aae5a68ac1172e1a5c2e4400f96ce11440078b8516f22e645a942218442035c06a8b3284df180c59e42219566036455b41e783ce05e609b8025029e0e8c723814f004a001c35b883f0392365c31e8221063d053e0128c05029e18f400380251afe05e413782bd0d1e393c4aa87390682084c24a86b71aae198ca619583103e067c3f687f505ca20a42398d350f422694179831706365604ac882ab193109be1a083471b2e12dc69a86b12d8505e60128c0504de4f4c20d8025000e1a5419b81c906b618f411081791ede0d8601280070d6e29b469a435b863a2cac62d8d5301fa17fc0cd8edc866f1a5420d84351b2e317c69a863d033a05e213fce4f04fe207a137c0070232009435b8c050d2a365c31e8c5f033a09bc0e482e51a6a5124331863d2046317a172c1871aad09be00380251b2e046462f863d180a1a5413789c31a6909be0ce965702f2106c687837313e109661f788d905c907762168178830f10840bcc337260d04de0bc8025000e1adc6cb863d0f85013627c81792892077401280072c4a04dc08c8e4f101e061c13786b10c7a01340cf893d1282248c20490b304b22c84a11878f19a2269464a426f800e04dc08c8b2b063a09ba0c3c025000e04dc08c81dd1aa62fa458786b10c7a508c0c38cb8826f05e4a24962503ba009400386b703920d6c09b863d0442)) (q (ReplayFast.packedGroup 6 0x23dc49f888d1a0a33e46878bd7090e1bbc0668a45066e32bc211815b019e06a2056c445015a0de416093af28b60b9c401853882b31accb1a83350d7a02244a488f7066a056217bc2750b360cd40448d051a2632bc34880a282b334143778cae80d333bc0ac80688483068c8c2413f892a0902034c06905ee04fc19ac6831a0904fe2cd813e866711dc348919c80d301a417bd53f03ce2d9a171c1ad095501a617182f71c7201a41d1883d004a2d9217bc2e3063a0bdc04486b70f850b8e35b838d05c61804a2484c485ef18f45b342e381320e3400386b703023ec42ca852a830337e46f8842e82af055c5eb415996ce00240c04157a85a32ba098c927285901a65af802519f5006600c8f3502ad0066034808902b2006410984a10202393c39c8131215248544b99111080e1b32034c159003201a40418d268557530ca54426d8d2a54844bb415980322dc40ac8179003201a40048d2682b301a400c815d1a4d055e00c813180d2349a00cc4a11cae00645c4815700d20064a24942701321ac4a6e8b1d02b22fe41d3894310e235640984257927e1aa20abc0190106006403482572256040c086cb1d2d92332a00ccbaf02ae04341a3912b023e12844b980890426281c3a9801927a625540e083cd07b1043608681568483090425c422184da202a0abc069044202244af815702f22e12110ce47071a0aac171895f01fa05e4771822116f90b8e1c686b7076e1312155c9731c8e0e3410980071be2153cac58fb10d56473214fc63d170909766be863b1ad1096631a8c0c84af4ffc5fc4241abbe0e2a107c59b026d076631a8d3c83530d746404181804a343a034cbaf00d103c61a487d080d30604677818100d220f468e83f7035101a60c08aff030203c418e86b103b24ffc71c8bd700d2343ca0e953683b302245b38157026d04fe09b8b6681e332bc25186b703b22f5c9ff8b67026e04fca8c80f10b32198c81d838d0b2a341ca5c86c883b3128c34a942d211645b4446845f0906106c723893f0a9233e468e877508ba044cadd8099035f18d46894181830206bc41e8e471a8906be0c08213035e257c5f241af96161a5423c908d075a290465a8d3511e2022414f41838b2a34b20c0c1810306391c09d41a98af204840d741838302060c0d4808927fe128c04c86b12c9e095c56a41a9a7fe128c24281a903b21ac4a138098835318cc9ff84850d6e2b540d48a5502b6083c92e880909be17ea107c2750a010766b278321220e11dc56241a995aa51ec0d48b248307257c0c0848503060764044831d0bc6055c358813706422aca0ecc4a30d6e084c1c684a10482076404c85e3098a1ac47d883b706420d8455941d9800e37c4355854f0f4a57520c1c599026e2b020c0c183063a060441e8d59289207649ff83f70e9a20f435884a30746368460a95370c6a59720ecc2590317257c0bc4181830606049ff83f71c7212140ec831d03160eb46068c150c6a1c5c20d84a10932070408041d9ad2a202418e86b105d23c9c35f847912922fb447b914d095a2eec20d921283171ac460283b31b2506060c1848512be0c7435880890946084c35b815702f207640c0903b098a1284190838f16760994376871708360cca0c0c2130d4e2024add84a104824264ad4904b1d1a083c1ec818b0301076635b963f0669055e10986ab2186153c1db815712e5060e0ec8183107a4ffc7238ce5182a04041a981c12ab1060e0ec818327fe409452088f1111a0ba415582e3075a2f2c3878e4704b90aae1749025090a128c13a8f290131060e0ec93ff204a290447a8917090a060c1dd859904ba044c2ca853b211a336c3208cce84bb30548468ce483074ffc251821304ea20240c180991d3a19fc35886330642044c60a425984b22e820ecc95f04b904feadd8577294d03c62cc838d2a321adc27f81d90b2a04fc2fa8669094203c4a5c80e12af10976155883d04ba35640bc42ab89460bdc09b82ab17210bde81284a3090a0edc1dd82f7013240ec93942f789460edc10986ab0a9e1a348128a4111de231424282f687771a543488c0c85ef084c12c897322560e348e6862502063ec4a5482f70ef90ede2a786ab042656ec271899f14621e2c25081e513110ece31a8320872f1adc6c486671fe10d4e1788548865b20f434a8eaa86431a544f542f78f46465215ac6470d81032610984a10202393c89580c912e50ac6243817e85430e4c140947703464f9a064c0c921f909fe7f48e8503c23d42139cf4d1e7a076c733414980aa13a20a2cec120d20ac481640e3984e0ecc61d407f8b362ebc13f814903a20edc0718b5108a209cc1e08353289201fcadc8fab05420ad46cc81451f8e3b941cb832c856b11a417b82b4854305240e883b707820d4ca24807f2b721e341dd8321056a3da423382a107a50f060e486fc872f157ca9d40e380fe0d4c07182e7ab720de4132882d105239148b28685100654a441c88370e7201c2071c14900fe0d4c1db938b28921e3407183bb017e01ec0e881c90781038e03f837906a609941db814903a21e343ce83bb01c60724150828b0b720f643788467072e100c7a1959705cd038e0a480e307830f046cf40e380fe1e340a481d101c50f060e886631ede18e42a043bb833201fc1db814903a2038c5a543b786a60f0403f428f8d0a0a3c6dc43af8d36) (q (ReplayFast.packedGroup 6 0x6740d18b78817f006409d80650c020b9c1a48159072a126c011838d071210dc05f86a72b7620241358dd507aa0aeca958411012e0a241ad8a11052e3a3a05fc6b10c0240ec05f81a70d7a24fc4a4888d11ee06046108c4d130e2ea2011c49b072a180435b84c51bf21a9cadd8e8f0ede52c417f8f1b0036008c0e3823b05120d6c50e83ff052d08ee7b383950002104c3cc860b086e4bac7d7415985ce006435b80650c0207240ac8b4d02f218f46f28f6f0b56199a0acc60103921adc1c684c51ece56ec3ba8de5167e2ad41a98b3082770194173801904221abc1a3813b266e501c403880302b2126c747929b0ede089c15483cf0731056630086b72892198c81d81c91ede06740ac4185804a0e8a0acc1a31ace20f45b9413b80320194300813b05ce0d1c2468211030a0e249ba903b06663a3c21b81592a5649940cc880f0cda0c420acc437072a0aec148829307aa0f4c0ac823a866718049ba903b091a437c09b874d0d621af41888949034623dc5b986ef16ad061600c80650c020b9c1a386b706660614262433380320194173860103921adc9ba903b0cc60d2c7be81a316e62dd41998b5686971234a0d9126868f1ac4300813b06920d1c81d81a721be04da1a4cc6f107a31521a3d6b12b76529c09b8775019e2d144688b3e834f2d1459f8b47090a0d2a09dc6b7071a4dd4262406582762e2403281a72a7e079c5ce4065803204ec0d3834700ca0c741be84952199019625183490ab201945ce4349863a4e2c2cd817917190d1e17380190276069c1a38b890ab2128c0328b9b16b6180c27c8b38868f04ec0d380091b2d0c9e3018af685ab25d45e541a782762e240d342759b4219046c641bb8d66506c91841a78276069c2cc8006834f0d24044813e827704ec04c85a7015905566c986411b0904ee09080ac817f1a543488bac815b0b9c00c80ad02aa512486a81a718de123409d8d831b42359c0dd8c150b360e8c03d82170eea007c67295b90f1a1bc405f83f4842f0b542c841bb8d664ffc0038ba12d5a190c0cd842502b646b209dc1a718de1acc10690d5011233941c682f1037637ec107813b204a359c9188109131e00c2107c6b31636192c5fb41bb834e02246728c6f0d5e501c10781bb0275083ea0386af0112339458d81bb92ea0e8c3c5807b014d069ea24883d18aa069c1a38bf90b360e8c3018ccb00f656e42028833102a0a2c37880b8834f35dc3488089163a332c084816b2d92284cac58bf9019e4f4207dc47f0ef203640d340ad815a369417380fb003206ec10780ad1afa0d7c60840ad841e006417380fb037602b410b83270b36001c13a8da10c821f2a193c48d0d660c8460a421785ce166c10b835f000e09d42d0853a842f001c13a9625091a1acc190919d0d7a11dc4a488f7095a106c2d09627181a30145e58bfd076213445f6842317760de47d640ad9b060b9c107801901f606ec2cd800704ea02b42d095ee815b0b9c5fc800704ea13cc35986bd127e22342d08d772bc235c46b483b1015a0c9c2688d4d042e1d943188c8c841f0064634801905ce03ec0dd820f06920d7413a8c630c8215ca1aec485176611e4294420f803231520ddc20f0376437c8eb81371739083e1ae83470d664ffc1078361026e2e345ad869309ed0d869ff96b1207612343598d9d0d22441c23b8cde841f4ffc1078b8086bb0d1c63441bba3ae06ea1a4c59b000d0d1e9ff81bba1be001a0c0c4852c0503ee00c82e703020264044838d01f609d40dd848d0d6602241a3964f0af62c721a3c6b324621b9c84886950d2213cc47786ef178906ee0448ae3037603f4771822f8eb6317a0ddcae318aa06ec61184b3175903ee00c82e70302026407d822f02f6022413a8227019e540424686b301121adc509962b0d7e24fc4a1891110ae15ec58d8af3162a1de42a685a8845f026413a817b0d5a08bc067848d0d66022450983470af61a44593434784ea4b4c0bd86ad045e115c2468b170d2218ac2a7810327f6070430640fb80320b9c0c08099068e0d22028c05101f6031c375434982f6089c0678c6f0112315461585f718bd0d1e00c82e703020264044827518c631540ddc1bb066f19042ca8c5683771b044a485071855060604c8089071a06ec0c08347066e0eec1a443479bf237c219bc1bb0d6e0264044833683030264044838d26ea435c067834703761adc5098180869306ec35b86e703031e940c043478d6e026404481bb26ea0cde1c69609030306047d842fd8c6a0bde0d1900685cf01a467740cd8d66507a034c069171203320b7c495051e123c1ca844313e22614a95881b05220aec94a83d502de056617e80be819b03340ac81211a2e18d4a248d1282b3033400c8159186a51246828d171a26121c06e8cf90483068c9368a6682b30484066c06900320cd40668c3502b2345c31d86351a0e344c9b396951a1e090467c4159803230d403493ff0d660cd4682848702b10b0608b930084831a4c12041a988720e54108817b044e3a3c1e995d7018a0e72066c019019a30d20acc32117ad033603482750d660cd41d882f72c6a0334319815927fe34146898cf91a1e2f5c2438641251a11e46839185127e02bc0cc888d13f2291420d958682b3347419a80891a0a2bfc687870f195d0336034827507620bdc0ac93ff0d6658d419a86bd1292) (ReplayFast.packedGroup 6 0x6e612d82c9021a166405581b92d9e30aa0dcd6cf0d2a034ca05908b22da22444468483083621c449f8c6f283e044c35881350c66026404382070372312a164c25b2d9e02ac0868ae284b702ac086825b01fa0d2c182822f1ded096e08680cd01ee1acc243825b177e11d425588f5122e0b2212dc6ef11ea245c36082d30132138412d42d38b2a0b4a1a5c10d15a90d1e0558ae2821b169c1a783470d6604342cd835b069633021adc6b3001a35c21a7c10d17f10d2eb0c928c868f02ac0868c548667166c602410d821a166cb6783058d6603341828bc3177e0b1c94643058d661bbc47a8917251a301217fc0ab18bd0b5e0558c2a858f11d42438f0e844702ac62a4171844654340b8423b819a32d20d8c41d0475049623a9668823f121c4a488f72a8904362cd80f701560b1c61540f7976602ae723810d04562ebc066810d03620ccc89580fd04261adc35385830a12049408f80f70b66161c26e80ab060a016410482d705fd0cce0d88baf0d6e043432e85b285ff13742fd936300b1099e891947a836304341098df1021a03344b9954b2952084c352921d0b7656bc25081b12b46560cb008e9884830d3c35f420f8c762c7a086c95f021a083c12092c71aed09065d7810d164e0d1c6068cdb0d62507a107c243021a2ebc5938cdb181a1a548468d12821b2ebc13392c72256040c120810d04822ebc895810308f2090c00c95ed111a23c41078a412d9232ba107c20f15fd090613392c717f22f2c1218019175e2b5417f8e47182a1b04387824085ff11d449f8949111a23dc1994267975e033413382ff068e1ac431a86a9284624fc44695ed19690d1e041809885ff020c5fc8267175e033425180990d6218d4354893f111a0bfcaf6942319690bfe5d784a301321aa44a488f7127e223413382ff003211d4199ca4102ad0bfe5d784a301321aa44a488f7066612b4a7c82fe86672ebc25180990d52252447b80cd177e551424194f917b1099e5d78b2b0d5224fc44680cd04cd0c0ea0e95ec85ff10745f642eda842088a149c2150b764872066d4490199083e2fc8af6819b06249ff83bb074243ac0328601019a06249ff829105da01a435886bd129223dc10785f917f1083e066818927fe2f2a066c3a121d601943008019019a581c8b5894911ee01a417f85f905da3152066c3a121d601a406680650c02083c149863505da5374981859b1b250bb65c4818885270e840c482930872083c34a90eb00ca45ac49f888d2c96056c9d68803072a541c30080cd00d2123418881992822040c24d952b082604f414e85550b4242ac2c94293841e0e84875806500d206241498635171235746bb9477212617e2149c20f074243ac034848d019a1a54032860103121adc8b58311127e25240cc81a3111a23dc9e7964b0bf2056c149859b1a8d0a4e22182ec841f0e840c490eb00ca18041358069091a1ac45c48321199505be307949c827f0c440d18b12819b04fc06e80cc827f08641d090eb00ca1ac4300801900d205bcb03916b127e252444688f7027e508c2fc8302827f0e8487580650d6200640348c29027e3084242832c82df0e8487580650c0201a4149816f071a5b3c35b86950432537410795571f62180c3308595162905be1d090eb00d212340c480cd0d2a019430086b702de00240cc90830622284c92e4293874243ac034869500ca1804135955715ed05be21c89f102de0e2a066c219074243ac03286b10c02006403480cd2c0e45ac49f888d05fe0a4ca11830395b60024b0f42ff874243ac00c8c2a819b1a5424682ff0606033458943038d2a180435b81a30622033492e42ff891a180413595570622068c57842938d2a312c1498ae285a718ec5fe42c98d7e1a545e542c798de1c4c62f42bba83e2c72154c6912cd10a5e34a919c8527120c845429184b23042135ccdf0c6a336a120c53b0b2a301211dc1a30b8d08d6a3b8c8881d303a459042218fbe20a204bc6b1012d073609b8b84838f1b5c36c82c8834f507c59e4189874243ac011413182620e9a0c2c6950d262cda0c0d5e5127d056637f8b90812b0da417994608047019417380190046025424a8b4d289213e424696c10c0240ec5a68b7907760bda09dc47f0f99025e9468b90812b008c4e1801900ca18040e48023012a067431e86b728921f3a04ac0090469008e03282e70032008c04a8097090a18045a680dd28922de481d8241172d025e5c28095804616640f34023812a02fc00c82e700ca008c04a8097170a04465a696cf1679025e04b80bf8ebe2e1204bd375169a025c1088b970c0240ec24686910d520c444a48199034623dc256841b16f20e5424d95290581025e35786010d6e12f45bf86910d5216d4aab893f211e2af448e8b7d0222056c2d085d109a22dea04ac023012a38e40bc4095812a38e40c24095a11e04da011c0190276019430082e7017e12340ac83950936008c1c68389025a10dc04a86a72b76202413582211baa0f5415d952b0822025c09e82890ede28447474095886e126c1ca86010d6e40ec3318e071d1e060404a81990992442ca83929505a60aec208880f027a299c3b8876f1fd62e5204ac4371f860a947b7818905760b141638f8f1d023f9c01a83030129060621b8601033a3dbc264910b039a0b4494a402380460566a24860103921adc81d86631ede))))) (q (q (q (ReplayFast.packedGroup 6 0x3052015c00d00561acc34886bf127e223437390eb02ad00ae00680cd015600ac0298bb30b2a43ac62f81711869014e61f86b3283e2f92006c05109f201f4029805115aa1acc00680091649014e03e8346805702ac01580bd00a2021406680530d22315c69686e71a0e434464982551f2d00ae05e864100a20214348807d280a435c0ad80cf005603c4359816b0d72250c438941701a24f04a9f95d318f503c6042940502b6435c067802b01560cec07840bd80fa2c7c028808500fa501486b815b019e00ac068953f1649021605580cd010a190462b810d1a59021603e80bd019a02ac04286910f262ff2042c691159e2b74581847f010902f6348807d01e254fc0aa80bd0f2603f413381bd180902f6a9f80ab019a02f423d811f02722b520aad53f07d904e6348808582ca021208fcac31d222b7c0b2802a81e3014403e80d0817b02f456440d180121e1205ecad7017a2c12065cac90dce2e9a03ec05109f201f407886b300a2034408f843d088e00249b9800d0195047e9e9805081a3303403ec0d101e201f432085a1021b1a44359830317f903de35996592bd903c60558c6300a203dc06880ab27a611ec20d843d088e312c2b1835681a303340558c3f0d662f94006859b1a69021635981810d7901f6028838500a201f406680850d6613e424a93d321aa0af40048955088e4dccaae95810d1e1e8c050810d017a03c45dc8d6701a22f52078c77901e1043620d80fa8197354464a80cb1a1103ee23d8d57180a32646c9839304aa503a050c0a105cd032e140843a814335145f286031a69021603e80ab0196437ca0290d702b6033c04280a118bd032e02880ab00124dcc62f8bb318de03ec61a407d80a213e403e40bd8d661a4c418407d819a014403e8693021a02f403e962f00a2033424a93d3087a111c9b9955d2b02032a086c07d0156033461f8c690d621a4c5d982ed18c501f603e80eb89f2014203ec051019a0eec03e86b3017a4f4c21e84472aba1af47cb893d04aa424411a8c9c81972fb45dd80d117ad02f63598d3f0d7a24f484893d328ee10f4690407d80a202ac0668c5f187e1aac24a93d3105610f422393c926e6312c60e85632b0230d4140900c80a302f403e869301961b9c02880e5a1d63412065c051163a01f402885a1019635a203ec05100fa35c2065c051021a08aca0290d702b6033c0158d76817b02ac62a805180fa014466b80bd0d661a4c06582c70d7d036e726877e8197014411d40bd85ae014605e868900a102f605e80510d2611dc08680ab0d5e2b8c06b80cb11e223d448889170d7e19d49fb8566819743ac17140bd80a21a4c051810d280a435c07580cf02b608ac028807d01560214050cc630056315a042d40521ae0394050943b01b61c6c0b6822b09da195c0b385af08c6140c2a5813901960b2c042402b8d26134432080bd127e1ae433a8673005502f6488891d26810146075807d021a02f408f817d27360144113411f83ee01f43a680a2817b07dc08680eb00fa08aca02943b21ae036c072871b0142169c27684870d6611dc08f82070836513447788f52122245c11c81030d8205540b38503010a152c40c82cb0179047e319811e83ef01f417f41ab8d624a32075c10d045606ac34480ea836b18d46d041ab81d601f46cb807d022a047e3a684772339045631a8d9281d702ac63480ab021a01f462f96070e761ac435e894911ee02ac06686af00a603ac61f877f0bf22b8c61a8c4b0e1e045463740eb8bf2501486b80e5187e0a8c3bf8c35183a312c1b793fc80fb047c075807d021a14d413b86c0823f03ac03e8595035503ae07581b500fa043408f893d21221acc91885350ade07dc4e78d0483ef1acc49e90911a0a35343e2848b21c656620dac0eb0b360264358893d212201f4086811f246206d417c8d04836b026449e90910d6248c44a188711a0a0844356921d24521f14337801d21ae293431041ab84ba1b0208fc0ab00fa3152075c22300fb043403e811f01d606d40fb86b30b36033465a8475130206aa0fbc4870d6624f44a4909111ee48c4255847505f20b9a0dac07d05ad047e03e810d015603ac0da8c2b0d6608ec23a848726be23bc84886c30472066408186c10c66047c13541b58d5a084449e8949212223dc61586b3090e486c11c810326be153c90e847505ce1f149148ae50fe618848fb81f68227153c2a240eb80fa166c57b407d8b36043423b81130d6601f4377898111ea245c07581ab842237c404c86c10c760be42ca8d0681d7044c35984870dde23bc848823902061b0c0cc88f5122e166c08686c10c6603ac04c811f8d5a15bc317828906d903ae31a863b0b2a361a03ec10d042206ac6f881ab0226166c08680cd023e02640be86c10c66083c3778b0b00fa52bc07588f10016089c3fc88bb119a2c4c0678457036a081420d843f0772095457541ab8226166c08f85010d66446c59341138b36043405580cd187e11dc10881ab2a7e318c6f882f901320b8c47a8c6f0b2a245c12d8112835711dc10886ad2a7e171463783370d821c5c4a4841d085223dc6258c1d05c6273c0d542bb9be2026212dc63b18ad06ae0d5866e845f099c77b42238b362c720dcc6930dcd04360dc8ccb045e06e408682230d660aea111c1b9044508be5fc81b9821a096c16481b92d9e02ac11780fd1ded) (ReplayFast.packedGroup 6 0x33e468781191a2503ee07d8cdb197e13d4af640fb84aa0bc40b380fa82b32f5c5e5828517d903460508cde813b0284608406988f6095421683bc804b166c2d38069107a02840b98069107a169c01280d1182a02846d2942706920e8c349807b02b21a9c2db95fb08160fc404e809e82b31acc6d095ed111a24fc2d082750d7501a603480a102b105ce0928d4482b3049469340698b36169c01280d1014235f4a1383490d660e8c1d090d51b0601a45fc90eb00f634143018ccb08c20fc46bb80f7036606647318d68824b43ac0324017802e095422f8166823311ec12a817c817f1a540de40a1a1d6028401180bf024a061c09280bf01420564300811902e605d434a818b030218f4b2b819d03ba32020c0c125017e02840ac860102e6008c35b818106fa050408783d1207606443318b9708e206120c0c18100122e420c5c0eb169905660508023017e04940ac818781d62dc20acc0a1017e0494300811902ea1a540c381591896595c67c4187969a2de47808341172d05d659e80eb801203aa0acc69502b1028605f9359017e12549ed936b0b4e0494ac08baf02ea0b9c6908c3f190a068c14093d3242a3d941be81f32aba32d437a80a10b561d920bac0bf26d604949e9921508360df40c38cf917ae32bc640839304aa05d41a08d12830f02fc092936b175e12549ed921506fa55749e9841b2b02061c0c581ab03ce32fc30180091aad079e1c984d5274906ae60e8c4b0ac6093a0c5cbbb176605e45f64187817e4d642d380bf1e6a12549b595811a3a12549ed85a71a8a21d424a93db26d6169caae81871ace05e46514187983630a41428c48817f04940c58187107a2fe401185a70d6202fc14f96c31a4d061e0c585a7024a061c60a8695004602fc68e8d45090a0f2a0acc63d02b1062e0d5883d0b4e049460a81e71ace05040c58d4503ee043c6d041f78d2a1ac431a96d083cf169c0d5883d175e31bc0928c1508f23474a3b889921222234477908106ce056c65181e71b4251240058d4483cf51dc44d885503463c0472a8d45101e11141f78832839b18d451041ab8b4e04946828bf9175e0d240d58d4d0282062c693810f0d2a1ac430081bd9aee5374b6841ab824a180424481a317f21a5480385a104b9062e21c83950b7e201ca8841878b4e360a0bcc41f02f1061659e8a21172d060659e8b5d16ce2d4c12a82f102cd05f61c9841f04d105e624682a082cb06245b886b70cc640ec0c88b9702ca3d320acc19f030d049627c90df024a169c01241258b4e045e86f80d1a7161062012c3a3004a02fa051c59b012f00ac00380f1173a028c015811701e2025c49e909128ee2de2051c02b000e03c45ce80f10056028c27c8097127e22340ac802b0146001c1be810f01a1028e01581cd02f2045c243802b03121acc00380f1024a2db45b78693251a028c315893d16aa040c848835928ee2da2092c02b01e22e443498125022d05e6015818901e22dc4078802b172211d40bc81170d6603c40158693174203145b341798056001c2d78396822f00ac5d7811682d32d8459c8b9b172605c45ad411781e22d3206dc02300322d02015c5a1005502b60d58c5e812b126c21c82c0805700ac04a800d015a169c6c6835f10ea35a2056c02b175e315a015c00d276600aa034c48b090e3532015c00d10ea025434a800d0b4e00ac06d83a1015a01a431d848d062206640d18169022e353206dc02b0d66025434a800d01b63414693848d03661afc6bb893d212208dc0cc810f1a9a51dc6be91c510320fc206dc0950056169c06d835f1a89036e04a847900561acc2d3869502f218ec320817d03020d7c06d8d668303043c0628da082fb344c68b89d50d7e1b7c67c4179805602540b4c479052d00ae2d38095001a05e41d080ad005605a43588c55035a0c820bcc58f0b4e025434a820b001a11e45d78c6f186a30fc0d680c50956295433a86770d6223bc478815b02ca31a4446891102f2318c328859b0da2312c62f80cf0726238417784d9099e44649da856082f342a463489d518c505a631d8065187d02562d3800d10ea00349c58bf9182a02540b481790b360ba20bcc6b308ea00349d980c517ad05a65d78bb2812b025460a41178872126c08b9300812b02545f2410f8d4e0d5204ac10f0d660ccc946894911ee025417384ad08361a4c0628459090e24f4848823703322314006806528ee2fb41ca8117061502565f280950019045e0fe80b9022d043e006802b176502561b4849f012a54740b4810f0f3a09c46fc90ae822b04546cb417588fa503a0b3c47f04dd055e0e8818a829f07440a740e78d4a0a4a04ac0e7012905560758184809b0744026413983a2079a09bc21504f9047e1738cea821b07440c440238742008a032c3a100c901a61d0806881e3074409b40258ab20092075c1d102f1034635b8700818b20f40ba40bd88da1b52055c53709b5027e2d68832810b084c1f9407d8a6e287a028c83d1e4d00fe01f82608057027c00c400d80a20d040068cdb01d60034015823b0d66014403e95ed111a24fc15e928d0d56335a03ec00d1795014e23e8138805702ac615800d80a213e4055802b18c60034359941f181900ae03e80510056014c108940521ae5aec99b9359018a17c2029c02b2a7e01f407e822e8057014427c800d015600ac63786b3283e)) (q (ReplayFast.packedGroup 6 0x349a074c6930d2234ba06ec15d006200940748089069a4e0471c80990d1e1a9c9fa82e701ba04540b540dd806203a49c093f505ce1234353868f004a05740448099029e583406e82f702d103a6875803105ce03a40ab953f00ca008c07b817b0251055e01882e701d2055c4ba953f006234d2074c03105ce0574012814f01ba0194011816928ee226445d80e902f6501c1138775019e2c74012940315ed03a601882e7091a053ca9f80dd00ca009409094492c1a05a493680e882d3009458940bd817a0baa08ac25914be04520aec49502ba4f6c0c4415d82ba00c461f835100310576875814f0d6600c401282e702ba38e418e8d350d2605ac31e81d916e208ac1c18be482bb053c01882e7243622644468157285a13e45f24159a1d60b9a074d47703462264533888d01d1055e0188cb4829f00c40128b0a829b00c40a3d52f0031046618a95ec82271cdc20a40c3acd655ec1bf80c2820f107403440bf8d6202fa080c88b111a424449f921b2c0e1aea07bc0f705aa301207bc16f14be335a068c2f1119502fe31a81308143122c0d1866d200d00c6018802501420414068895f022e1a5405f831d2256040c07b883d12ee332a07bc0d1004a00c4050895f017e026486a8105022e0c7408087a319ca359c07b90eb1a3902fe87586b10c0200c4050810501a2257c08b8107107a02fc35385dd04da332a083c6b100620284068895f022e1a5408281071c7217741d186a7038a06d4b2e410780620284068895f022e04043d1810519ca50b444588c51a3a360c17884852531034687580310142041c99b94070e221abc1088349020a0e84012811901320c7486a80d1107a34140898cca81a3360c68e8d6708ea0342089c97502260e8a09ccd1d142605ac06793f90369046601880a1020e0d240828119107a1c1c6824119814200c408386af0692360c00583551acd041e87580310142045c34a8025069204140838099063a43541c68dfb023220f4682927d199504661068d831ace34740a88ce4822f305441e8bf8820f04140838e3907460714445909124360cd2083c105020e20f4665816f1a09041e0828d1d02de3392082c025034902860508351014200240ab8341074205740188025020a041c18e808316ba001c59e8b61171a2e6c0b88b92820f02840048e4f02021ce4109849500621804ac194c3103e1fb43fa882908e61e8418b9214820b0284004815706820e840ae8031004a42a486a8b3d2076041418e81691b2d041635883a7127e34445cb40f789120e4c23e820b285a034c178888b1122232c46288bf0cfa20844119195067a0c240818105020e0924141823f03e206640a640a181ee4e5407b938f022e125407b802522f20c743588e3902322b8c5d98c4b183a0e4c20f8c3518be122414081c511162234469893f01420fa430483a68233045c24a80f7004a45e4ac080312c0a38e418e86b101120a3c08c813912aa1efc41b881f0fda1fd4414847306360c5c8a24119804a2bfc589817915d5045e07b938f004a03dc18e86b11c72022408b8ae31766317c0e2888d127e0e9c0879606822f03dc012831d1c72022408b82e90282043c3ce88290ff2051c1488118828f1ac40e68d130706364a09ccbbb19020e0c64c411982d62f5a08bc02501ee0c7456a8141021e1e745938119105103de87580f7022e13e45d9411781ee04e427c802517ae284c15e86ab04cd03de87581390062051c15e86810d4e1aac07b8c2b18de30d4631817118bd03de34a8219004a1acc08b82670da2222c4469091127e486c1d38cf91a2618cc24581b301ee0f7c68341478062009490a91870715045e10c81170bfe15a208bc6b3022e343c0e2888d127e06bc1d34139804a04e427c8ad4827300c401282bd21d61aac57f8b25064e2cba018cd7f0061045e9189157022d046e0038b48822f11f471b816f2bda3342018ce47107e00c40128b1d00620394a9f8031004a045c04c811b036e167c6b58c552bde05aa08bd53f0272468c01883a10c021ac407d8c5524622e1444c888d022e1cf4af04129844e033c50941178c0253746b5816a8063391c0188025022e20fc58941198ff2073208bc02500622b8c243841d2346203ca9f947f164a026418e845315ee134c56a40319c8e00943bd90eb2346120424d880f2a7e00c467c8c351a1e1074a3f8099063a114c65784d317ad00c63bd953f093612048d18475004a045c04c831d08a6046407e8267083a37046e2803102a230aa08bd53f0742180407d8119083a002c08b8c5f18561dd42699407176504666258cbf12ea355a08bc41d001601a462f8c2b11e2035c09440fbad721e5c3f6850d103d034620e80308143107c292409d88ea10a4b5b406988ea564a012c0a1004a027403484f901a24dac0c34069804a452403440d180d2009405080d1013a2dc4075c4f901d5027603283730139034601284950b4e01a49ed9605242a4dcc9ac9581190a00941be955d028e1bd204ed37100c901a601293d30742028407d844f00d2435464e4069804a435427c809d022e053ca1e815f1c721aac44780d11056233c3fc8068822f02845ce40fb8b4e045c07d8bbb004a4dcc90a82bd06fa1aac6408c9918ee180c65140fb804a485401283a106fa557425885a7022e10f49b9841b057a560435386ab106e203c0ac80fb195e) (q (ReplayFast.packedGroup 6 0x496c17d81be806f00940788009127a424450682af1a9900be1d0800703a2009407882110d560402003c025014600940268053000e00345ae8ac104da2cf2003c04d005e0204029802f009a0024012800701321ac401b800d16ba069c5604037801202f423a800701320ba43538025012e24fc4a4888d11ee1dfc05f8a41095a0e8420d8429006e54dc6ab8d0f010a326205fc0250012001c04c8097129223dc3bf80f4817b001c04c86b105d200945fc8b1d048235c2017c04d074200240128053077602f40178051001a2d745608b3d22da25cc05f81c306890146355831d21864e043fc80511b4230540da8a2080a30c74358847507760e840128051090a120c35f893f1292223447b84ad083610a401b95ed1a26357464d808586ca0212017c00900a602f40268025000e00bc00680bf82ca2cf2017c009000e02640178e470d62368460a81b5023100be004800701321ac423a83bb004a025c062893f1292223447b877f005e12b420d8429006e57b4a9b8d92806f2f5c5f68037177502f60128b8517f235dc00695ed063a223412b405392be01360128053009a02f405f80ef0d4e00949c090c3133e200407b8c152d9e31ba07bc31d0d6211d401280f70d2a2ecc0d8810f17d903de23a802500a21afcb348483035a252462581cf11ee45fc2568429183902fe05e804d00a61a9c004800702360ba404c9381012e24fc44680bf1b363054a9b8b2e817f0ba400480070132025c49f888d0d6211d401280bf01ee5b3c19f40bd809a014c0048025170a2fe462a800d0d2a1acc18e80bd0d7d0136029802501ce11d4026908f001a2d3456086b313020be45b3404d80a6039c23a8009004a001c08d8099069a1ac40268c6f0362045a026c05301ce046c004800701321ac41c08475004a01343498c5f0362043c6ab404d8012001c04c86b108ea009404b9669018a01444a48c35090623dc62584ad083610a40268c1c81ef002400380990d6211d40128ae3036203d60878b1281cf00240128b8518aa0034359831d070e35c494680bd927a4244a3b810f1a99014e004802501ce014c05e808901df003408840bd8012039c0298475077602f4355802501321ac40778b3d017e00349c08c1481df00940b2800d21861fe40e696cf18c5014e0128b8501ee014a073c0bd0742039c23a8025211e00345a682a9172d039e0048025163a31546bb81050d2203d437c40bd8012001c05e805308ea43ac0d68009000e0264358874d004a3c9a05fc0bf1765014e0128bf918aa35dca6e8052817b002400380990e9a02f404d811b069a2e845978c6f036a045409c40bd8012001c04c86b10e9a0e8401287c7012e24f44a4909111ee026c3bf80e70236084488b92290f8a03bc05e8c4b0206526a08dc025001a2d745a68689172103be914881710361f1410883c9222e04dc0fe917f0f0604f405e81270e3203bc3d740e788ea0b8a04dc009000e00945c28d71163a3154a6e800d03720454682408585e6547c2508213225604dc89881230235020604490c31002267c250821301ce447c37b8085053a026c0cb808115c9046e378882f04f6576a08bc10f1acd00de01b804c822b084488b802524521f1405e81030326435a082c6af042200940068101a65650140a9921c800f009400380f781120032075c59b01e1037666d8c0d22da2c9a064cbf9287a22342ca893f056a35a205fc48700a102866b881b918a900268758008812f1ac401286be809b45fc14682788013009405080eb009a0b9c00c809700124e540464097809a0b9c00c80250012025c011815516821b9c55c4097809a00641738009011a0c740448025057a1a3c3538097019630fc01281d922d624f4848921b1615025e24a883712aa1efc1478443042e148c18b89f0811b0094066800d16aa2db45a089751571013624a828f004a0e8404b804d004a0282026c4f9009a009415e868f15aa2f5c3738bb2809b00940468009009902361d08495051e0094046809792aa002472780970e724f4c90a897322560324200840701124444239834310510236012808d0143002404b408d8d2a0094004808d01420c7400640a1804a001c08d8b2b0dce2d82046c6b1001211f434a8025057a1a9c050808d0d7e24fc44695ed15c238dc62c40a18d621a540128aff0482343a046c695004a1b9c8c48053164d019601280a280631b9c012c025011a0574018834921d60062012d0eb01420094018808d029a2b8c17380bf2a7e0484a24806518be1cecb0386b10d76040449f953711762ecc1a6940718561dd452140bf806202340a68c3e814305740a68c55011b03740ae803101ee51240128189011a0e8c34980a1107a121c6d080bf022e06a408a8d6719ca0bf418e40bf81ba0574082803101aa02fa08ac0dd02ba00c41d18105060225d49dc93ed05cd02860ae80dd006203dca24808d07461a4c0828025014204a404494dd02d60562050c03112ea0562046c0dd02ba041401880f7031238e4046883d0142045c0bd8227019e02fe5098158814303740ae8ce5006203dca248da1020a02fc092408d81ba057401880f70d5620ac40188850eea071c71c9449004a04140c486b30252045408b817b044e033c50982e705660a640e7809929ba023440780a11a9904a60ae8cca822b04c41a98d050566537207bcd45107a) (ReplayFast.packedGroup 6 0x41c15f862882fb01340be837500610606040825500c505f60be804c806f0dcc1ba803682fb0dcc012417382be0f940b9417b826a421410d409b9e8e39ecaee95e880871abc021882d0d16113a021c6af105a1e1c4158711013654fc108802121ae010c1e14179808a089a0bacfc71d0a077c7a841738726057c6fb4165806e20fc032816482e3058c0b7c07f0049033e018807f019d05b62bf868c828f172c13188a7125a051a003c007181101fe003807e801f001c007416b800e327a0b4c007219d05960038a0282c7001c122415d800e536a0acc0072995055e0038afc82ab001c58c414f800e36620a6c0071645051e0038648827f001c67a413d800e2faa09cc0071a3d04de0038d548263001c6a54129800e3642093c007188d04960038c3a8247001c6284121800e35ba08dc007196504660038d32822f001c5844115800e34e2088c0071a49043e0038b9e821b001c65e4105800e309a080c00719a903de0038cc681eb001c64140f1800e31fa077c00718e903b60038c1881d7001c64340e9800e322a073c00717e9038e0038c0281c3001c5f140df800e2b4a06ec007176d036e0038c96819f001c57440cd800e3432065c00717a503260038d00818f001c6d340c5884a066c24381090465030e74481d31ea902fe35190ad003102f62cb8846817311e49209594815b01dc28540a3800e304a000c881073e0002050c0070b4a01fa04dc0070b4601fa021d6bb20a6031c02140978aea4cc204ac007198e57e46924093800e038a046c0072a6902260038d8a810f001c6504085800e3592040c00719c5014e06b87790619008e0038c6c804343ac010808127d633bc04080230b4602049d493e504564fac381402381024fac029908f069a008a029c95f0102008404280870102008487c80cf27d630fc2428052810f4fac693408581024fac0108b0a810300840318065800e09145964063800e350a016c0070059014e08486b526a9014624294bf293901360038d1a806f0094018c007012500b612f8cbc8057001c6cf4025800e2cb2011d40502da50ec99b86af04561b1c4a393cd272612ea010c3a1003308ac99b94070e221abc108942f264e2034116913d0b0220ca006c0071b01002606184430e59001e0068007004a0084066818900560224004856d00310026875802d000e0b9c00480250042033400680230062317c1a683ad176500c60128021019a0624015831d0372486c848893d0d5200bea248d928047001c1738009090a008c0128021031200ac5718025004203340c4802b01120c7435b94490d0e497409f4009801200b6a9f800c8013001c1738025004200240c4802b004a028458e4023907e0032010c021001a001c0a34021804a028c875800705ce0034010953f004a03c40464021863a1ac40068007004a0d342bc93810f2e143412390eb03b21a3c17386bd019624f48488021090a0c82010c00700122c0490d8c36801b43ac0328007003200340868c3f0d660034086802501e200b400382e7004600844c08477196900860068007021a2c2a006c025000e00bc06d800d063a1ac404482e7005a121400c803100421244847960706422eca010c031004a001c01780db001a0c7401682e7003200dc0268c6f004a003418e86b101121214004832d176606a4010404d804a02b2010c17b044e037c06795a71286252443888f7026a12b4043841b204e1b4c010826508ce415c40181c1052a207c41d4037800e00bc00c8ae28063001c0178019187d00be00382e7005a00bc0118030805f1acc01280cd001a2d544d38ab88047001c1738023006e1a5418e8025005e1244b278259037500de18e80251616486c848893d2b6e060a011c79f063a022400382e7005a121401280371a8a008c24881b52aae0c440cc88670172025201bd0c30f3e0c7404486b3090a001c01286e7161600bc0e3849110065834266832103462b2c05c81e4806300b4003803100320b9c04686b3090a009401b868702123ab420d82e9064a1d3201bc6930d2a1acc5b68b0501d22f7c08483bf26a900c6003801905ce023418e802d012e001c17384850d6624f48488019011a0c7411b819928ee52744a488f7004a12b4255841b08f200c401180371596126c980809503fa02e201bc93d21220c74a3b949d03522c4a018c007161500b60038009004a00b401580231a4d00b60038009005a0434693402d800e00640048c55005a1a5400382e70062002458e402d805a00245fc80070012349c017c025211e0332016c00705ce0064004802d004a2ea456681b917dd00b6003801901ce001c00c809a800f00b401280eb000d00b6003802d005e002401b804d0856009407884ad11e22234a1e8c150f2a57ea026c007001200b401b842b004a03c438b8647095a23c4446943d0b2a2ff201bc025019203c2017c00703a200b41d0802503220eec017842b006e03740b18f54806f001c017842b08ea00b401280f1063a01444f796d3176500be016800703a200240128bf92b1603b2016c025000e03c400482112a7e00dc017802d009a15c4637402d804a001c078802f133e484401b842b0422002486b917501c200b438b86330c7a026473b80630aa20a2a026c999057500de012800701e200bc2b8802501e2267c0048b1d18aa435c0678a131a0a00dc15a86c11ad2)))) (q (q (ReplayFast.packedGroup 6 0x1a4773405189423d0c2ce858905561d72026c00d00aa1b3a01bc0371fa603347ee403781ae03847e7402da1561052015c47507cd0096351802127120f0a011c43729e1006623c956e802f1f4c41c400d801a3f747f380c91fa5002600481ff26f1003600680d101ba3f3a006cfdb01963f42004c0092152002421c843d005602bc00c8025083600b400680a30046121c25388f1111a54dc00b402b801210f421c807f004a006401b9431010e003403180a30046121c1589435005623c4446953709c2053a01bc009087210f403f8019005a00940f9841b0132021c0068063014625cc011848700a21ad4a1a804d11de23c4848888d293654dc081814f0a9e48a43e284170b2500260b780e70886002495880611f12110c00492b100c20214043803702fa52cc127406188860182073c1630895009e28e802681c71d2401340e18a3e009a06ec51b004d036e31f802681b318dc01340d78a32009a069c517004d034628a8026819b144c01340cb8a22009a064c50f004d029e2908026812314f4048406780ce069a032c065014d031e0e080c5a75205c2059c065105d01ae02a806b09d1027600e818c813701e404c409581420e3a049c645004d00060008eb28123003c32d808a811f0244013408d8fde20aa044c42b161500e61008038810705846bb406581e21a840324081955a446203ac02702963f62036c1a3158101a6268802680c300240c08086809f501c99b8711050e126c35087a12d324ee404f88330c2e560a021c4d308be04ea013c02709420a1c04440278086315c0448183004e01e46b440438b2e0222013c027163d00e60c4800e804f00e45fe90eb004d00e60218089017e00e40074043874a022201cc0391a0e0f140444039818a353a013c4a3025a086468381090349005e2ca814e801305bc01887c706fe5174003c007021e05bc0638061011a005c004816f02c60064013802d805a044423c80e0805b11d423e80e6804f0184063816f011a058c00b8019005a009c09b812101c60464241817f078e04a2013c16f00c202340b18019005a009c09c811101c254dc85f8184804f031c0b78061011a005c0b18019005a009c1b58169008600e405140438262064c09f888d11e2027201cc3931c6e222c44688d311e20614064926d07d500b60b480f501d6036c06e80e900d238da013c061018e05bc046816302d204b400b80190f2e00b41978755004e4afc99c844b207a40dc2af80cc805b05a43cb93b11c7600b4059832905360bd4619844b132500b60b48797257e013c18c92d7063e06542258f57206e40fc2e6802a804f112c77e401782c604b400b8087005a00640b48081007203f403a8043004e4ac49ad89011cb9010e07b810d02022f2c2418fa4805b058c00b802d025a045a016c0430975005e0b1802d01ea03bc06d801702fa13e407782f101b611ec075808301ba122407690131c6d00b60b18019005a05a4225806c8073046400b811a805b058c00c8075025a03f41ba817d2aba3b7c01c802d1dc100e60fc93d90072024a016c281005a04e2046c599018d020604680e708fa0442030c0c70b32031c6bf816f025a05943d982a5000e058c00c808f01fa01b403a8ef1022e0b7416782db05863bb476f8e5b1dc21c7c03080810a42147c7758ee728ce0882047d1a3023a03ea040c035236e1d3a03ac12d01b101b609680fd01b23b92003c16f013601d40638007069a257c08287f9266d001e04d8075018e058c003806d0102038408d8139084a120c269859902310206063806d0102049c09e810d01a6061ca9781588103031c036807f01022f2c2cc842b03a2058c07e811701ae3b946e28dc108920dc40654081818e01b4215821f010101b60e8816300fe04c407b80e7022211ec105811f01a6057c0b9821b012a222c4478371119e034403680fd0ff23a72003c1d102c601fc003813101ce044407f842102be0dec224808f01d1001e3cb8163000e03840928139084a120c05c823d0229001e0b1842b02460dac0ac821d11e2223446696b9270238e43fc86a70326001c153412383a242f207fc79702c604c409180e7022210841c980ff019212240a8825306520bbc42c806d0ff25ae20a8c393084211f42328bc902e503fe07f80b30242094c1d740cb82a2087c065414d80ce42840d34105820a048c093815d08ee50140b1815b03c6049208bc0fd1dc603663da80d90201026e6bf80c680eb031c6bf807f010a031c0cd81d121d601d404d815480eb15e411881630626072463291a30f6601ec313959b00e9026e0ab8065020e045a047c08f0135047e0af80d31e8a42c477140f18d4201fa06fc00f0b2e043a067c69f2439005e06f83010032005c08880e1279e134c23b889108be121c24288bf02ce049408f830f2a5e05aa00bc01901be0034051801709a6033c243848501da54bc07840df825a059206cc0d7029a036406f40d781ae034c07141a78e5248f20cbc161032d069658f8d8517fa272c6b441a3963a109458940d18262032407b8dc501a1066669a841d1aad064e0c9813c819b04840668b99026d065e23c9151148101a685f8068832754dc09b4191a05640bc3058f7a83173dcc74281d31ea10626139818903a607847b741899d02075c73640058dc600120c3c4790a5d061624183628307169404441078336) (ReplayFast.packedGroup 6 0x42aa038c11707d901264198db9044900b606a8b772ae9005e07d9062801343ac050802d0232048c03c8007002e056404c811d0012161400080490226038a004c01712e600b408e80090406044c9ee958d00ee566a016c079000e005c04a8159023e04dcac4812d00e220cc51b8533298600b2038c12d00f2001c04a8585021d01262a3873301ee1d82016d14f024201aa00bc1590162012421f802d0092001c0588103002e10fc101800d28be42940a84049802e01e404c80b1000e047c09181191512012404284170019012641985850001005e05880170b0a105c4194017823a02c40038079025a00940778017106620dc075846908d601ac1c682d10f7e045c3dc85810d1a023409680710b8638ec0f74017816203bc08e800700f207fc0fd812d014a02a402494c32b06453c035838d05a2005c09e8db9028a203441541458dc617041d4824c827b1ce440f85810b82462c335401787a60944233846f002d012605880ef025a126c51b88170092043e075806a809304740ff812d058a1ff4207839b0b860122077c0070202041441940eb822e05aa071ca890019032e2968156819303ac7418fe701a63f72048c0a10785022e23484b48103501402389ab2cca08fa00ed665016a08fc00e920a80fb10ac5f2406b9f5a3ecc0658fae80cf3ebc0648fb0807f06646b840299dce3ba40658eec802b371c00a402181420b7c05d40118bce048c415400580423a140028010802b047498c80550bd215d42b5807d0d1a1b6c0148153024e170a008cfdf01ae3fca002c02101de1c3400280111c16045c035827f001d0046002801102ba022a008c005004254fc08881491f6900163868e0b023a00440e88127025a0244a9f856b022200143464011a3c61c34705807d002a004408b80910116062c0ba81670262072c26483fb0b064262014c05521ce590a010c02102ae3a140708ff28043045c01f80211c1602842bf85870102016c01484e3027a025c423808b20d23c2c7af8f3b20f204bc2e58b268053382c02d91190b0e16148558431021e00a406780668103001c010816920b9019e80d8f3b20ee40cc83c8f5f00ce428c6ed403f8042382c75a8ec50e1a045c27284e902460044b3790888043382c0108eb5007e3b2c08b805b875615fc2f6403f80b6382c01f8ff9022e00e4afd84308073045c2bf922509c6211c01c403f8fce045c3a38e0b22323a4c04085c5024659c4014803f1cd2033e2bf85de81034464749805b1d8202843a38e0b012e139c42384e51cbe004473486d70b960ed401f8007054a038c0148b2f1b36351499a82270f69016e02d861d01024c640c5816e8103016c30a8e0b019d016e3a3811721563a7c7059119263210c474980291cd2048c2f385d70b1a3b2c3468e651bb6162c450814d1d9100867058fd500b6008408b84310246175c0b640218042187408b93190315016e7ea80211c16016c2bf811709c6211c13f405b9c1615fc08b84310bbe09fa010c0a70e8e05c4050805b215605148168587022e161479b800f223241b4010901724ea22bc45a9115006a2184219912f060203f4783405b814e05c47058081202e0adc02d81232cdd016e7058081202e025c7838587022e02f479b83ab1eb644bc02d906e82e3045c0b7c00f025a049c218416b8a7e2a220b4c7350221059e0918a1a8147028c7a741058e620442051cf4b01963d22013c0a3004e03840538fd081bb0374082906b01c2416a066cfe5019a032c06b8eb6819b3b1c066905e8157046c0554165823620b20b1c4c92281009e01380a28287050ca8540279fce009c7e940eb81d6029c06b8fda82931f843b2814905be018a0a4c7e10dae1d9416e82df0412045c0a4415d8246047a0acc1270271055e39a8007022105567bf83e107c63e0a028c11102020ae2018c0510061054693d8030804b00940184091812200c2027c04f0061026e04d8030819f033c01840bd817a00c205fc0bf0061053e2e7803082970e94018413fa75200c209ed679006102de05b803082774da40184139a6f200c209bd199006101e603c803082631934018412d8cb600c2094c6590061049e32a8030824b194c01841238d3a00c2090c65f0061047e3638030823b1b14018411b8d4200c208cc69f0061045e2cb8030822b27f408a95ab1ce504560f081db1e7d044e2ce803082231d94019875c80c7018c7408fdb019a3f42087d0890022499a018c03102dd004e0098011008a08a2018c00700610436047813482071d9421f803302050416053802720bd037606e8ec282070404089875c82031d9407fc0330ecd03ee7c0860920cd03de0198764800f168c00340d19eda3dc40658f6a800f1f1c41f80068193034c06880c91cf23ecc9348fac80a3509c8548051225500ce384870b0eae1d6401987090e1649ea031c063004e034c7e740f583ea1324970407f8b0a41c2019c07f006616ca02bc57f263a015a073c19f01cd03c61c88cb4805b105c01640ef9d0a3f540668fde81db3a247ec80cd1fc9005e00b883681d73a040688e7e81473a0c0518e808107020c5fc40e99f823efc0658fc481cf036c04781e8815f024c05740dd9d8e037475b40af80d23ac2051c0dd1cf9021e7618ec701a23af2031ce7f019239f2010c021078500de01b8062810b530c3b340639cfa3a0c0658e7e80c3)) (q (ReplayFast.packedGroup 6 0x36047800a80070cac0054001823601e400581170002000c00e800f00262fe45d98487001a2f9410e88f3022621c40478133021243ac5eb400d802600040068117023e512408980ab00563032009c00b001a045c00e800f0006004c00b888d117a07140bb40178016000c006801318aa035443684d701c9004e00583ad2a6e223447896d521d630d2006c0a1022e007400780010006301462f8d712daa23bc4789091111a5944aca80990276364a001c1170226000c03884c709420094033818f0192011402640038016045c08982430002003c0478003180a35c46878479002e2902001c00b0006044c08b800f011e0004121800d17f22f5c009801791e621c4a908132802751a42568a4120fe2eec03e902517da09944048016801b002c047869b01aa04d4436888d2a6e4c1ca248d268007002c1218117000200340898003284e003c0478013001600b400c80828027364c6b88d0f0d32065a006c00b0002045c6028bf904862f5c2428c0d001a044ca13800f011e024c015801b075652f40598be4801b044c001c009023d00060898117014202fc000800d002602d40398002801b002c05f800f011e3a22000c0a1000e02fc0008113022e053c00f80210aa61d2c05a80730c5e040400640218226045c00f814f00c6032c013401f814200040898117029e08440118003006603b2000c1170002044c00580a1017e003c0488009011e036c00f802118c5000600580a1000e024405f81130012036408b800f029e023c00f802f18be02bc2a9874b000100be050800b017e003c047802181023a0200fc00b0142023c118819d1d02058c7b7400b80f2028458e80a1005e2c9c08b944916160084571800b017e003c875814b15fe041c589400b81420084571802f164e51245858117164a2b54afd90eb0eea2bfc00f8af701f202dc595800b1625008600380a1005e2c9ca24811b022e2c945978021003a257c57b800f15aa1de40448042805f044c04a80070142045c2e290eb15fe1214251800f0272002486a807b162601b405c8ad512be501c0278ae30f1a041c0328b0a805701a47ec4025800e00c2011c11d2639008608d85dc803b01c408f401b885600aa00bc0232901001605080fd04ce00146cd8c1519ca1a6c9e78891111e21c448f810d024a04a46d28da10b6a005a002c0a104ce044c047800519ae301423f817b02be05840178d34800b0284089808f04ce03f40028bcb00361714078815f0059006ea5e806119b5005e31981d102c2174c3fc80c50c3d00160508633011e1ed42ac80fd0f8e1de4002969928da005c086886d10de223445d891108124f3c029856503d607a412984cf00d2056c606944902622f94608801d08f6039c0ce80ad0a164eec5f68bb300b2006c1568bd6802f1de420d810d10da223448893cf0aca133c0348c0d289204c45f2801d08424134855813f17da021420a40059e0600141fc9038802b02845f68cf918960b94589400980e21992001c0090006074400a89b71f7900560e88021014200540018017008e1d2c03a4017802e3dda010c0a100063ddc010800903a202ec17080168013000c00480de8043000c04680211f79005e7e681d51ea90056001804b002a045c0ae84e6802b000ca2f91bb02a1000e0018071002a000c03880df000e005c7fb816901d9005e0018017023a01c43a38025019a36fc02b402581c23f6200ac01501be005e0618f7680073ddc00b80dd004a00ec761906b0006045c83a906b01ae418c728805b0b0a161c83990711e721f9c01a807723861eac1fe40358e4240c41989275116624cc40840039d86035c8318e510142161c39f811700723ce400791192156142c2c29019206241c401a87250672000a01dc025002e3ddc01e803b010e029c06990648077014406e81170072012402d91192156033c01d8055014e3a54767805d1cd5015683d901d00ba3d82028cdbf014e3962024c117007210c201ec025002e03740508f770092182404d91c32d1e01bc04b8005007a045c1d5403d8092182406e80bd0079012676880a720f900f602480a71d9e3a54735803d028d012683d901d1e1a3d841838146804b005c06e8f77022a429402a802503b6021c6d48150804b037400380a11d8641ac06b808f20c62cbc6d480050f9201fa00bc017000e0284012805101360124080907480a3001c0284025802e001c0508f770c0e014404d4017800e02840ab805100f2026408080168007092402f8079004a02649d88f09025e0304085800310d2068493c40498c1618147c24033a5c226ac0bc401180920042000c0a10176007401082e1000245a400080df003a040408b81110dc2041404e80a1017600cc16682d905c200840b191f32b36022c06d81911e66055467c408b812220b4125808b1b99000605081630132000400e80a101fe02ea04ec0a10176007401982cd05c2058c3b384148023007403880110cc9011605289b6803b003401b80a1023a01c4035809d010200740228029022e02c204ec0a123ba03a4038866501ea04ac06880df00e202840ea80a3289202749db40b18bba099a054c0a1017502960f98008812b01c409c408d83da0022042c7110fda050440f4071824203bc0388127009316140244071810a048401b8121025a01c2042c1f50011012651b811d0afe161402440778226) (q (ReplayFast.packedGroup 2 0xc8c1bb836521ae1e343ce801101d200a400184252a9a435407980c7002a00fa008c139023a18542828585013d00360928071022e003c0068dad004600da002c1391bf20494011800b000e01bc035400180e2003c000814321ae0012005c139024a03ba003c13b0226048c08f80ef0021001600580070009) (ReplayFast.packedGroup 1 0x226001c0008009027100060b28139024a01c408b800f000e1dd4037800b000a003405480010082)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34937 : (runProg 6 (evenMask 217) (s34937,get4 s34937 0) p34937).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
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
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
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
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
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
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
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
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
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
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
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
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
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
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [12] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6111 := (m.poolC false [6, 15] [60] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6229 := (m.poolC false [9, 63] [12] 0 0 (by decide))
  have Z6231 := (m.poolC false [9, 63] [60] 0 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6347 := (m.poolC false [15, 63] [60] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [60] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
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
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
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
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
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
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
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
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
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
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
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
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  intro h16 h24 h60 h80 h94 h103 h104 h124 h126 h127 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u40 := (R u104 Z2030 104)
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u127 (R u109 (R u103 Z2422 103) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u62 := (R u126 Z3158 126)
  have u63 := (R u127 Z3211 127)
  have good : Claims4 f s34937 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u126 Z2978 126),(R (R Z7486 u16 16) u80 80),(R u1 Z3 1)⟩,⟨(R Z613 u80 80),Z4235,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1396,Z5159,Z1396,Z1396⟩,⟨Z2189,(R (R Z6310 u16 16) u80 80),Z2189,Z2189⟩⟩,⟨⟨(R u65 Z129 65),Z3427,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z941,Z4555,Z941,Z941⟩,⟨Z1553,(R (R Z5337 u60 60) u124 124),Z1553,Z1553⟩,⟨(R u109 Z2314 109),(R (R Z6786 u16 16) u80 80),(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z299,Z3639,Z299,Z299⟩,⟨Z1095,Z4827,Z1095,Z1095⟩,⟨Z1799,Z5537,Z1799,Z1799⟩,⟨(R u49 Z2529 49),(R Z6976 u24 24),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z500,Z3888,Z500,Z500⟩,⟨Z1244,Z5006,Z1244,Z1244⟩,⟨(R u104 (R u103 Z2006 103) 104),(R (R Z5744 u60 60) u124 124),(R u104 (R u103 Z2006 103) 104),(R u104 (R u103 Z2006 103) 104)⟩,⟨(R Z2758 u62 62),(R Z7369 u128 128),(R Z2758 u62 62),(R Z2758 u62 62)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u45 (R u29 Z3124 29) 45),(R Z7571 u24 24),(R u65 Z27 65)⟩,⟨(R Z695 u16 16),Z4318,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1416,Z5211,Z1416,Z1416⟩,⟨Z2229,Z6362,Z2229,Z2229⟩⟩,⟨⟨Z172,Z3488,Z172,Z172⟩,⟨Z986,(R (R Z4664 u60 60) u124 124),Z986,Z986⟩,⟨(R u127 (R u93 Z1595 93) 127),(R (R Z5409 u60 60) u124 124),(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,⟨(R u126 (R u109 Z2358 109) 126),(R Z6817 u128 128),(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩⟩,⟨⟨(R u103 Z342 103),Z3715,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1134,Z4869,Z1134,Z1134⟩,⟨Z1838,(R (R Z5595 u60 60) u124 124),Z1838,Z1838⟩,⟨(R u49 Z2577 49),(R (R Z7073 u16 16) u80 80),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z528,Z4080,Z528,Z528⟩,⟨Z1307,(R (R Z5051 u60 60) u124 124),Z1307,Z1307⟩,⟨(R u104 (R u103 Z2063 103) 104),(R (R Z5847 u60 60) u124 124),(R u104 (R u103 Z2063 103) 104),(R u104 (R u103 Z2063 103) 104)⟩,⟨Z2783,(R (R Z7417 u16 16) u80 80),Z2783,Z2783⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3317,(R Z7643 u24 24),(R u1 Z44 1)⟩,⟨(R (R Z773 u80 80) u111 111),Z4380,(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,⟨Z1450,Z5247,Z1450,Z1450⟩,⟨Z2253,Z6534,Z2253,Z2253⟩⟩,⟨⟨(R u1 Z195 1),Z3533,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1019,(R (R Z4748 u60 60) u124 124),Z1019,Z1019⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5455,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R (R Z2460 u16 16) u40 40),Z6864,(R (R Z2460 u16 16) u40 40),(R (R Z2460 u16 16) u40 40)⟩⟩,⟨⟨Z391,Z3760,Z391,Z391⟩,⟨Z1175,Z4924,Z1175,Z1175⟩,⟨Z1860,Z5643,Z1860,Z1860⟩,⟨(R u113 Z2616 113),(R (R Z7188 u16 16) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z556,Z4148,Z556,Z556⟩,⟨Z1336,Z5091,Z1336,Z1336⟩,⟨(R u109 Z2128 109),(R (R Z6041 u16 16) u80 80),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u127 Z2831 127),(R (R Z7435 u16 16) u80 80),(R u127 Z2831 127),(R u127 Z2831 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3357,Z7776,(R u1 Z91 1)⟩,⟨Z907,(R (R Z4459 u60 60) u124 124),Z907,Z907⟩,⟨(R u29 Z1476 29),Z5294,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R Z2289 u124 124),(R Z6730 u128 128),(R Z2289 u124 124),(R Z2289 u124 124)⟩⟩,⟨⟨Z282,Z3589,Z282,Z282⟩,⟨Z1035,Z4777,Z1035,Z1035⟩,⟨Z1756,Z5499,Z1756,Z1756⟩,⟨(R u113 Z2511 113),(R (R Z6933 u16 16) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z472,Z3823,Z472,Z472⟩,⟨Z1199,Z4973,Z1199,Z1199⟩,⟨(R Z1945 u40 40),Z5694,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨Z2677,(R Z7282 u128 128),Z2677,Z2677⟩⟩,⟨⟨Z580,Z4194,Z580,Z580⟩,⟨Z1368,Z5121,Z1368,Z1368⟩,⟨Z2173,Z6182,Z2173,Z2173⟩,⟨(R u104 Z2885 104),(R (R Z7457 u16 16) u80 80),(R u104 Z2885 104),(R u104 Z2885 104)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u126 Z2991 126),Z7495,(R u1 Z11 1)⟩,⟨(R Z617 u80 80),(R (R Z4243 u60 60) u124 124),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1403,Z5173,Z1403,Z1403⟩,⟨Z2199,(R (R Z6326 u16 16) u80 80),Z2199,Z2199⟩⟩,⟨⟨Z146,Z3439,Z146,Z146⟩,⟨Z960,(R (R Z4580 u60 60) u124 124),Z960,Z960⟩,⟨(R u29 Z1564 29),(R (R Z5360 u60 60) u124 124),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2324 109),(R (R (R Z6792 u16 16) u80 80) u128 128),(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z308,Z3645,Z308,Z308⟩,⟨(R Z1116 u24 24),Z4833,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R u103 Z1810 103),Z5552,(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u113 Z2549 113),(R Z7021 u128 128),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z504,Z4014,Z504,Z504⟩,⟨Z1249,Z5016,Z1249,Z1249⟩,⟨(R u104 (R u103 Z2013 103) 104),(R (R Z5776 u60 60) u124 124),(R u104 (R u103 Z2013 103) 104),(R u104 (R u103 Z2013 103) 104)⟩,⟨Z2764,(R (R (R Z7399 u16 16) u24 24) u80 80),Z2764,Z2764⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R u126 (R (R Z3206 u94 94) u125 125) 126) u128 128),Z7591,(R u65 Z31 65)⟩,⟨(R Z719 u80 80),Z4334,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1424,Z5218,Z1424,Z1424⟩,⟨(R Z2236 u111 111),Z6406,(R Z2236 u111 111),(R Z2236 u111 111)⟩⟩,⟨⟨Z181,Z3495,Z181,Z181⟩,⟨Z992,(R (R Z4699 u60 60) u124 124),Z992,Z992⟩,⟨(R Z1629 u16 16),Z5420,(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨(R u109 Z2362 109),(R Z6822 u24 24),(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨(R u103 Z346 103),Z3724,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R Z1143 u94 94),Z4890,(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z1848,Z5610,Z1848,Z1848⟩,⟨(R u49 Z2588 49),(R (R Z7078 u16 16) u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z539,(R (R Z4111 u60 60) u124 124),Z539,Z539⟩,⟨Z1316,Z5062,Z1316,Z1316⟩,⟨(R u104 Z2068 104),Z5962,(R u104 Z2068 104),(R u104 Z2068 104)⟩,⟨(R u103 Z2816 103),(R (R (R Z7422 u16 16) u80 80) u128 128),(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3321,(R Z7667 u24 24),(R u65 Z64 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4394,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1460,Z5254,Z1460,Z1460⟩,⟨(R Z2265 u60 60),(R Z6567 u128 128),(R Z2265 u60 60),(R Z2265 u60 60)⟩⟩,⟨⟨(R u65 Z232 65),Z3540,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1023,Z4755,Z1023,Z1023⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5460,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2490 49),Z6874,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R Z400 u80 80),Z3764,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1180,Z4931,Z1180,Z1180⟩,⟨Z1864,Z5657,Z1864,Z1864⟩,⟨Z2647,(R (R Z7192 u16 16) u80 80),Z2647,Z2647⟩⟩,⟨⟨Z561,Z4156,Z561,Z561⟩,⟨Z1343,Z5097,Z1343,Z1343⟩,⟨Z2151,(R Z6054 u24 24),Z2151,Z2151⟩,⟨Z2841,(R (R Z7440 u16 16) u80 80),Z2841,Z2841⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3388,Z7818,(R u1 Z101 1)⟩,⟨Z922,(R (R Z4502 u60 60) u124 124),Z922,Z922⟩,⟨(R u93 Z1490 93),(R (R Z5300 u60 60) u124 124),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R Z2294 u124 124),Z6759,(R Z2294 u124 124),(R Z2294 u124 124)⟩⟩,⟨⟨Z287,Z3595,Z287,Z287⟩,⟨Z1039,Z4794,Z1039,Z1039⟩,⟨Z1761,Z5512,Z1761,Z1761⟩,⟨(R u113 Z2515 113),(R (R Z6937 u16 16) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z483,Z3843,Z483,Z483⟩,⟨Z1230,Z4979,Z1230,Z1230⟩,⟨(R Z1950 u40 40),(R (R Z5714 u60 60) u124 124),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u49 Z2682 49),(R (R Z7296 u16 16) u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z590 u16 16),Z4207,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1381,Z5129,Z1381,Z1381⟩,⟨Z2177,(R Z6229 u128 128),Z2177,Z2177⟩,⟨(R u49 Z2902 49),(R (R Z7469 u16 16) u80 80),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z3021 u60 60) u63 63),(R Z7505 u24 24),(R u65 Z19 65)⟩,⟨(R u109 (R u93 Z654 93) 109),Z4260,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1408,(R (R Z5180 u60 60) u124 124),Z1408,Z1408⟩,⟨Z2212,(R (R Z6341 u16 16) u80 80),Z2212,Z2212⟩⟩,⟨⟨Z159,Z3455,Z159,Z159⟩,⟨Z970,Z4606,Z970,Z970⟩,⟨(R u93 Z1581 93),Z5378,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u45 Z2330 45),Z6800,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨(R u103 Z330 103),Z3672,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨(R Z1121 u24 24),Z4845,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1821,Z5567,Z1821,Z1821⟩,⟨(R u113 Z2553 113),(R (R Z7053 u16 16) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z508,Z4031,Z508,Z508⟩,⟨Z1253,(R (R Z5026 u60 60) u124 124),Z1253,Z1253⟩,⟨(R u103 Z2022 103),Z5797,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u126 Z2771 126),(R (R Z7405 u16 16) u80 80),(R u126 Z2771 126),(R u126 Z2771 126)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u127 Z3255 127),(R Z7617 u128 128),(R u1 Z36 1)⟩,⟨Z724,Z4354,Z724,Z724⟩,⟨(R Z1437 u60 60),Z5229,(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨(R Z2241 u111 111),Z6426,(R Z2241 u111 111),(R Z2241 u111 111)⟩⟩,⟨⟨Z187,Z3501,Z187,Z187⟩,⟨Z999,(R (R Z4712 u60 60) u124 124),Z999,Z999⟩,⟨Z1637,Z5432,Z1637,Z1637⟩,⟨(R u45 Z2383 45),Z6841,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨(R (R (R Z377 u16 16) u24 24) u40 40),Z3733,(R (R (R Z377 u16 16) u24 24) u40 40),(R (R (R Z377 u16 16) u24 24) u40 40)⟩,⟨Z1148,Z4904,Z1148,Z1148⟩,⟨Z1852,Z5619,Z1852,Z1852⟩,⟨(R u113 Z2602 113),(R Z7107 u24 24),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z544,Z4126,Z544,Z544⟩,⟨Z1323,Z5069,Z1323,Z1323⟩,⟨(R u104 Z2076 104),Z5978,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨Z2820,(R (R (R Z7427 u16 16) u24 24) u80 80),Z2820,Z2820⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3327,(R (R Z7672 u24 24) u128 128),(R u65 Z68 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4404,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1464 u124 124),Z5263,(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨Z2272,(R Z6650 u128 128),Z2272,Z2272⟩⟩,⟨⟨Z257,Z3569,Z257,Z257⟩,⟨Z1027,Z4761,Z1027,Z1027⟩,⟨Z1723,Z5474,Z1723,Z1723⟩,⟨(R u49 Z2497 49),(R Z6883 u128 128),(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨(R u65 Z440 65),Z3793,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1184,Z4947,Z1184,Z1184⟩,⟨(R u109 Z1905 109),Z5673,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R Z2652 u60 60),(R (R Z7197 u16 16) u80 80),(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z565,Z4171,Z565,Z565⟩,⟨Z1353,Z5106,Z1353,Z1353⟩,⟨Z2158,(R (R Z6110 u16 16) u80 80),Z2158,Z2158⟩,⟨(R (R Z2864 u24 24) u40 40),(R (R Z7446 u16 16) u80 80),(R (R Z2864 u24 24) u40 40),(R (R Z2864 u24 24) u40 40)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3395,(R Z7829 u128 128),(R u65 Z115 65)⟩,⟨Z927,Z4516,Z927,Z927⟩,⟨(R u93 Z1496 93),Z5313,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2300 45),Z6770,(R u45 Z2300 45),(R u45 Z2300 45)⟩⟩,⟨⟨Z291,Z3615,Z291,Z291⟩,⟨(R u29 Z1044 29),Z4801,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1786 u39 39),Z5521,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u113 Z2519 113),(R (R Z6942 u16 16) u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z489,Z3852,Z489,Z489⟩,⟨Z1234,(R (R Z4988 u60 60) u124 124),Z1234,Z1234⟩,⟨(R u104 Z1961 104),(R (R Z5722 u60 60) u124 124),(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R u113 Z2720 113),(R (R Z7301 u16 16) u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z595,Z4216,Z595,Z595⟩,⟨Z1385,Z5141,Z1385,Z1385⟩,⟨Z2181,Z6270,Z2181,Z2181⟩,⟨(R u113 Z2928 113),(R (R (R Z7473 u16 16) u80 80) u128 128),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u127 Z3042 127),(R Z7551 u128 128),(R u65 Z23 65)⟩,⟨Z671,Z4294,Z671,Z671⟩,⟨Z1412,Z5203,Z1412,Z1412⟩,⟨Z2219,(R (R (R Z6347 u16 16) u80 80) u128 128),Z2219,Z2219⟩⟩,⟨⟨Z164,Z3462,Z164,Z164⟩,⟨Z980,Z4655,Z980,Z980⟩,⟨(R u93 Z1591 93),(R (R Z5387 u60 60) u124 124),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u45 Z2336 45),Z6807,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨(R u103 Z335 103),Z3679,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨Z1127,Z4854,Z1127,Z1127⟩,⟨Z1828,Z5577,Z1828,Z1828⟩,⟨(R u113 Z2557 113),(R (R Z7069 u16 16) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z512,(R (R Z4040 u60 60) u124 124),Z512,Z512⟩,⟨(R u93 Z1287 93),Z5042,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u104 (R u103 Z2059 103) 104),(R (R Z5808 u60 60) u124 124),(R u104 (R u103 Z2059 103) 104),(R u104 (R u103 Z2059 103) 104)⟩,⟨Z2776,(R (R (R Z7411 u16 16) u24 24) u80 80),Z2776,Z2776⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R u127 (R (R Z3261 u111 111) u125 125) 127) u128 128),(R Z7636 u24 24),(R u1 Z40 1)⟩,⟨(R Z748 u16 16),Z4370,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1442,Z5238,Z1442,Z1442⟩,⟨Z2246,Z6506,Z2246,Z2246⟩⟩,⟨⟨Z191,Z3527,Z191,Z191⟩,⟨Z1009,Z4738,Z1009,Z1009⟩,⟨(R (R (R Z1656 u80 80) u94 94) u128 128),Z5445,(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R (R Z1656 u80 80) u94 94) u128 128)⟩,⟨(R Z2456 u40 40),Z6849,(R Z2456 u40 40),(R Z2456 u40 40)⟩⟩,⟨⟨(R u104 Z383 104),Z3741,(R u104 Z383 104),(R u104 Z383 104)⟩,⟨Z1167,Z4915,Z1167,Z1167⟩,⟨(R u104 Z1856 104),Z5633,(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R u113 Z2612 113),(R Z7157 u128 128),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z548,Z4143,Z548,Z548⟩,⟨Z1329,Z5084,Z1329,Z1329⟩,⟨(R u109 Z2115 109),Z6006,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u127 (R u103 Z2827 103) 127),(R (R (R Z7431 u16 16) u24 24) u80 80),(R u127 (R u103 Z2827 103) 127),(R u127 (R u103 Z2827 103) 127)⟩⟩⟩,⟨⟨⟨Z87,Z3337,Z7748,Z87⟩,⟨Z901,(R (R Z4412 u60 60) u124 124),Z901,Z901⟩,⟨(R u29 Z1470 29),Z5278,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2279,(R Z6670 u128 128),Z2279,Z2279⟩⟩,⟨⟨Z267,Z3577,Z267,Z267⟩,⟨Z1031,Z4772,Z1031,Z1031⟩,⟨Z1749,Z5488,Z1749,Z1749⟩,⟨(R u113 Z2507 113),(R (R Z6902 u16 16) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z455,Z3800,Z455,Z455⟩,⟨Z1195,Z4959,Z1195,Z1195⟩,⟨Z1924,Z5688,Z1924,Z1924⟩,⟨Z2670,(R Z7231 u24 24),Z2670,Z2670⟩⟩,⟨⟨Z573,(R (R Z4178 u60 60) u124 124),Z573,Z573⟩,⟨(R Z1358 u94 94),Z5115,(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨Z2165,Z6126,Z2165,Z2165⟩,⟨Z2873,(R (R (R Z7452 u16 16) u80 80) u128 128),Z2873,Z2873⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3415,Z7834,(R u65 Z125 65)⟩,⟨Z932,Z4527,Z932,Z932⟩,⟨(R u29 Z1503 29),Z5328,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2305 45),(R (R (R Z6781 u16 16) u24 24) u80 80),(R u45 Z2305 45),(R u45 Z2305 45)⟩⟩,⟨⟨Z295,Z3620,Z295,Z295⟩,⟨(R u93 Z1082 93),Z4814,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z1791 u39 39),(R (R Z5529 u60 60) u124 124),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u49 Z2525 49),(R Z6947 u24 24),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z496,Z3866,Z496,Z496⟩,⟨Z1239,(R (R Z4999 u60 60) u124 124),Z1239,Z1239⟩,⟨Z1968,Z5738,Z1968,Z1968⟩,⟨Z2750,Z7323,Z2750,Z2750⟩⟩,⟨⟨Z605,Z4226,Z605,Z605⟩,⟨Z1391,(R (R Z5145 u60 60) u124 124),Z1391,Z1391⟩,⟨Z2185,(R (R (R Z6302 u16 16) u24 24) u80 80),Z2185,Z2185⟩,⟨Z2946,(R (R Z7481 u16 16) u80 80),Z2946,Z2946⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u126 Z2979 126),(R (R (R Z7488 u16 16) u80 80) u128 128),(R u1 Z5 1)⟩,⟨(R Z614 u80 80),Z4236,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1400,Z5160,Z1400,Z1400⟩,⟨Z2191,(R (R Z6311 u16 16) u80 80),Z2191,Z2191⟩⟩,⟨⟨(R u65 Z130 65),Z3430,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z954,Z4576,Z954,Z954⟩,⟨(R u29 Z1554 29),Z5347,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2315 109),(R (R Z6787 u16 16) u80 80),(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z300,Z3641,Z300,Z300⟩,⟨Z1101,Z4828,Z1101,Z1101⟩,⟨Z1800,Z5538,Z1800,Z1800⟩,⟨(R u49 Z2530 49),(R Z6977 u24 24),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z501,Z3975,Z501,Z501⟩,⟨Z1245,Z5007,Z1245,Z1245⟩,⟨(R u104 (R u103 Z2007 103) 104),(R (R Z5747 u60 60) u124 124),(R u104 (R u103 Z2007 103) 104),(R u104 (R u103 Z2007 103) 104)⟩,⟨(R Z2759 u62 62),Z7381,(R Z2759 u62 62),(R Z2759 u62 62)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u45 (R u29 Z3125 29) 45),(R Z7572 u24 24),(R u65 Z28 65)⟩,⟨Z696,Z4326,Z696,Z696⟩,⟨Z1418,Z5215,Z1418,Z1418⟩,⟨Z2230,Z6366,Z2230,Z2230⟩⟩,⟨⟨Z173,Z3489,Z173,Z173⟩,⟨Z988,(R (R Z4683 u60 60) u124 124),Z988,Z988⟩,⟨Z1606,(R (R Z5412 u60 60) u124 124),Z1606,Z1606⟩,⟨(R u109 Z2359 109),(R Z6818 u24 24),(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨Z343,Z3716,Z343,Z343⟩,⟨Z1137,Z4871,Z1137,Z1137⟩,⟨(R u104 Z1845 104),Z5602,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u49 Z2578 49),(R (R Z7075 u16 16) u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z531,Z4087,Z531,Z531⟩,⟨Z1309,Z5058,Z1309,Z1309⟩,⟨(R u104 (R u103 Z2064 103) 104),(R (R Z5854 u60 60) u124 124),(R u104 (R u103 Z2064 103) 104),(R u104 (R u103 Z2064 103) 104)⟩,⟨Z2787,(R (R Z7418 u16 16) u80 80),Z2787,Z2787⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3318,(R Z7645 u24 24),(R u1 Z45 1)⟩,⟨(R (R Z774 u80 80) u111 111),Z4382,(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨Z1451,Z5249,Z1451,Z1451⟩,⟨Z2255,Z6535,Z2255,Z2255⟩⟩,⟨⟨(R u65 Z221 65),Z3534,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1020,Z4751,Z1020,Z1020⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5457,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R (R Z2461 u16 16) u40 40),(R Z6868 u128 128),(R (R Z2461 u16 16) u40 40),(R (R Z2461 u16 16) u40 40)⟩⟩,⟨⟨(R u104 Z392 104),Z3761,(R u104 Z392 104),(R u104 Z392 104)⟩,⟨Z1177,Z4925,Z1177,Z1177⟩,⟨(R u104 Z1861 104),(R (R Z5644 u60 60) u124 124),(R u104 Z1861 104),(R u104 Z1861 104)⟩,⟨(R u113 Z2617 113),(R (R Z7189 u16 16) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z557,Z4152,Z557,Z557⟩,⟨Z1337,Z5093,Z1337,Z1337⟩,⟨Z2133,(R (R Z6042 u16 16) u80 80),Z2133,Z2133⟩,⟨(R u103 Z2832 103),(R (R Z7437 u16 16) u80 80),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3359,(R Z7781 u128 128),(R u1 Z92 1)⟩,⟨Z908,(R (R Z4460 u60 60) u124 124),Z908,Z908⟩,⟨(R u29 Z1477 29),(R (R Z5295 u60 60) u124 124),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R Z2291 u124 124),(R (R Z6733 u16 16) u80 80),(R Z2291 u124 124),(R Z2291 u124 124)⟩⟩,⟨⟨Z283,Z3591,Z283,Z283⟩,⟨Z1036,(R (R Z4781 u60 60) u124 124),Z1036,Z1036⟩,⟨Z1758,(R (R Z5500 u60 60) u124 124),Z1758,Z1758⟩,⟨(R u113 Z2512 113),(R (R (R Z6934 u16 16) u24 24) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z475,Z3829,Z475,Z475⟩,⟨Z1200,Z4974,Z1200,Z1200⟩,⟨(R Z1946 u40 40),(R (R Z5695 u60 60) u124 124),(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R Z2678 u124 124),(R (R Z7293 u16 16) u80 80),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z581,Z4198,Z581,Z581⟩,⟨Z1369,Z5122,Z1369,Z1369⟩,⟨Z2174,(R Z6186 u24 24),Z2174,Z2174⟩,⟨(R Z2888 u128 128),(R (R Z7459 u16 16) u80 80),(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z2992,Z7496,(R u1 Z12 1)⟩,⟨(R u45 (R u29 Z628 29) 45),(R (R Z4244 u60 60) u124 124),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1404,Z5174,Z1404,Z1404⟩,⟨Z2209,(R (R Z6330 u16 16) u80 80),Z2209,Z2209⟩⟩,⟨⟨Z147,Z3451,Z147,Z147⟩,⟨Z962,Z4595,Z962,Z962⟩,⟨(R u29 Z1565 29),Z5368,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2326 109),Z6793,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨(R Z323 u39 39),Z3647,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨(R Z1117 u24 24),(R (R Z4835 u60 60) u124 124),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1815,Z5553,Z1815,Z1815⟩,⟨(R u113 Z2550 113),Z7022,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z505,Z4023,Z505,Z505⟩,⟨Z1250,(R (R Z5018 u60 60) u124 124),Z1250,Z1250⟩,⟨(R u103 Z2015 103),(R (R Z5780 u60 60) u124 124),(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R u126 Z2768 126),(R (R Z7400 u16 16) u80 80),(R u126 Z2768 126),(R u126 Z2768 126)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R u126 (R (R Z3207 u94 94) u125 125) 126) u128 128),Z7598,(R u65 Z32 65)⟩,⟨(R (R Z720 u80 80) u94 94),Z4343,(R (R Z720 u80 80) u94 94),(R (R Z720 u80 80) u94 94)⟩,⟨Z1425,(R (R Z5219 u60 60) u124 124),Z1425,Z1425⟩,⟨(R Z2237 u111 111),Z6410,(R Z2237 u111 111),(R Z2237 u111 111)⟩⟩,⟨⟨Z182,Z3496,Z182,Z182⟩,⟨Z993,(R (R Z4700 u60 60) u124 124),Z993,Z993⟩,⟨(R (R Z1630 u16 16) u24 24),Z5424,(R (R Z1630 u16 16) u24 24),(R (R Z1630 u16 16) u24 24)⟩,⟨(R u126 (R u109 Z2363 109) 126),(R Z6823 u24 24),(R u126 (R u109 Z2363 109) 126),(R u126 (R u109 Z2363 109) 126)⟩⟩,⟨⟨Z347,Z3725,Z347,Z347⟩,⟨(R Z1145 u94 94),(R (R Z4891 u60 60) u124 124),(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨(R u104 Z1849 104),Z5611,(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨(R u49 Z2589 49),(R (R Z7079 u16 16) u80 80),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z541,(R (R Z4112 u60 60) u124 124),Z541,Z541⟩,⟨Z1318,Z5064,Z1318,Z1318⟩,⟨(R u104 Z2069 104),Z5966,(R u104 Z2069 104),(R u104 Z2069 104)⟩,⟨Z2817,(R (R (R Z7423 u16 16) u24 24) u80 80),Z2817,Z2817⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3324,(R Z7668 u24 24),(R u65 Z65 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4395,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1461 u124 124),(R (R Z5255 u60 60) u124 124),(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨(R Z2266 u60 60),Z6574,(R Z2266 u60 60),(R Z2266 u60 60)⟩⟩,⟨⟨(R u65 Z233 65),Z3563,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1024,Z4756,Z1024,Z1024⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5461 u60 60) u124 124),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2491 49),Z6875,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R u1 Z408 1),Z3765,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1181,Z4932,Z1181,Z1181⟩,⟨Z1868,Z5658,Z1868,Z1868⟩,⟨(R Z2649 u60 60),(R (R Z7193 u16 16) u80 80),(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨Z562,Z4162,Z562,Z562⟩,⟨Z1347,(R (R Z5099 u60 60) u124 124),Z1347,Z1347⟩,⟨Z2152,Z6058,Z2152,Z2152⟩,⟨Z2842,(R (R Z7442 u16 16) u80 80),Z2842,Z2842⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3392,(R Z7822 u128 128),(R u1 Z102 1)⟩,⟨Z923,(R (R Z4503 u60 60) u124 124),Z923,Z923⟩,⟨(R u93 Z1491 93),Z5303,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2297 45),(R Z6763 u128 128),(R u45 Z2297 45),(R u45 Z2297 45)⟩⟩,⟨⟨Z288,Z3596,Z288,Z288⟩,⟨Z1040,(R (R Z4796 u60 60) u124 124),Z1040,Z1040⟩,⟨Z1762,Z5516,Z1762,Z1762⟩,⟨(R u113 Z2516 113),(R (R Z6939 u16 16) u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z485,Z3847,Z485,Z485⟩,⟨Z1231,Z4981,Z1231,Z1231⟩,⟨(R u104 Z1951 104),Z5718,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u113 Z2708 113),(R (R Z7297 u16 16) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z591 u16 16),Z4210,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1382,Z5133,Z1382,Z1382⟩,⟨Z2178,(R Z6231 u128 128),Z2178,Z2178⟩,⟨Z2916,(R (R Z7470 u16 16) u80 80),Z2916,Z2916⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z3025 u63 63),(R Z7506 u24 24),(R u65 Z20 65)⟩,⟨(R u109 (R u93 Z660 93) 109),Z4270,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1409,(R (R Z5184 u60 60) u124 124),Z1409,Z1409⟩,⟨Z2214,(R (R Z6342 u16 16) u80 80),Z2214,Z2214⟩⟩,⟨⟨Z160,Z3456,Z160,Z160⟩,⟨Z971,(R (R Z4610 u60 60) u124 124),Z971,Z971⟩,⟨(R u93 Z1582 93),(R (R Z5379 u60 60) u124 124),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u45 Z2331 45),Z6801,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z331,Z3674,Z331,Z331⟩,⟨Z1122,(R (R Z4846 u60 60) u124 124),Z1122,Z1122⟩,⟨Z1822,(R (R Z5569 u60 60) u124 124),Z1822,Z1822⟩,⟨(R u113 Z2554 113),(R Z7056 u24 24),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z509,Z4034,Z509,Z509⟩,⟨(R u29 Z1255 29),Z5036,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R (R u103 Z2029 103) u111 111),(R (R Z5799 u60 60) u124 124),(R (R u103 Z2029 103) u111 111),(R (R u103 Z2029 103) u111 111)⟩,⟨Z2773,(R (R Z7406 u16 16) u80 80),Z2773,Z2773⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R u127 (R (R Z3258 u111 111) u125 125) 127) u128 128),Z7618,(R u1 Z37 1)⟩,⟨(R Z745 u16 16),(R (R Z4358 u60 60) u124 124),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R Z1438 u60 60),Z5230,(R Z1438 u60 60),(R Z1438 u60 60)⟩,⟨Z2242,(R Z6458 u24 24),Z2242,Z2242⟩⟩,⟨⟨Z188,Z3503,Z188,Z188⟩,⟨Z1003,Z4733,Z1003,Z1003⟩,⟨(R (R Z1653 u80 80) u94 94),Z5438,(R (R Z1653 u80 80) u94 94),(R (R Z1653 u80 80) u94 94)⟩,⟨(R u45 Z2386 45),Z6842,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨(R (R (R Z378 u16 16) u24 24) u40 40),Z3735,(R (R (R Z378 u16 16) u24 24) u40 40),(R (R (R Z378 u16 16) u24 24) u40 40)⟩,⟨Z1160,Z4906,Z1160,Z1160⟩,⟨Z1853,Z5620,Z1853,Z1853⟩,⟨(R u113 Z2603 113),(R Z7111 u24 24),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z545,Z4130,Z545,Z545⟩,⟨Z1325,(R (R Z5070 u60 60) u124 124),Z1325,Z1325⟩,⟨(R u104 Z2082 104),Z5986,(R u104 Z2082 104),(R u104 Z2082 104)⟩,⟨(R u127 (R u103 Z2821 103) 127),(R (R (R Z7428 u16 16) u24 24) u80 80),(R u127 (R u103 Z2821 103) 127),(R u127 (R u103 Z2821 103) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3328,Z7716,(R u65 Z69 65)⟩,⟨Z883,Z4406,Z883,Z883⟩,⟨(R Z1465 u124 124),Z5264,(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨Z2273,(R Z6651 u128 128),Z2273,Z2273⟩⟩,⟨⟨Z261,Z3572,Z261,Z261⟩,⟨Z1028,Z4763,Z1028,Z1028⟩,⟨Z1730,Z5475,Z1730,Z1730⟩,⟨(R u49 Z2502 49),(R (R Z6886 u16 16) u80 80),(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨(R u65 Z441 65),Z3794,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1186,(R (R Z4949 u60 60) u124 124),Z1186,Z1186⟩,⟨(R u109 Z1906 109),Z5674,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R Z2653 u60 60),(R (R Z7200 u16 16) u80 80),(R Z2653 u60 60),(R Z2653 u60 60)⟩⟩,⟨⟨Z567,Z4172,Z567,Z567⟩,⟨(R Z1354 u94 94),Z5110,(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨Z2159,(R (R Z6111 u16 16) u80 80),Z2159,Z2159⟩,⟨Z2867,(R (R Z7447 u16 16) u80 80),Z2867,Z2867⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3399,(R Z7831 u128 128),(R u65 Z116 65)⟩,⟨Z928,Z4518,Z928,Z928⟩,⟨(R (R (R u93 Z1499 93) u94 94) u125 125),Z5314,(R (R (R u93 Z1499 93) u94 94) u125 125),(R (R (R u93 Z1499 93) u94 94) u125 125)⟩,⟨(R u45 Z2302 45),(R Z6778 u128 128),(R u45 Z2302 45),(R u45 Z2302 45)⟩⟩,⟨⟨Z292,Z3617,Z292,Z292⟩,⟨(R u93 Z1070 93),Z4802,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1787 u39 39),Z5526,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2521 113),(R (R Z6943 u16 16) u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z491,Z3854,Z491,Z491⟩,⟨Z1235,Z4991,Z1235,Z1235⟩,⟨(R u104 Z1962 104),Z5732,(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R Z2731 u125 125),(R (R Z7302 u16 16) u80 80),(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨Z599,Z4218,Z599,Z599⟩,⟨Z1388,Z5142,Z1388,Z1388⟩,⟨Z2182,(R (R Z6294 u16 16) u80 80),Z2182,Z2182⟩,⟨(R u113 Z2933 113),(R (R Z7474 u16 16) u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u127 Z3043 127),Z7552,(R u65 Z24 65)⟩,⟨(R Z692 u16 16),(R (R Z4302 u60 60) u124 124),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1413,Z5204,Z1413,Z1413⟩,⟨Z2223,Z6350,Z2223,Z2223⟩⟩,⟨⟨Z165,Z3463,Z165,Z165⟩,⟨Z983,Z4659,Z983,Z983⟩,⟨(R u127 (R u93 Z1592 93) 127),(R (R Z5400 u60 60) u124 124),(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨(R u45 Z2338 45),Z6809,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨(R u103 Z336 103),Z3707,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1128,Z4855,Z1128,Z1128⟩,⟨Z1832,(R (R Z5578 u60 60) u124 124),Z1832,Z1832⟩,⟨(R u113 Z2558 113),(R (R (R Z7070 u16 16) u24 24) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z518,Z4050,Z518,Z518⟩,⟨(R u93 Z1292 93),Z5043,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u104 (R u103 Z2060 103) 104),(R (R Z5811 u60 60) u124 124),(R u104 (R u103 Z2060 103) 104),(R u104 (R u103 Z2060 103) 104)⟩,⟨(R u126 Z2777 126),(R (R Z7412 u16 16) u80 80),(R u126 Z2777 126),(R u126 Z2777 126)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u127 (R (R Z3263 u111 111) u125 125) 127),(R Z7637 u24 24),(R u1 Z41 1)⟩,⟨Z767,Z4374,Z767,Z767⟩,⟨Z1444,Z5242,Z1444,Z1444⟩,⟨Z2247,Z6510,Z2247,Z2247⟩⟩,⟨⟨Z192,Z3528,Z192,Z192⟩,⟨Z1016,Z4739,Z1016,Z1016⟩,⟨(R (R (R Z1658 u80 80) u94 94) u128 128),Z5448,(R (R (R Z1658 u80 80) u94 94) u128 128),(R (R (R Z1658 u80 80) u94 94) u128 128)⟩,⟨(R (R Z2457 u16 16) u40 40),Z6850,(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩⟩,⟨⟨Z385,Z3756,Z385,Z385⟩,⟨(R Z1169 u24 24),Z4917,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R u104 Z1857 104),Z5634,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u113 Z2613 113),Z7158,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z550,Z4144,Z550,Z550⟩,⟨Z1330,(R (R Z5085 u60 60) u124 124),Z1330,Z1330⟩,⟨(R u109 Z2116 109),Z6018,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u127 Z2828 127),(R (R (R Z7432 u16 16) u24 24) u80 80),(R u127 Z2828 127),(R u127 Z2828 127)⟩⟩⟩,⟨⟨⟨Z88,Z3339,(R Z7753 u128 128),Z88⟩,⟨Z904,Z4428,Z904,Z904⟩,⟨(R u29 Z1472 29),Z5279,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨Z2281,(R (R Z6716 u16 16) u80 80),Z2281,Z2281⟩⟩,⟨⟨Z275,Z3581,Z275,Z275⟩,⟨Z1032,Z4773,Z1032,Z1032⟩,⟨Z1750,(R (R Z5491 u60 60) u124 124),Z1750,Z1750⟩,⟨(R u113 Z2508 113),(R Z6916 u128 128),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z459,Z3810,Z459,Z459⟩,⟨Z1196,Z4960,Z1196,Z1196⟩,⟨Z1931,Z5689,Z1931,Z1931⟩,⟨Z2673,Z7273,Z2673,Z2673⟩⟩,⟨⟨Z574,(R (R Z4179 u60 60) u124 124),Z574,Z574⟩,⟨(R Z1359 u94 94),Z5116,(R Z1359 u94 94),(R Z1359 u94 94)⟩,⟨Z2166,Z6146,Z2166,Z2166⟩,⟨(R u104 Z2878 104),(R (R Z7454 u16 16) u80 80),(R u104 Z2878 104),(R u104 Z2878 104)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3417,(R Z7841 u128 128),(R u65 Z126 65)⟩,⟨Z933,(R (R Z4542 u60 60) u124 124),Z933,Z933⟩,⟨(R u29 Z1505 29),Z5331,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2306 45),(R (R Z6782 u16 16) u80 80),(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨Z296,Z3632,Z296,Z296⟩,⟨(R u93 Z1083 93),Z4815,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u103 Z1796 103),Z5533,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u49 Z2526 49),(R Z6959 u24 24),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z497,Z3868,Z497,Z497⟩,⟨Z1240,Z5002,Z1240,Z1240⟩,⟨Z1969,Z5739,Z1969,Z1969⟩,⟨Z2753,Z7325,Z2753,Z2753⟩⟩,⟨⟨Z606,Z4227,Z606,Z606⟩,⟨Z1392,Z5150,Z1392,Z1392⟩,⟨Z2186,(R (R (R Z6303 u16 16) u24 24) u80 80),Z2186,Z2186⟩,⟨(R (R Z2968 u60 60) u62 62),(R (R (R Z7482 u16 16) u80 80) u128 128),(R (R Z2968 u60 60) u62 62),(R (R Z2968 u60 60) u62 62)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R u126 Z2989 126),(R Z7489 u24 24),(R u1 Z7 1)⟩,⟨Z615,Z4238,Z615,Z615⟩,⟨Z1401,(R (R Z5162 u60 60) u124 124),Z1401,Z1401⟩,⟨Z2197,(R (R Z6314 u16 16) u80 80),Z2197,Z2197⟩⟩,⟨⟨Z139,Z3434,Z139,Z139⟩,⟨Z957,(R (R Z4578 u60 60) u124 124),Z957,Z957⟩,⟨(R u29 Z1555 29),(R (R Z5349 u60 60) u124 124),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2317 109),(R (R Z6788 u16 16) u80 80),(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z303,Z3642,Z303,Z303⟩,⟨Z1102,Z4829,Z1102,Z1102⟩,⟨(R u103 Z1808 103),(R (R Z5539 u60 60) u124 124),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u49 Z2531 49),(R Z7000 u128 128),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z502,Z3996,Z502,Z502⟩,⟨Z1247,(R (R Z5009 u60 60) u124 124),Z1247,Z1247⟩,⟨(R u104 (R u103 Z2009 103) 104),(R (R Z5758 u60 60) u124 124),(R u104 (R u103 Z2009 103) 104),(R u104 (R u103 Z2009 103) 104)⟩,⟨(R Z2760 u62 62),(R Z7382 u128 128),(R Z2760 u62 62),(R Z2760 u62 62)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u126 Z3201 126),Z7581,(R u65 Z29 65)⟩,⟨Z715,Z4328,Z715,Z715⟩,⟨Z1419,Z5216,Z1419,Z1419⟩,⟨Z2231,Z6374,Z2231,Z2231⟩⟩,⟨⟨Z175,Z3491,Z175,Z175⟩,⟨Z989,(R (R Z4684 u60 60) u124 124),Z989,Z989⟩,⟨Z1619,Z5418,Z1619,Z1619⟩,⟨(R u109 Z2360 109),(R Z6819 u24 24),(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨(R u103 Z344 103),Z3718,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1140,(R (R Z4873 u60 60) u124 124),Z1140,Z1140⟩,⟨Z1846,Z5603,Z1846,Z1846⟩,⟨(R u49 Z2579 49),(R (R Z7076 u16 16) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z534,Z4104,Z534,Z534⟩,⟨Z1310,Z5059,Z1310,Z1310⟩,⟨(R u104 (R u103 Z2065 103) 104),(R (R Z5857 u60 60) u124 124),(R u104 (R u103 Z2065 103) 104),(R u104 (R u103 Z2065 103) 104)⟩,⟨(R (R Z2808 u39 39) u63 63),(R (R Z7419 u16 16) u80 80),(R (R Z2808 u39 39) u63 63),(R (R Z2808 u39 39) u63 63)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3319,(R Z7646 u24 24),(R u65 Z62 65)⟩,⟨(R Z776 u111 111),Z4386,(R Z776 u111 111),(R Z776 u111 111)⟩,⟨Z1453,Z5252,Z1453,Z1453⟩,⟨Z2257,Z6542,Z2257,Z2257⟩⟩,⟨⟨(R u65 Z226 65),Z3536,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1021,Z4753,Z1021,Z1021⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5458,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u104 Z2472 104),Z6869,(R u104 Z2472 104),(R u104 Z2472 104)⟩⟩,⟨⟨(R u104 Z395 104),Z3762,(R u104 Z395 104),(R u104 Z395 104)⟩,⟨Z1178,Z4926,Z1178,Z1178⟩,⟨(R u104 Z1862 104),(R (R Z5647 u60 60) u124 124),(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨Z2626,(R (R (R Z7190 u16 16) u24 24) u80 80),Z2626,Z2626⟩⟩,⟨⟨Z559,Z4154,Z559,Z559⟩,⟨Z1341,Z5095,Z1341,Z1341⟩,⟨Z2136,(R (R Z6043 u16 16) u80 80),Z2136,Z2136⟩,⟨(R u127 (R u103 Z2833 103) 127),(R (R Z7438 u16 16) u80 80),(R u127 (R u103 Z2833 103) 127),(R u127 (R u103 Z2833 103) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3382,(R Z7786 u128 128),(R u1 Z99 1)⟩,⟨Z920,Z4471,Z920,Z920⟩,⟨(R u29 Z1483 29),Z5298,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R Z2292 u124 124),Z6743,(R Z2292 u124 124),(R Z2292 u124 124)⟩⟩,⟨⟨Z284,Z3593,Z284,Z284⟩,⟨Z1037,Z4787,Z1037,Z1037⟩,⟨Z1759,(R (R Z5503 u60 60) u124 124),Z1759,Z1759⟩,⟨(R u113 Z2513 113),(R (R Z6935 u16 16) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z478,Z3830,Z478,Z478⟩,⟨Z1228,Z4975,Z1228,Z1228⟩,⟨(R Z1947 u40 40),(R (R Z5699 u60 60) u124 124),(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨(R Z2679 u124 124),(R (R Z7294 u16 16) u80 80),(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨Z585,Z4202,Z585,Z585⟩,⟨Z1374,(R (R Z5124 u60 60) u124 124),Z1374,Z1374⟩,⟨Z2175,Z6190,Z2175,Z2175⟩,⟨Z2893,(R (R (R Z7460 u16 16) u80 80) u128 128),Z2893,Z2893⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z2996 u124 124),(R Z7500 u128 128),(R u1 Z16 1)⟩,⟨(R u45 (R u29 Z634 29) 45),Z4254,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1406,(R (R Z5175 u60 60) u124 124),Z1406,Z1406⟩,⟨Z2210,(R (R Z6334 u16 16) u80 80),Z2210,Z2210⟩⟩,⟨⟨Z148,Z3452,Z148,Z148⟩,⟨Z967,Z4596,Z967,Z967⟩,⟨(R u29 Z1567 29),(R (R Z5370 u60 60) u124 124),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R (R (R u109 Z2328 109) u111 111) u125 125),(R Z6794 u24 24),(R (R (R u109 Z2328 109) u111 111) u125 125),(R (R (R u109 Z2328 109) u111 111) u125 125)⟩⟩,⟨⟨Z328,Z3649,Z328,Z328⟩,⟨(R Z1118 u24 24),Z4838,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1818,Z5554,Z1818,Z1818⟩,⟨(R u113 Z2551 113),(R Z7026 u128 128),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z506,Z4027,Z506,Z506⟩,⟨Z1251,Z5023,Z1251,Z1251⟩,⟨(R u103 Z2016 103),(R (R Z5783 u60 60) u124 124),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u126 Z2769 126),(R (R Z7402 u16 16) u80 80),(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R u126 (R (R Z3208 u94 94) u125 125) 126) u128 128),Z7613,(R u65 Z34 65)⟩,⟨(R (R Z721 u80 80) u94 94),Z4350,(R (R Z721 u80 80) u94 94),(R (R Z721 u80 80) u94 94)⟩,⟨Z1427,Z5222,Z1427,Z1427⟩,⟨(R Z2238 u111 111),Z6414,(R Z2238 u111 111),(R Z2238 u111 111)⟩⟩,⟨⟨Z184,Z3498,Z184,Z184⟩,⟨Z997,(R (R Z4710 u60 60) u124 124),Z997,Z997⟩,⟨(R (R Z1631 u16 16) u24 24),Z5425,(R (R Z1631 u16 16) u24 24),(R (R Z1631 u16 16) u24 24)⟩,⟨(R u109 Z2364 109),Z6833,(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨Z353,Z3729,Z353,Z353⟩,⟨(R Z1146 u94 94),(R (R Z4895 u60 60) u124 124),(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨(R u104 Z1850 104),(R (R Z5614 u60 60) u124 124),(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R u49 Z2590 49),(R (R Z7080 u16 16) u80 80),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z542,Z4122,Z542,Z542⟩,⟨Z1321,Z5066,Z1321,Z1321⟩,⟨(R u104 Z2072 104),(R (R Z5970 u16 16) u80 80),(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨(R u127 Z2818 127),(R (R (R Z7424 u16 16) u24 24) u80 80),(R u127 Z2818 127),(R u127 Z2818 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3325,(R Z7669 u24 24),(R u65 Z66 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4398,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1462 u124 124),Z5261,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨Z2269,Z6578,Z2269,Z2269⟩⟩,⟨⟨Z244,Z3564,Z244,Z244⟩,⟨Z1025,Z4757,Z1025,Z1025⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5467,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2493 49),(R Z6877 u128 128),(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨Z429,Z3767,Z429,Z429⟩,⟨Z1182,(R (R Z4934 u60 60) u124 124),Z1182,Z1182⟩,⟨Z1871,(R (R Z5660 u60 60) u124 124),Z1871,Z1871⟩,⟨(R Z2650 u60 60),(R (R Z7195 u16 16) u80 80),(R Z2650 u60 60),(R Z2650 u60 60)⟩⟩,⟨⟨Z563,Z4164,Z563,Z563⟩,⟨Z1348,Z5103,Z1348,Z1348⟩,⟨Z2156,Z6062,Z2156,Z2156⟩,⟨Z2845,(R (R (R Z7443 u16 16) u80 80) u128 128),Z2845,Z2845⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3393,Z7823,(R u1 Z103 1)⟩,⟨Z924,(R (R Z4504 u60 60) u124 124),Z924,Z924⟩,⟨(R u93 Z1493 93),(R (R Z5304 u60 60) u124 124),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2298 45),(R (R Z6764 u16 16) u80 80),(R u45 Z2298 45),(R u45 Z2298 45)⟩⟩,⟨⟨Z289,Z3613,Z289,Z289⟩,⟨Z1041,Z4799,Z1041,Z1041⟩,⟨Z1763,Z5517,Z1763,Z1763⟩,⟨(R u113 Z2517 113),(R (R Z6940 u16 16) u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z486,Z3848,Z486,Z486⟩,⟨Z1232,Z4982,Z1232,Z1232⟩,⟨(R u104 Z1954 104),Z5719,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u113 Z2713 113),(R (R Z7298 u16 16) u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z593,Z4212,Z593,Z593⟩,⟨Z1383,(R (R Z5135 u60 60) u124 124),Z1383,Z1383⟩,⟨Z2179,(R (R Z6234 u16 16) u80 80),Z2179,Z2179⟩,⟨(R u113 Z2921 113),(R (R Z7471 u16 16) u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u127 Z3037 127),Z7516,(R u65 Z21 65)⟩,⟨(R u109 (R u93 Z663 93) 109),Z4274,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1410,(R (R Z5187 u60 60) u124 124),Z1410,Z1410⟩,⟨Z2217,(R (R Z6343 u16 16) u80 80),Z2217,Z2217⟩⟩,⟨⟨Z162,Z3458,Z162,Z162⟩,⟨Z972,(R (R Z4611 u60 60) u124 124),Z972,Z972⟩,⟨(R u127 (R u93 Z1583 93) 127),Z5383,(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,⟨(R u45 Z2333 45),(R Z6805 u128 128),(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z332,Z3675,Z332,Z332⟩,⟨Z1124,Z4850,Z1124,Z1124⟩,⟨Z1826,Z5573,Z1826,Z1826⟩,⟨(R u113 Z2555 113),Z7057,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z510,(R (R Z4038 u60 60) u124 124),Z510,Z510⟩,⟨(R u93 Z1281 93),Z5038,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u104 (R u103 Z2057 103) 104),Z5803,(R u104 (R u103 Z2057 103) 104),(R u104 (R u103 Z2057 103) 104)⟩,⟨(R u126 Z2774 126),(R (R Z7409 u16 16) u80 80),(R u126 Z2774 126),(R u126 Z2774 126)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R u127 (R Z3259 u125 125) 127) u128 128),(R Z7622 u128 128),(R u1 Z38 1)⟩,⟨(R Z746 u16 16),(R (R Z4359 u60 60) u124 124),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1440,(R (R Z5232 u60 60) u124 124),Z1440,Z1440⟩,⟨Z2243,(R Z6466 u24 24),Z2243,Z2243⟩⟩,⟨⟨Z189,Z3505,Z189,Z189⟩,⟨Z1004,Z4734,Z1004,Z1004⟩,⟨(R (R Z1654 u94 94) u128 128),(R (R Z5440 u60 60) u124 124),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R u45 Z2395 45),Z6843,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨(R (R (R Z379 u16 16) u24 24) u40 40),Z3737,(R (R (R Z379 u16 16) u24 24) u40 40),(R (R (R Z379 u16 16) u24 24) u40 40)⟩,⟨Z1165,Z4911,Z1165,Z1165⟩,⟨Z1854,(R (R Z5622 u60 60) u124 124),Z1854,Z1854⟩,⟨(R u113 Z2604 113),(R Z7116 u24 24),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z546,Z4134,Z546,Z546⟩,⟨Z1327,Z5077,Z1327,Z1327⟩,⟨(R u45 Z2084 45),Z5990,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u127 Z2822 127),(R (R (R Z7429 u16 16) u24 24) u80 80),(R u127 Z2822 127),(R u127 Z2822 127)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3333,Z7734,(R u65 Z70 65)⟩,⟨Z894,(R (R Z4410 u60 60) u124 124),Z894,Z894⟩,⟨(R u29 Z1468 29),(R (R Z5265 u60 60) u124 124),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2275,Z6658,Z2275,Z2275⟩⟩,⟨⟨Z262,Z3574,Z262,Z262⟩,⟨Z1029,(R (R Z4765 u60 60) u124 124),Z1029,Z1029⟩,⟨Z1735,Z5476,Z1735,Z1735⟩,⟨(R u49 Z2505 49),Z6888,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u65 Z446 65),Z3797,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1190,Z4953,Z1190,Z1190⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5675,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R Z2654 u60 60),(R (R (R Z7201 u16 16) u80 80) u128 128),(R Z2654 u60 60),(R Z2654 u60 60)⟩⟩,⟨⟨Z568,Z4174,Z568,Z568⟩,⟨(R Z1355 u94 94),Z5111,(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨Z2161,Z6114,Z2161,Z2161⟩,⟨(R u104 Z2869 104),(R (R Z7448 u16 16) u80 80),(R u104 Z2869 104),(R u104 Z2869 104)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3401,(R Z7832 u128 128),(R u65 Z117 65)⟩,⟨Z930,Z4519,Z930,Z930⟩,⟨(R u29 Z1501 29),Z5322,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2303 45),(R (R Z6779 u16 16) u80 80),(R u45 Z2303 45),(R u45 Z2303 45)⟩⟩,⟨⟨Z293,Z3618,Z293,Z293⟩,⟨(R u93 Z1076 93),Z4806,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1788 u39 39),Z5527,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u49 Z2523 49),(R (R Z6944 u16 16) u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z492,Z3855,Z492,Z492⟩,⟨Z1236,Z4995,Z1236,Z1236⟩,⟨(R u104 Z1963 104),Z5733,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨Z2734,(R (R Z7305 u16 16) u80 80),Z2734,Z2734⟩⟩,⟨⟨Z600,Z4219,Z600,Z600⟩,⟨Z1389,Z5143,Z1389,Z1389⟩,⟨Z2183,(R (R Z6298 u16 16) u80 80),Z2183,Z2183⟩,⟨(R u113 Z2934 113),(R (R Z7477 u16 16) u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u127 Z3044 127),(R Z7556 u128 128),(R u65 Z25 65)⟩,⟨(R Z693 u16 16),(R (R Z4304 u60 60) u124 124),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1414,(R (R Z5205 u60 60) u124 124),Z1414,Z1414⟩,⟨Z2224,Z6351,Z2224,Z2224⟩⟩,⟨⟨Z166,Z3464,Z166,Z166⟩,⟨Z984,(R (R Z4662 u60 60) u124 124),Z984,Z984⟩,⟨(R u93 Z1593 93),(R (R Z5405 u60 60) u124 124),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u109 Z2356 109),Z6812,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z340,Z3708,Z340,Z340⟩,⟨Z1131,(R (R Z4856 u60 60) u124 124),Z1131,Z1131⟩,⟨Z1833,(R (R Z5581 u60 60) u124 124),Z1833,Z1833⟩,⟨Z2575,(R (R Z7071 u16 16) u80 80),Z2575,Z2575⟩⟩,⟨⟨Z519,Z4055,Z519,Z519⟩,⟨(R u93 Z1293 93),(R (R Z5044 u60 60) u124 124),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u104 (R u103 Z2061 103) 104),(R (R Z5840 u60 60) u124 124),(R u104 (R u103 Z2061 103) 104),(R u104 (R u103 Z2061 103) 104)⟩,⟨(R u126 Z2778 126),(R (R Z7413 u16 16) u80 80),(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3284,(R Z7638 u24 24),(R u1 Z42 1)⟩,⟨(R Z771 u80 80),Z4378,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1445,Z5243,Z1445,Z1445⟩,⟨Z2249,Z6518,Z2249,Z2249⟩⟩,⟨⟨Z193,Z3530,Z193,Z193⟩,⟨Z1017,Z4740,Z1017,Z1017⟩,⟨Z1659,Z5449,Z1659,Z1659⟩,⟨(R Z2458 u16 16),(R Z6855 u128 128),(R Z2458 u16 16),(R Z2458 u16 16)⟩⟩,⟨⟨(R u104 Z386 104),Z3758,(R u104 Z386 104),(R u104 Z386 104)⟩,⟨(R Z1170 u24 24),(R (R Z4918 u60 60) u124 124),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1858,(R (R Z5635 u60 60) u124 124),Z1858,Z1858⟩,⟨(R u113 Z2614 113),(R (R Z7173 u16 16) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z551,Z4146,Z551,Z551⟩,⟨Z1333,Z5088,Z1333,Z1333⟩,⟨(R u109 Z2121 109),Z6022,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u103 Z2829 103),(R (R (R (R Z7433 u16 16) u24 24) u80 80) u128 128),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3351,Z7754,(R u1 Z89 1)⟩,⟨Z905,Z4455,Z905,Z905⟩,⟨(R u29 Z1473 29),Z5280,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2283,(R Z6719 u24 24),Z2283,Z2283⟩⟩,⟨⟨Z276,Z3582,Z276,Z276⟩,⟨Z1033,Z4774,Z1033,Z1033⟩,⟨Z1753,Z5495,Z1753,Z1753⟩,⟨(R u113 Z2509 113),(R (R Z6917 u16 16) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z465,Z3813,Z465,Z465⟩,⟨Z1197,(R (R Z4963 u60 60) u124 124),Z1197,Z1197⟩,⟨Z1942,(R (R Z5690 u60 60) u124 124),Z1942,Z1942⟩,⟨(R Z2675 u124 124),(R Z7277 u128 128),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨Z575,(R (R Z4180 u60 60) u124 124),Z575,Z575⟩,⟨Z1360,Z5117,Z1360,Z1360⟩,⟨Z2170,(R (R Z6174 u16 16) u80 80),Z2170,Z2170⟩,⟨Z2879,(R (R Z7455 u16 16) u80 80),Z2879,Z2879⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3422,(R Z7842 u128 128),(R u65 Z127 65)⟩,⟨Z934,(R (R Z4543 u60 60) u124 124),Z934,Z934⟩,⟨(R u29 Z1506 29),Z5333,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2307 45),(R (R Z6783 u16 16) u80 80),(R u45 Z2307 45),(R u45 Z2307 45)⟩⟩,⟨⟨Z297,Z3633,Z297,Z297⟩,⟨(R u93 Z1088 93),Z4821,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u103 Z1797 103),Z5535,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u49 Z2527 49),(R Z6971 u24 24),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z498,Z3875,Z498,Z498⟩,⟨Z1241,Z5003,Z1241,Z1241⟩,⟨Z1975,(R (R Z5740 u60 60) u124 124),Z1975,Z1975⟩,⟨(R Z2756 u62 62),(R Z7336 u24 24),(R Z2756 u62 62),(R Z2756 u62 62)⟩⟩,⟨⟨Z607,Z4230,Z607,Z607⟩,⟨Z1394,(R (R Z5154 u60 60) u124 124),Z1394,Z1394⟩,⟨Z2187,(R (R Z6306 u16 16) u80 80),Z2187,Z2187⟩,⟨(R Z2970 u60 60),(R (R Z7484 u16 16) u80 80),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R u126 Z2990 126),Z7490,(R u1 Z10 1)⟩,⟨(R Z616 u80 80),(R (R Z4242 u60 60) u124 124),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1402,Z5172,Z1402,Z1402⟩,⟨Z2198,(R (R Z6322 u16 16) u80 80),Z2198,Z2198⟩⟩,⟨⟨Z141,Z3437,Z141,Z141⟩,⟨Z959,(R (R Z4579 u60 60) u124 124),Z959,Z959⟩,⟨(R u29 Z1556 29),Z5358,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2322 109),(R (R Z6791 u16 16) u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z306,Z3644,Z306,Z306⟩,⟨Z1114,Z4831,Z1114,Z1114⟩,⟨(R u103 Z1809 103),(R (R Z5548 u60 60) u124 124),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u49 Z2532 49),Z7017,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z503,Z4008,Z503,Z503⟩,⟨Z1248,Z5014,Z1248,Z1248⟩,⟨(R u104 (R u103 Z2010 103) 104),(R (R Z5771 u60 60) u124 124),(R u104 (R u103 Z2010 103) 104),(R u104 (R u103 Z2010 103) 104)⟩,⟨(R u126 Z2762 126),(R (R Z7398 u16 16) u80 80),(R u126 Z2762 126),(R u126 Z2762 126)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R u126 (R Z3205 u125 125) 126) u128 128),Z7582,(R u65 Z30 65)⟩,⟨(R (R Z718 u80 80) u94 94),Z4331,(R (R Z718 u80 80) u94 94),(R (R Z718 u80 80) u94 94)⟩,⟨Z1421,Z5217,Z1421,Z1421⟩,⟨Z2235,Z6378,Z2235,Z2235⟩⟩,⟨⟨Z176,Z3493,Z176,Z176⟩,⟨Z991,(R (R Z4698 u60 60) u124 124),Z991,Z991⟩,⟨(R (R Z1627 u16 16) u24 24),Z5419,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u126 (R u109 Z2361 109) 126),(R Z6820 u24 24),(R u126 (R u109 Z2361 109) 126),(R u126 (R u109 Z2361 109) 126)⟩⟩,⟨⟨(R u103 Z345 103),Z3719,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R Z1142 u94 94),(R (R Z4886 u60 60) u124 124),(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨Z1847,(R (R Z5605 u60 60) u124 124),Z1847,Z1847⟩,⟨(R u49 Z2587 49),(R (R Z7077 u16 16) u80 80),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z536,(R (R Z4110 u60 60) u124 124),Z536,Z536⟩,⟨Z1315,Z5060,Z1315,Z1315⟩,⟨(R u104 (R u103 Z2066 103) 104),(R (R Z5863 u60 60) u124 124),(R u104 (R u103 Z2066 103) 104),(R u104 (R u103 Z2066 103) 104)⟩,⟨(R u127 Z2815 127),(R (R Z7421 u16 16) u80 80),(R u127 Z2815 127),(R u127 Z2815 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3320,(R Z7654 u24 24),(R u65 Z63 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4388,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1456,Z5253,Z1456,Z1456⟩,⟨Z2260,Z6546,Z2260,Z2260⟩⟩,⟨⟨(R u65 Z227 65),Z3538,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1022,Z4754,Z1022,Z1022⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5459,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R (R (R Z2484 u80 80) u111 111) u128 128),(R Z6873 u128 128),(R (R (R Z2484 u80 80) u111 111) u128 128),(R (R (R Z2484 u80 80) u111 111) u128 128)⟩⟩,⟨⟨(R u104 Z398 104),Z3763,(R u104 Z398 104),(R u104 Z398 104)⟩,⟨Z1179,Z4930,Z1179,Z1179⟩,⟨(R u104 Z1863 104),Z5654,(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨Z2628,(R (R Z7191 u16 16) u80 80),Z2628,Z2628⟩⟩,⟨⟨Z560,Z4155,Z560,Z560⟩,⟨Z1342,Z5096,Z1342,Z1342⟩,⟨Z2150,Z6046,Z2150,Z2150⟩,⟨Z2840,(R (R Z7439 u16 16) u80 80),Z2840,Z2840⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3385,(R Z7796 u128 128),(R u1 Z100 1)⟩,⟨Z921,Z4496,Z921,Z921⟩,⟨(R u93 Z1489 93),Z5299,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R Z2293 u124 124),(R (R Z6749 u16 16) u80 80),(R Z2293 u124 124),(R Z2293 u124 124)⟩⟩,⟨⟨Z285,Z3594,Z285,Z285⟩,⟨Z1038,Z4788,Z1038,Z1038⟩,⟨Z1760,Z5510,Z1760,Z1760⟩,⟨(R u113 Z2514 113),(R (R Z6936 u16 16) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z482,Z3841,Z482,Z482⟩,⟨Z1229,(R (R Z4976 u60 60) u124 124),Z1229,Z1229⟩,⟨(R Z1948 u40 40),(R (R Z5702 u60 60) u124 124),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R Z2680 u124 124),(R (R (R Z7295 u16 16) u24 24) u80 80),(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨(R Z588 u16 16),Z4206,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1380,Z5127,Z1380,Z1380⟩,⟨Z2176,Z6210,Z2176,Z2176⟩,⟨(R u49 Z2895 49),(R (R Z7468 u16 16) u80 80),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z2999,(R Z7501 u24 24),(R u1 Z18 1)⟩,⟨(R u45 (R u29 Z637 29) 45),Z4258,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨Z1407,Z5179,Z1407,Z1407⟩,⟨Z2211,(R (R Z6338 u16 16) u80 80),Z2211,Z2211⟩⟩,⟨⟨Z158,Z3454,Z158,Z158⟩,⟨Z969,Z4603,Z969,Z969⟩,⟨(R u93 Z1580 93),Z5376,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2329,Z6795,Z2329,Z2329⟩⟩,⟨⟨Z329,Z3651,Z329,Z329⟩,⟨(R Z1119 u24 24),Z4840,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1820,(R (R Z5556 u60 60) u124 124),Z1820,Z1820⟩,⟨(R u113 Z2552 113),(R (R Z7038 u16 16) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z507,Z4030,Z507,Z507⟩,⟨Z1252,Z5024,Z1252,Z1252⟩,⟨(R u103 Z2019 103),Z5796,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2770,(R (R Z7404 u16 16) u80 80),Z2770,Z2770⟩⟩⟩,⟨⟨⟨Z35,(R u126 (R (R Z3209 u94 94) u125 125) 126),Z7616,Z35⟩,⟨(R Z722 u94 94),Z4352,(R Z722 u94 94),(R Z722 u94 94)⟩,⟨Z1430,Z5224,Z1430,Z1430⟩,⟨(R Z2240 u111 111),Z6422,(R Z2240 u111 111),(R Z2240 u111 111)⟩⟩,⟨⟨Z185,Z3500,Z185,Z185⟩,⟨Z998,(R (R Z4711 u60 60) u124 124),Z998,Z998⟩,⟨(R (R Z1632 u16 16) u24 24),(R (R Z5428 u60 60) u124 124),(R (R Z1632 u16 16) u24 24),(R (R Z1632 u16 16) u24 24)⟩,⟨(R u126 (R u109 Z2365 109) 126),Z6839,(R u126 (R u109 Z2365 109) 126),(R u126 (R u109 Z2365 109) 126)⟩⟩,⟨⟨Z354,Z3732,Z354,Z354⟩,⟨(R Z1147 u94 94),(R (R Z4898 u60 60) u124 124),(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨(R u104 Z1851 104),Z5618,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u49 Z2591 49),(R (R (R Z7081 u16 16) u80 80) u128 128),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z543,Z4123,Z543,Z543⟩,⟨Z1322,Z5068,Z1322,Z1322⟩,⟨(R u104 Z2075 104),Z5974,(R u104 Z2075 104),(R u104 Z2075 104)⟩,⟨(R u103 Z2819 103),(R (R (R Z7425 u16 16) u24 24) u80 80),(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3326,(R Z7671 u24 24),(R u65 Z67 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4402,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1463 u124 124),Z5262,(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨Z2270,Z6630,Z2270,Z2270⟩⟩,⟨⟨Z247,Z3566,Z247,Z247⟩,⟨Z1026,Z4758,Z1026,Z1026⟩,⟨Z1712,(R (R Z5470 u60 60) u124 124),Z1712,Z1712⟩,⟨(R u49 Z2496 49),(R Z6882 u128 128),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R u65 Z434 65),Z3773,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1183,Z4942,Z1183,Z1183⟩,⟨(R u109 (R u103 Z1899 103) 109),(R (R Z5669 u60 60) u124 124),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2651,(R (R Z7196 u16 16) u80 80),Z2651,Z2651⟩⟩,⟨⟨Z564,Z4170,Z564,Z564⟩,⟨Z1349,Z5104,Z1349,Z1349⟩,⟨Z2157,Z6078,Z2157,Z2157⟩,⟨Z2851,(R (R Z7444 u16 16) u80 80),Z2851,Z2851⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3394,Z7824,(R u1 Z104 1)⟩,⟨Z926,Z4515,Z926,Z926⟩,⟨(R u93 Z1494 93),(R (R Z5307 u60 60) u124 124),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2299 45),Z6766,(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨Z290,Z3614,Z290,Z290⟩,⟨Z1042,Z4800,Z1042,Z1042⟩,⟨Z1765,(R (R Z5518 u60 60) u124 124),Z1765,Z1765⟩,⟨(R u113 Z2518 113),(R (R Z6941 u16 16) u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z488,Z3850,Z488,Z488⟩,⟨Z1233,Z4985,Z1233,Z1233⟩,⟨Z1957,Z5720,Z1957,Z1957⟩,⟨(R u113 Z2714 113),(R (R Z7300 u16 16) u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z594,Z4214,Z594,Z594⟩,⟨Z1384,Z5139,Z1384,Z1384⟩,⟨Z2180,Z6238,Z2180,Z2180⟩,⟨(R u113 Z2927 113),(R (R Z7472 u16 16) u80 80),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u127 Z3038 127),Z7547,(R u65 Z22 65)⟩,⟨(R u109 (R u93 Z664 93) 109),Z4275,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1411,Z5197,Z1411,Z1411⟩,⟨Z2218,(R (R (R Z6346 u16 16) u80 80) u128 128),Z2218,Z2218⟩⟩,⟨⟨Z163,Z3460,Z163,Z163⟩,⟨Z979,(R (R Z4612 u60 60) u124 124),Z979,Z979⟩,⟨(R u93 Z1590 93),Z5385,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u45 Z2334 45),(R Z6806 u24 24),(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z334,Z3677,Z334,Z334⟩,⟨Z1125,Z4852,Z1125,Z1125⟩,⟨Z1827,(R (R Z5574 u60 60) u124 124),Z1827,Z1827⟩,⟨(R u113 Z2556 113),(R (R Z7068 u16 16) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z511,(R (R Z4039 u60 60) u124 124),Z511,Z511⟩,⟨(R u93 Z1286 93),(R (R Z5039 u60 60) u124 124),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u104 (R u103 Z2058 103) 104),(R (R Z5804 u60 60) u124 124),(R u104 (R u103 Z2058 103) 104),(R u104 (R u103 Z2058 103) 104)⟩,⟨(R u126 Z2775 126),(R (R (R Z7410 u16 16) u80 80) u128 128),(R u126 Z2775 126),(R u126 Z2775 126)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R u127 (R (R Z3260 u111 111) u125 125) 127) u128 128),(R Z7633 u24 24),(R u1 Z39 1)⟩,⟨(R Z747 u16 16),(R (R Z4360 u60 60) u124 124),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1441,Z5236,Z1441,Z1441⟩,⟨Z2244,Z6494,Z2244,Z2244⟩⟩,⟨⟨Z190,Z3506,Z190,Z190⟩,⟨Z1005,Z4736,Z1005,Z1005⟩,⟨(R (R (R Z1655 u80 80) u94 94) u128 128),Z5443,(R (R (R Z1655 u80 80) u94 94) u128 128),(R (R (R Z1655 u80 80) u94 94) u128 128)⟩,⟨Z2435,(R Z6847 u128 128),Z2435,Z2435⟩⟩,⟨⟨Z382,Z3738,Z382,Z382⟩,⟨Z1166,Z4912,Z1166,Z1166⟩,⟨(R u104 Z1855 104),Z5632,(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨(R u113 Z2605 113),Z7153,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z547,Z4140,Z547,Z547⟩,⟨Z1328,Z5083,Z1328,Z1328⟩,⟨(R u109 Z2110 109),Z6002,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u103 Z2823 103),(R (R (R Z7430 u16 16) u24 24) u80 80),(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3335,Z7735,(R u65 Z71 65)⟩,⟨Z900,(R (R Z4411 u60 60) u124 124),Z900,Z900⟩,⟨(R u29 Z1469 29),(R (R Z5274 u60 60) u124 124),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2277,Z6666,Z2277,Z2277⟩⟩,⟨⟨Z263,Z3575,Z263,Z263⟩,⟨Z1030,Z4771,Z1030,Z1030⟩,⟨Z1736,(R (R Z5478 u60 60) u124 124),Z1736,Z1736⟩,⟨(R u113 Z2506 113),Z6895,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u65 Z447 65),Z3799,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1193,Z4954,Z1193,Z1193⟩,⟨(R u109 (R u103 Z1912 103) 109),(R (R Z5677 u60 60) u124 124),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2667,(R Z7227 u24 24),Z2667,Z2667⟩⟩,⟨⟨Z569,Z4176,Z569,Z569⟩,⟨(R Z1356 u94 94),(R (R Z5112 u60 60) u124 124),(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨Z2164,(R Z6122 u24 24),Z2164,Z2164⟩,⟨(R u104 Z2872 104),(R (R Z7451 u16 16) u80 80),(R u104 Z2872 104),(R u104 Z2872 104)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3413,Z7833,(R u65 Z118 65)⟩,⟨Z931,Z4520,Z931,Z931⟩,⟨(R u29 Z1502 29),(R (R Z5324 u60 60) u124 124),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2304 45),(R (R Z6780 u16 16) u80 80),(R u45 Z2304 45),(R u45 Z2304 45)⟩⟩,⟨⟨Z294,Z3619,Z294,Z294⟩,⟨(R u93 Z1077 93),(R (R Z4810 u60 60) u124 124),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1789,Z5528,Z1789,Z1789⟩,⟨(R u49 Z2524 49),(R (R (R Z6945 u16 16) u80 80) u128 128),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z495,Z3861,Z495,Z495⟩,⟨Z1238,Z4997,Z1238,Z1238⟩,⟨(R u104 Z1966 104),(R (R Z5735 u60 60) u124 124),(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨Z2744,(R (R (R Z7306 u16 16) u80 80) u128 128),Z2744,Z2744⟩⟩,⟨⟨Z601,Z4220,Z601,Z601⟩,⟨Z1390,Z5144,Z1390,Z1390⟩,⟨Z2184,(R (R (R Z6301 u16 16) u24 24) u80 80),Z2184,Z2184⟩,⟨(R Z2942 u125 125),(R (R (R Z7478 u16 16) u80 80) u128 128),(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3049 u124 124),(R Z7567 u24 24),(R u65 Z26 65)⟩,⟨(R Z694 u16 16),Z4314,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1415,Z5209,Z1415,Z1415⟩,⟨Z2225,Z6358,Z2225,Z2225⟩⟩,⟨⟨Z167,Z3467,Z167,Z167⟩,⟨Z985,(R (R Z4663 u60 60) u124 124),Z985,Z985⟩,⟨(R u127 (R u93 Z1594 93) 127),Z5408,(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨(R u109 Z2357 109),Z6813,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨(R u103 Z341 103),Z3710,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1133,(R (R Z4865 u60 60) u124 124),Z1133,Z1133⟩,⟨Z1834,Z5593,Z1834,Z1834⟩,⟨(R u49 Z2576 49),(R (R Z7072 u16 16) u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z522,Z4062,Z522,Z522⟩,⟨Z1304,(R (R Z5048 u60 60) u124 124),Z1304,Z1304⟩,⟨(R u104 (R u103 Z2062 103) 104),(R (R Z5844 u60 60) u124 124),(R u104 (R u103 Z2062 103) 104),(R u104 (R u103 Z2062 103) 104)⟩,⟨(R u126 Z2780 126),(R (R Z7414 u16 16) u80 80),(R u126 Z2780 126),(R u126 Z2780 126)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z3285 u60 60) u62 62) u63 63),(R Z7640 u24 24),(R u1 Z43 1)⟩,⟨(R (R Z772 u80 80) u111 111),Z4379,(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,⟨Z1447,(R (R Z5244 u60 60) u124 124),Z1447,Z1447⟩,⟨Z2251,Z6533,Z2251,Z2251⟩⟩,⟨⟨Z194,Z3531,Z194,Z194⟩,⟨Z1018,Z4744,Z1018,Z1018⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5451 u60 60) u124 124),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R (R Z2459 u16 16) u40 40),Z6863,(R (R Z2459 u16 16) u40 40),(R (R Z2459 u16 16) u40 40)⟩⟩,⟨⟨(R u104 Z389 104),Z3759,(R u104 Z389 104),(R u104 Z389 104)⟩,⟨(R Z1172 u24 24),Z4922,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1859,(R (R Z5640 u60 60) u124 124),Z1859,Z1859⟩,⟨(R u113 Z2615 113),(R Z7187 u128 128),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z555,Z4147,Z555,Z555⟩,⟨Z1335,Z5089,Z1335,Z1335⟩,⟨(R u109 Z2122 109),(R Z6026 u128 128),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u127 (R u103 Z2830 103) 127),(R (R Z7434 u16 16) u80 80),(R u127 (R u103 Z2830 103) 127),(R u127 (R u103 Z2830 103) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3352,(R Z7758 u128 128),(R u1 Z90 1)⟩,⟨Z906,(R (R Z4458 u60 60) u124 124),Z906,Z906⟩,⟨(R u29 Z1474 29),(R (R Z5282 u60 60) u124 124),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2286,Z6726,Z2286,Z2286⟩⟩,⟨⟨Z281,Z3585,Z281,Z281⟩,⟨Z1034,Z4775,Z1034,Z1034⟩,⟨Z1755,(R (R Z5496 u60 60) u124 124),Z1755,Z1755⟩,⟨(R u113 Z2510 113),(R (R Z6932 u16 16) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z471,Z3818,Z471,Z471⟩,⟨Z1198,Z4968,Z1198,Z1198⟩,⟨Z1943,Z5693,Z1943,Z1943⟩,⟨(R Z2676 u124 124),Z7278,(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨Z579,Z4190,Z579,Z579⟩,⟨Z1362,Z5118,Z1362,Z1362⟩,⟨Z2171,Z6178,Z2171,Z2171⟩,⟨(R u104 Z2882 104),(R (R Z7456 u16 16) u80 80),(R u104 Z2882 104),(R u104 Z2882 104)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3424,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z936,(R (R Z4544 u60 60) u124 124),Z936,Z936⟩,⟨(R u29 Z1508 29),Z5335,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2312 45),(R (R Z6784 u16 16) u80 80),(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨Z298,Z3637,Z298,Z298⟩,⟨Z1091,(R (R Z4823 u60 60) u124 124),Z1091,Z1091⟩,⟨(R u103 Z1798 103),Z5536,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u49 Z2528 49),(R Z6975 u24 24),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z499,Z3881,Z499,Z499⟩,⟨Z1242,Z5005,Z1242,Z1242⟩,⟨(R u104 (R u103 Z2004 103) 104),Z5743,(R u104 (R u103 Z2004 103) 104),(R u104 (R u103 Z2004 103) 104)⟩,⟨Z2757,Z7346,Z2757,Z2757⟩⟩,⟨⟨Z611,Z4234,Z611,Z611⟩,⟨Z1395,Z5158,Z1395,Z1395⟩,⟨Z2188,(R (R Z6309 u16 16) u80 80),Z2188,Z2188⟩,⟨(R Z2971 u62 62),(R (R (R Z7485 u16 16) u80 80) u128 128),(R Z2971 u62 62),(R Z2971 u62 62)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34937 ok34937)

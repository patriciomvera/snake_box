import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H4_R1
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
private def s24586 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 10940022812) (lf 57349) (lf 57349)) (node (lf 7046750245) (lf 900814488306450476) (lf 7046750245) (lf 7046750245)) (node (lf 128106595147913) (lf 6789140490831622602772) (lf 128106595147913) (lf 128106595147913)) (lf 13429788191944845590604)) (node (node (lf 110510650499207) (lf 963877534318641198) (lf 110510650499207) (lf 110510650499207)) (node (lf 4362461229) (lf 1130493675550572552) (lf 4362461229) (lf 4362461229)) (node (lf 53331750395977) (lf 8781695104366632828964) (lf 53331750395977) (lf 53331750395977)) (lf 16577880247)) (node (node (lf 711647915559436422) (lf 954842294161932304) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 9076626847213796245654) (lf 891802894427799588) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 9076798001593970114710) (lf 3162391)) (node (node (lf 118209782145159) (lf 12214452278) (lf 118209782145159) (lf 118209782145159)) (node (lf 46734412161093) (lf 1108015261108060268) (lf 46734412161093) (lf 46734412161093)) (lf 1892581) (lf 3539291))) (node (node (node (lf 1138823) (lf 12214255651) (lf 1138823) (lf 1138823)) (node (lf 3154485291) (lf 954858784151830574) (lf 3154485291) (lf 3154485291)) (node (lf 1663051) (lf 6125057705276382412822) (lf 1663051) (lf 1663051)) (lf 61029808201775)) (node (node (lf 1155085) (lf 117660831105102) (lf 1155085) (lf 1155085)) (node (lf 16308920467) (lf 1130494775330652172) (lf 16308920467) (lf 16308920467)) (node (lf 16309215443) (lf 7969885260326791331908) (lf 16309215443) (lf 16309215443)) (lf 16443580601)) (node (node (lf 114908697059465) (lf 95668115193886) (lf 114908697059465) (lf 114908697059465)) (node (lf 1564851) (lf 1130533259983028262) (lf 1564851) (lf 1564851)) (lf 1810635) (lf 3326251)) (node (node (lf 10537312397) (lf 116561655005256) (lf 10537312397) (lf 10537312397)) (node (lf 8412670170696942895236) (lf 7969822176946659196936) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 16443580645) (lf 3260777))) (node (node (node (lf 4630814725) (lf 14362001443) (lf 4630814725) (lf 4630814725)) (node (lf 103915460010125) (lf 98964502741044) (lf 103915460010125) (lf 103915460010125)) (node (lf 12248998395249496195084) (lf 8560036937906308562980) (lf 12248998395249496195084) (lf 12248998395249496195084)) (lf 7986913395)) (node (node (lf 95117487743109) (lf 112159850332176) (lf 95117487743109) (lf 95117487743109)) (node (lf 101716973625493) (lf 1130512367651176462) (lf 101716973625493) (lf 101716973625493)) (node (lf 134704738771141) (lf 9076861052532334362712) (lf 134704738771141) (lf 134704738771141)) (lf 69826975227999)) (node (node (lf 7748434236364146507923) (lf 109962706092076) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 8389107765) (lf 1130522266879852612) (lf 8389107765) (lf 8389107765)) (lf 6510338127) (lf 3227973)) (node (node (lf 1294480) (lf 117661971955796) (lf 1294480) (lf 1294480)) (node (lf 963880284776317062) (lf 7969633027961332547596) (lf 963880284776317062) (lf 963880284776317062)) (lf 7986798631) (lf 3211639))) (node (node (node (lf 4764852231) (lf 878297595318222876) (lf 4764852231) (lf 4764852231)) (node (lf 25841409253391) (lf 918844280381472840) (lf 25841409253391) (lf 25841409253391)) (node (lf 44535523139599) (lf 9076680879959936892964) (lf 44535523139599) (lf 44535523139599)) (lf 16443662517)) (node (node (lf 43433863553039) (lf 819734302253563920) (lf 43433863553039) (lf 43433863553039)) (node (lf 65424633258007) (lf 1130494776001740822) (lf 65424633258007) (lf 65424633258007)) (lf 65426915254343) (lf 3482023)) (node (node (lf 954862087519248530) (lf 11677728814) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 8523341871) (lf 1044949471014486096) (lf 8523341871) (lf 8523341871)) (lf 193520556769360) (lf 3178833)) (node (node (lf 1026919682631049378) (lf 85770228989980) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 57729796874309) (lf 6125057700878335901710) (lf 57729796874309) (lf 57729796874309)) (lf 15638257865) (lf 3408255)))) (node (node (node (node (lf 548869) (lf 10940039198) (lf 548869) (lf 548869)) (node (lf 3825524745) (lf 94566322126892) (lf 3825524745) (lf 3825524745)) (node (lf 128107668906181) (lf 8781388850795878055956) (lf 128107668906181) (lf 128107668906181)) (lf 15906726061)) (node (node (lf 900799099506311300) (lf 98966986276916) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 4362461201) (lf 1130512367248523272) (lf 4362461201) (lf 4362461201)) (node (lf 14027432137) (lf 8560118003799113007142) (lf 14027432137) (lf 14027432137)) (lf 1112522164304265398)) (node (node (lf 1187857) (lf 98966515908636) (lf 1187857) (lf 1187857)) (node (lf 35737953558581) (lf 1130522264732368932) (lf 35737953558581) (lf 35737953558581)) (lf 53332287332425) (lf 3391773)) (node (node (lf 963870385950048390) (lf 12214829110) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 97926681115941660810297348) (lf 7969624018563054534664) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 1990887) (lf 3490145))) (node (node (node (lf 1204363) (lf 548928) (lf 1204363) (lf 1204363)) (node (lf 15772000427) (lf 900815588220796974) (lf 15772000427) (lf 15772000427)) (node (lf 13758980235) (lf 7674584207470803320854) (lf 13758980235) (lf 13758980235)) (lf 16040911023)) (node (node (lf 42333143965709) (lf 116561319788628) (lf 42333143965709) (lf 42333143965709)) (node (lf 64325255864371) (lf 1130517865075179532) (lf 64325255864371) (lf 64325255864371)) (node (lf 1744981) (lf 9076734940747651481668) (lf 1744981) (lf 1744981)) (lf 1777849)) (node (node (lf 14026940557) (lf 109961766567966) (lf 14026940557) (lf 14026940557)) (node (lf 2056371) (lf 1130511270958104632) (lf 2056371) (lf 2056371)) (lf 2056415) (lf 3391803)) (node (node (lf 8117414155484147122316) (lf 13422805064) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 56630687948871) (lf 7969876220142187741192) (lf 56630687948871) (lf 56630687948871)) (lf 15906676901) (lf 3309933))) (node (node (node (lf 13221568645) (lf 786467) (lf 13221568645) (lf 13221568645)) (node (lf 1062952877763674276) (lf 918834384642506806) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 130306155323589) (lf 7231952429390097743908) (lf 130306155323589) (lf 130306155323589)) (lf 16443662515)) (node (node (lf 112711552868493) (lf 9664462864) (lf 112711552868493) (lf 112711552868493)) (node (lf 134702322458773) (lf 1071941932995690510) (lf 134702322458773) (lf 134702322458773)) (lf 134705007206549) (lf 14093884496544365527102)) (node (node (lf 29139004465157) (lf 117659287601196) (lf 29139004465157) (lf 29139004465157)) (node (lf 12685058221) (lf 1130537660042870852) (lf 12685058221) (lf 12685058221)) (lf 8523604055) (lf 3162439)) (node (node (lf 352291) (lf 14362083414) (lf 352291) (lf 352291)) (node (lf 1646665) (lf 6789140486433576091660) (lf 1646665) (lf 1646665)) (lf 15638257863) (lf 3309943))) (node (node (node (lf 9597689991) (lf 954870333855924252) (lf 9597689991) (lf 9597689991)) (node (lf 131403384971431) (lf 963880279742267464) (lf 131403384971431) (lf 131403384971431)) (node (lf 61028331806735) (lf 8707755005684329529380) (lf 61028331806735) (lf 61028331806735)) (lf 134705544077493)) (node (node (lf 81604190059559036492267526) (lf 918813493921579024) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 93696104730989123407757334) (lf 1130517865746268182) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 65426781003799) (lf 3211529)) (node (node (lf 30238650327059) (lf 12080119860) (lf 30238650327059) (lf 30238650327059)) (node (lf 12819226783) (lf 1130537660848177232) (lf 12819226783) (lf 12819226783)) (lf 827459) (lf 3293523)) (node (node (lf 1368103) (lf 954848891231698972) (lf 1368103) (lf 1368103)) (node (lf 57729259970569) (lf 7674584203072756809742) (lf 57729259970569) (lf 57729259970569)) (lf 15638241481) (lf 3539327)))) (node (node (node (node (lf 548875) (lf 11543273516) (lf 548875) (lf 548875)) (node (lf 303113) (lf 810743598760230958) (lf 303113) (lf 303113)) (node (lf 128107132035209) (lf 8560117993903508357140) (lf 128107132035209) (lf 128107132035209)) (lf 15906480301)) (node (node (lf 1138699) (lf 109964250021960) (lf 1138699) (lf 1138699)) (node (lf 532497) (lf 1130533257969762312) (lf 532497) (lf 532497)) (node (lf 114912656949392) (lf 7674728341350577111096) (lf 114912656949392) (lf 114912656949392)) (lf 2023609)) (node (node (lf 5435957263) (lf 112160655638556) (lf 5435957263) (lf 5435957263)) (node (lf 12416630964) (lf 1130537657895387172) (lf 12416630964) (lf 12416630964)) (lf 119311441764553) (lf 3359007)) (node (node (lf 1286299) (lf 639040) (lf 1286299) (lf 1286299)) (node (lf 125908377215173) (lf 7305577260705321746440) (lf 125908377215173) (lf 125908377215173)) (lf 1876069) (lf 3195235))) (node (node (node (lf 7158066364012550996100) (lf 13423370312) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3020251149) (lf 954858784151945262) (lf 3020251149) (lf 3020251149)) (node (lf 59928820162635) (lf 9076536757075279380502) (lf 59928820162635) (lf 59928820162635)) (lf 1958121)) (node (node (lf 81000833945388945089052676) (lf 85771570872336) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 64325255864341) (lf 1130537656284774412) (lf 64325255864341) (lf 64325255864341)) (node (lf 64327403610181) (lf 8560226107782356140102) (lf 64327403610181) (lf 64327403610181)) (lf 1024123)) (node (node (lf 1543675923) (lf 117658348077086) (lf 1543675923) (lf 1543675923)) (node (lf 9224227824150015983770) (lf 1130531062167699512) (lf 9224227824150015983770) (lf 9224227824150015983770)) (lf 2056395) (lf 3375425)) (node (node (lf 10671546511) (lf 13690994764) (lf 10671546511) (lf 10671546511)) (node (lf 98530627489893313900199942) (lf 8560181037701221892104) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 1892455) (lf 3285391))) (node (node (node (lf 11074183301) (lf 1335420) (lf 11074183301) (lf 11074183301)) (node (lf 1062952877763625100) (lf 954875276826345536) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 130305886822541) (lf 8560118002699601379364) (lf 130305886822541) (lf 130305886822541)) (lf 2007157)) (node (node (lf 112711552966797) (lf 711647911196475408) (lf 112711552966797) (lf 112711552966797)) (node (lf 9002839869819446395028) (lf 1130494775867523092) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 9003002018649834406036) (lf 3219847)) (node (node (lf 117108525670547) (lf 98967723868206) (lf 117108525670547) (lf 117108525670547)) (node (lf 1564735) (lf 1130522267014070342) (lf 1564735) (lf 1564735)) (lf 8523603999) (lf 3293511)) (node (node (lf 1400995) (lf 1032288) (lf 1400995) (lf 1400995)) (node (lf 40136939708425) (lf 7969732107153134878732) (lf 40136939708425) (lf 40136939708425)) (lf 16040911015) (lf 3219847))) (node (node (node (lf 10134610055) (lf 107212987432990) (lf 10134610055) (lf 10134610055)) (node (lf 131403384938639) (lf 117656200593486) (lf 131403384938639) (lf 131403384938639)) (node (lf 100949364644900102929465414) (lf 7969930278730879074340) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 69826975162455)) (node (node (lf 81605370723245044590043142) (lf 7527172381168909221904) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 135802102669479) (lf 1130538756467507222) (lf 135802102669479) (lf 135802102669479)) (lf 119311441649815) (lf 3244301)) (node (node (lf 10256777044238822162438) (lf 116560312827956) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 581699) (lf 1130537661385048152) (lf 581699) (lf 581699)) (lf 843843) (lf 3178841)) (node (node (lf 127005338427527) (lf 963857187447767070) (lf 127005338427527) (lf 127005338427527)) (node (lf 57730333745161) (lf 8781388847497343172622) (lf 57730333745161) (lf 57730333745161)) (lf 16040943819) (lf 9664225296)))) (node (node (node (node (lf 1138821) (lf 11677491246) (lf 1138821) (lf 1138821)) (node (lf 860217) (lf 7896026214343152943150) (lf 860217) (lf 860217)) (node (lf 8560226109437932765320) (lf 7674737328758622568468) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 69826438324303)) (node (node (lf 9597722763) (lf 112163273048140) (lf 9597722763) (lf 9597722763)) (node (lf 12148170899) (lf 1130484879725854732) (lf 12148170899) (lf 12148170899)) (node (lf 102158438002440724053245970) (lf 8560226100085774745656) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 2007273)) (node (node (lf 5435957257) (lf 10469769244) (lf 5435957257) (lf 5435957257)) (node (lf 1564861) (lf 1130512369261789222) (lf 1564861) (lf 1564861)) (lf 119311374647496) (lf 3162407)) (node (node (lf 1286173) (lf 1015872) (lf 1286173) (lf 1286173)) (node (lf 125908377182341) (lf 7969732104954111623176) (lf 125908377182341) (lf 125908377182341)) (lf 7852630117) (lf 3342691))) (node (node (node (lf 4630585349) (lf 639043) (lf 4630585349) (lf 4630585349)) (node (lf 7315234853) (lf 819754096684089396) (lf 7315234853) (lf 7315234853)) (node (lf 44535388872717) (lf 7231871364596804927524) (lf 44535388872717) (lf 44535388872717)) (lf 15906709713)) (node (node (lf 112709673787531) (lf 98965710602256) (lf 112709673787531) (lf 112709673787531)) (node (lf 99517816152213) (lf 1130493675953225742) (lf 99517816152213) (lf 99517816152213)) (node (lf 12544308436063486509076) (lf 8560262142076933308496) (lf 12544308436063486509076) (lf 12544308436063486509076)) (lf 68727329366077)) (node (node (lf 12013707411) (lf 95669054717996) (lf 12013707411) (lf 12013707411)) (node (lf 4362575901) (lf 1130538758749208632) (lf 4362575901) (lf 4362575901)) (lf 14832738461) (lf 3522881)) (node (node (lf 14966579343) (lf 14362001486) (lf 14966579343) (lf 14966579343)) (node (lf 127008023060679) (lf 9076770936559321677832) (lf 127008023060679) (lf 127008023060679)) (lf 7047274535) (lf 3195253))) (node (node (node (lf 1543577607) (lf 1335422) (lf 1543577607) (lf 1543577607)) (node (lf 7449468971) (lf 8322138176) (lf 7449468971) (lf 7449468971)) (node (lf 8707854109071898132620) (lf 7969876235535350530084) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 68727329169461)) (node (node (lf 7527046286980775231620) (lf 783705508321542160) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 31339772796951) (lf 1130522263658627092) (lf 31339772796951) (lf 31339772796951)) (lf 1761367) (lf 3293443)) (node (node (lf 117110136348821) (lf 112161863598126) (lf 117110136348821) (lf 117110136348821)) (node (lf 8523358271) (lf 1130537660177088582) (lf 8523358271) (lf 8523358271)) (lf 1585320401457315920) (lf 3457357)) (node (node (lf 99517413499013) (lf 810733701276532764) (lf 99517413499013) (lf 99517413499013)) (node (lf 57730333745223) (lf 9076861010750892507148) (lf 57730333745223) (lf 57730333745223)) (lf 9076870068535266164902) (lf 3506557))) (node (node (node (lf 13355901063) (lf 900827139401121836) (lf 13355901063) (lf 13355901063)) (node (lf 1071961176664260750) (lf 1130480481410842632) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 53331750412365) (lf 9076734923155465437220) (lf 53331750412365) (lf 53331750412365)) (lf 13798732086116386258998)) (node (node (lf 96216999387271) (lf 7896125277042280857616) (lf 96216999387271) (lf 96216999387271)) (node (lf 135801968320663) (lf 882795697320525860) (lf 135801968320663) (lf 135801968320663)) (lf 8191327264458147414166) (lf 3260687)) (node (node (lf 118209782145171) (lf 12080627764) (lf 118209782145171) (lf 118209782145171)) (node (lf 1630403) (lf 1130537662458789992) (lf 1630403) (lf 1630403)) (lf 942147) (lf 3342681)) (node (node (lf 1035927981061849222) (lf 7379481350381815316524) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 128107132035271) (lf 7969930266636251168782) (lf 128107132035271) (lf 128107132035271)) (lf 68726792478765) (lf 954870333050617872))))) (node (node (node (node (node (lf 90117) (lf 10469531676) (lf 90117) (lf 90117)) (node (lf 466983) (lf 94564442964012) (lf 466983) (lf 466983)) (node (lf 119311039013061) (lf 7231862348601457147924) (lf 119311039013061) (lf 119311039013061)) (lf 13429788191944845590572)) (node (node (lf 110510650499205) (lf 95668451147822) (lf 110510650499205) (lf 110510650499205)) (node (lf 3154485265) (lf 1130494775062216712) (lf 3154485265) (lf 3154485265)) (node (lf 53331750395921) (lf 9076843009546522525732) (lf 53331750395921) (lf 53331750395921)) (lf 16577781975)) (node (node (lf 783705509597364358) (lf 86871887822876) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 9076653869361651826838) (lf 1130512369127571492) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 1777753) (lf 3277079)) (node (node (lf 819742003734659206) (lf 116560447045686) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 97926681115943860034904130) (lf 1130538762238869612) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (lf 1990885) (lf 3318163))) (node (node (node (lf 1204359) (lf 13087719478) (lf 1204359) (lf 1204359)) (node (lf 90068884478223274941366282) (lf 95663954591790) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5302231115) (lf 6789140491931134230550) (lf 5302231115) (lf 5302231115)) (lf 69826438094895)) (node (node (lf 24740957888523) (lf 13087014990) (lf 24740957888523) (lf 24740957888523)) (node (lf 8929043885775664726162) (lf 1130504670935449612) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 14430134419) (lf 8560181070686570725444) (lf 14430134419) (lf 14430134419)) (lf 16443449529)) (node (node (lf 14026940559) (lf 98966650126366) (lf 14026940559) (lf 14026940559)) (node (lf 1564843) (lf 1130534359494672422) (lf 1564843) (lf 1564843)) (lf 2056413) (lf 3277107)) (node (node (lf 12684861589) (lf 117661166649416) (lf 12684861589) (lf 12684861589)) (node (lf 8412670172895966150788) (lf 8560117987306438590472) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 15638241477) (lf 3309929))) (node (node (node (lf 9463472261) (lf 14362632278) (lf 9463472261) (lf 9463472261)) (node (lf 130304812884133) (lf 918833288352202804) (lf 130304812884133) (lf 130304812884133)) (node (lf 12249124497688531386380) (lf 8707610890496253411364) (lf 12249124497688531386380) (lf 12249124497688531386380)) (lf 7852679251)) (node (node (lf 112709673787525) (lf 9664315408) (lf 112709673787525) (lf 112709673787525)) (node (lf 134702591025317) (lf 1130517865209397262) (lf 134702591025317) (lf 134702591025317)) (node (lf 119311307415701) (lf 9076861061328427384936) (lf 119311307415701) (lf 119311307415701)) (lf 69826975227967)) (node (node (lf 1220629) (lf 112161729380396) (lf 1220629) (lf 1220629)) (node (lf 4094009373) (lf 1130531062973005892) (lf 4094009373) (lf 4094009373)) (lf 8523620447) (lf 3260741)) (node (node (lf 1278096) (lf 14227865684) (lf 1278096) (lf 1278096)) (node (lf 1035937878814244998) (lf 6789068428839538032652) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 6912794663) (lf 3228023))) (node (node (node (lf 2617434119) (lf 878300893853155356) (lf 2617434119) (lf 2617434119)) (node (lf 34637770711055) (lf 7822338331533634011208) (lf 34637770711055) (lf 34637770711055)) (node (lf 61028331806791) (lf 7674737337554715590692) (lf 61028331806791) (lf 61028331806791)) (lf 16443547861)) (node (node (lf 43432789794827) (lf 7822239221555506102288) (lf 43432789794827) (lf 43432789794827)) (node (lf 65424633159703) (lf 1130504671606538262) (lf 65424633159703) (lf 65424633159703)) (lf 48934106488855) (lf 3514795)) (node (node (lf 954862087049461892) (lf 11677958190) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 8523341855) (lf 1130531063778312272) (lf 8523341855) (lf 8523341855)) (lf 843877) (lf 3211601)) (node (node (lf 1026915284114751620) (lf 7896107269240841109532) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 44535120437257) (lf 6789140487533087719438) (lf 44535120437257) (lf 44535120437257)) (lf 15638257865) (lf 3441023)))) (node (node (node (node (lf 90119) (lf 10603749406) (lf 90119) (lf 90119)) (node (lf 7046897703) (lf 94566456492076) (lf 7046897703) (lf 7046897703)) (node (lf 119310502109321) (lf 7231952420594004721684) (lf 119310502109321) (lf 119310502109321)) (lf 130307900154029)) (node (node (lf 109960357789828) (lf 100066497904694) (lf 109960357789828) (lf 109960357789828)) (node (lf 532525) (lf 1130517864806744072) (lf 532525) (lf 532525)) (node (lf 114912724066449) (lf 8560262118987189125158) (lf 114912724066449) (lf 114912724066449)) (lf 2023669)) (node (node (lf 1140973581) (lf 100066027552796) (lf 1140973581) (lf 1140973581)) (node (lf 4362543159) (lf 1130531060825522212) (lf 4362543159) (lf 4362543159)) (lf 12691792317210438565960) (lf 3473693)) (node (node (lf 963870386419851398) (lf 12214845494) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 117111747322053) (lf 7674485120582419595272) (lf 117111747322053) (lf 117111747322053)) (lf 1892547) (lf 3514795))) (node (node (node (lf 1597579) (lf 1597504) (lf 1597579) (lf 1597579)) (node (lf 11745452171) (lf 7822320302841473335342) (lf 11745452171) (lf 11745452171)) (node (lf 15772246155) (lf 7969732112650693017622) (lf 15772246155) (lf 15772246155)) (lf 131407344877742)) (node (node (lf 42333143932933) (lf 117660831432790) (lf 42333143932933) (lf 42333143932933)) (node (lf 64324987412501) (lf 1130531059214909452) (lf 64324987412501) (lf 64324987412501)) (node (lf 48933972369429) (lf 8560262135479863541828) (lf 48933972369429) (lf 48933972369429)) (lf 15638143161)) (node (node (lf 14026940553) (lf 112160789856286) (lf 14026940553) (lf 14026940553)) (node (lf 1400987) (lf 1130512370469748792) (lf 1400987) (lf 1400987)) (lf 1826971) (lf 3506491)) (node (node (lf 1302559) (lf 13690847308) (lf 1302559) (lf 1302559)) (node (lf 47834057990151) (lf 8560172030501967134728) (lf 47834057990151) (lf 47834057990151)) (lf 16443547845) (lf 3162479))) (node (node (node (lf 10000375941) (lf 786499) (lf 10000375941) (lf 10000375941)) (node (lf 1062944631225090188) (lf 100063880151094) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 114912724033677) (lf 7305739405685070168100) (lf 114912724033677) (lf 114912724033677)) (lf 16577880275)) (node (node (lf 95118293049477) (lf 9664692240) (lf 95118293049477) (lf 95118293049477)) (node (lf 6936804533563976614036) (lf 1130534357884059662) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 134704470204565) (lf 3162371)) (node (node (lf 46732801187861) (lf 11543511084) (lf 46732801187861) (lf 46732801187861)) (node (lf 12685058205) (lf 1130538759554515012) (lf 12685058205) (lf 12685058205)) (lf 6376054815) (lf 3211591)) (node (node (lf 417827) (lf 14362312790) (lf 417827) (lf 417827)) (node (lf 44535120453701) (lf 7231862344203410636812) (lf 44535120453701) (lf 44535120453701)) (lf 15638257831) (lf 3342711))) (node (node (node (lf 10134560903) (lf 107212853706780) (lf 10134560903) (lf 10134560903)) (node (lf 131403384971407) (lf 963880279876485192) (lf 131403384971407) (lf 131403384971407)) (node (lf 61028197556295) (lf 8781541981979301953572) (lf 61028197556295) (lf 61028197556295)) (lf 1103514964915290292)) (node (node (lf 81605370651179753903570950) (lf 79170072215568) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 101717107957927) (lf 1130522263792844822) (lf 101717107957927) (lf 101717107957927)) (lf 65426780905495) (lf 3326217)) (node (node (lf 47830836371475) (lf 109963242962996) (lf 47830836371475) (lf 47830836371475)) (node (lf 1441187619047702584) (lf 1130538760359821392) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 827427) (lf 3342675)) (node (node (lf 88859811120685952352403462) (lf 963856090620674076) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 57730333810761) (lf 7969732108252646506510) (lf 57730333810761) (lf 57730333810761)) (lf 1908937) (lf 1597475)))) (node (node (node (node (lf 286739) (lf 13087637548) (lf 286739) (lf 286739)) (node (lf 860197) (lf 819750793988456494) (lf 860197) (lf 860197)) (node (lf 128107668906121) (lf 7305793440084505690132) (lf 128107668906121) (lf 128107668906121)) (lf 130307497500845)) (node (node (lf 1006739467) (lf 112163272900684) (lf 1006739467) (lf 1006739467)) (node (lf 3691421747) (lf 1130534357481406472) (lf 3691421747) (lf 3691421747)) (node (lf 5839167571) (lf 7969876246530466807864) (lf 5839167571) (lf 5839167571)) (lf 16577798361)) (node (node (lf 1140957193) (lf 10469621788) (lf 1140957193) (lf 1140957193)) (node (lf 516147) (lf 1130538757407031332) (lf 516147) (lf 516147)) (lf 14564384981) (lf 3408159)) (node (node (lf 1302683) (lf 14227767360) (lf 1302683) (lf 1302683)) (node (lf 117111478853765) (lf 7674512142180183867400) (lf 117111478853765) (lf 117111478853765)) (lf 7315726437) (lf 3228003))) (node (node (node (lf 1089541) (lf 13691543628) (lf 1089541) (lf 1089541)) (node (lf 7315234859) (lf 95665967972398) (lf 7315234859) (lf 7315234859)) (node (lf 59928551710789) (lf 7969930271034297679894) (lf 59928551710789) (lf 59928551710789)) (lf 16040927441)) (node (node (lf 81000834017446539126980612) (lf 86871082516496) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 64324987297813) (lf 1130538755796418572) (lf 64324987297813) (lf 64324987297813)) (node (lf 48933972254741) (lf 8560262136579375169606) (lf 48933972254741) (lf 48933972254741)) (lf 1040507)) (node (node (lf 3422724115) (lf 10603986974) (lf 3422724115) (lf 3422724115)) (node (lf 1548349) (lf 1130533261190987832) (lf 1548349) (lf 1548349)) (lf 9224371956932425629850) (lf 3408193)) (node (node (lf 12819095703) (lf 13691224140) (lf 12819095703) (lf 12819095703)) (node (lf 98531217785703672605851654) (lf 7969930263337716285448) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 7449944167) (lf 3309935))) (node (node (node (lf 13221666949) (lf 1015875) (lf 13221666949) (lf 13221666949)) (node (lf 1433647) (lf 116553870327872) (lf 1433647) (lf 1433647)) (node (lf 8707854109071898132676) (lf 8781478931584518651940) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 68727329415253)) (node (node (lf 7526974222789667537028) (lf 783705504295010320) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 9002857884217955877012) (lf 1130504671472320532) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 9002984002601856041108) (lf 3227907)) (node (node (lf 117110136283283) (lf 100067235512366) (lf 117110136283283) (lf 117110136283283)) (node (lf 4362592311) (lf 1130531063107223622) (lf 4362592311) (lf 4362592311)) (lf 14967038111) (lf 3342663)) (node (node (lf 1466531) (lf 1032316) (lf 1466531) (lf 1466531)) (node (lf 48933703852103) (lf 8560027917512914272268) (lf 48933703852103) (lf 48933703852103)) (lf 16577781959) (lf 3375485))) (node (node (node (lf 11208351879) (lf 918841536971112478) (lf 11208351879) (lf 11208351879)) (node (lf 855780147877691534) (lf 963886876946251860) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 100948774286038799349235726) (lf 8560226089090658467876) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 69826975162423)) (node (node (lf 87420906365067) (lf 900799095546380304) (lf 87420906365067) (lf 87420906365067)) (node (lf 135802102669463) (lf 747687708499165220) (lf 135802102669463) (lf 135802102669463)) (lf 135804116164807) (lf 3162383)) (node (node (lf 84023517546408279781031942) (lf 117659824472116) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 614467) (lf 1130538760896692312) (lf 614467) (lf 614467)) (lf 843811) (lf 3211609)) (node (node (lf 819750800901554310) (lf 918821190637289502) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 114912455614661) (lf 9002749776382260445198) (lf 114912455614661) (lf 114912455614661)) (lf 9224444023324234301610) (lf 13087408144)))) (node (node (node (node (lf 1204357) (lf 13087653934) (lf 1204357) (lf 1204357)) (node (lf 860169) (lf 819750798014988334) (lf 860169) (lf 860169)) (node (lf 8560262138234951729288) (lf 8560181044298291658772) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 69826438324271)) (node (node (lf 13624254603) (lf 112163273293900) (lf 13624254603) (lf 13624254603)) (node (lf 16308936883) (lf 738667307118845964) (lf 16308936883) (lf 16308936883)) (node (lf 14430150867) (lf 8560262128882793775160) (lf 14430150867) (lf 14430150867)) (lf 2007257)) (node (node (lf 79724190736521) (lf 10469998620) (lf 79724190736521) (lf 79724190736521)) (node (lf 1548467) (lf 1130517866820010022) (lf 1548467) (lf 1548467)) (lf 12765696389844098957338) (lf 3227943)) (node (node (lf 33537050976269) (lf 1032256) (lf 33537050976269) (lf 33537050976269)) (node (lf 8412670172896167502018) (lf 6789149491433807593480) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 7315693637) (lf 3178857))) (node (node (node (lf 1409392645) (lf 1597518) (lf 1409392645) (lf 1409392645)) (node (lf 7315234829) (lf 918833285130879028) (lf 7315234829) (lf 7315234829)) (node (lf 59928820162573) (lf 7305658340891777351716) (lf 59928820162573) (lf 59928820162573)) (lf 1941713)) (node (node (lf 95118293049483) (lf 100065222246416) (lf 95118293049483) (lf 95118293049483)) (node (lf 134702322573461) (lf 1130494775464869902) (lf 134702322573461) (lf 134702322573461)) (node (lf 119311307530437) (lf 9076770976141740277840) (lf 119311307530437) (lf 119311307530437)) (lf 1711436586065756268)) (node (node (lf 14161191059) (lf 98967589650476) (lf 14161191059) (lf 14161191059)) (node (lf 8389140541) (lf 1130512371275055172) (lf 8389140541) (lf 8389140541)) (lf 121510263619740) (lf 3547567)) (node (node (lf 8191210140077751713934) (lf 786510) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 118210990497927) (lf 9076861008551869251592) (lf 118210990497927) (lf 118210990497927)) (lf 7986864231) (lf 3228021))) (node (node (node (lf 4764803079) (lf 1032259) (lf 4764803079) (lf 4764803079)) (node (lf 3154436111) (lf 8456355904) (lf 3154436111) (lf 3154436111)) (node (lf 8707854107422429315212) (lf 8560172045895129923620) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 13724936101522781798484)) (node (node (lf 7527046286980976582788) (lf 6715425569931664982032) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 65424767508531) (lf 1130531059751780372) (lf 65424767508531) (lf 65424767508531)) (lf 48934106587207) (lf 3318163)) (node (node (lf 117110136283269) (lf 11677581358) (lf 117110136283269) (lf 117110136283269)) (node (lf 4228309023) (lf 1130538759688732742) (lf 4228309023) (lf 4228309023)) (lf 1585320401457315920) (lf 3490125)) (node (node (lf 125906229502117) (lf 819740898383806492) (lf 125906229502117) (lf 125906229502117)) (node (lf 48933166964745) (lf 6051198666989325418510) (lf 48933166964745) (lf 48933166964745)) (lf 1908841) (lf 3539325))) (node (node (node (lf 13356032135) (lf 810743593928343587) (lf 13356032135) (lf 13356032135)) (node (lf 1071961176664227982) (lf 1130481580922486792) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 44535523155985) (lf 8560262117887677497380) (lf 44535523155985) (lf 44535523155985)) (lf 13798700558169410289718)) (node (node (lf 96217938927759) (lf 918813497142902800) (lf 96217938927759) (lf 96217938927759)) (node (lf 7010591510958326464662) (lf 1130511269615927332) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 9076798002144061571222) (lf 3293455)) (node (node (lf 100615985488007) (lf 12214337590) (lf 100615985488007) (lf 100615985488007)) (node (lf 1663171) (lf 1130538761970434152) (lf 1663171) (lf 1663171)) (lf 942115) (lf 3359067)) (node (node (lf 8486322024707295297670) (lf 783720899605282860) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 114912455614601) (lf 8781623034677966864398) (lf 114912455614601) (lf 114912455614601)) (lf 68726792429645) (lf 89619862126608))))) (node (node (node (node (node (lf 155653) (lf 13087506460) (lf 155653) (lf 155653)) (node (lf 319497) (lf 7527172396562072010796) (lf 319497) (lf 319497)) (node (lf 128107132035269) (lf 7305649324896429572116) (lf 128107132035269) (lf 128107132035269)) (lf 13429720636300764741676)) (node (node (lf 79174032212100) (lf 95668451377198) (lf 79174032212100) (lf 79174032212100)) (node (lf 532527) (lf 1130504670667014152) (lf 532527) (lf 532527)) (node (lf 53331750363153) (lf 9076861023945032040484) (lf 53331750363153) (lf 53331750363153)) (lf 16577781943)) (node (node (lf 783713206245908618) (lf 94568469331996) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 9076653868811560468630) (lf 936838892849070116) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 53332287348821) (lf 3326231)) (node (node (lf 963857191810515078) (lf 117659958689846) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 97926090784102505085681668) (lf 5239505895649074839560) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 1876163) (lf 3375457))) (node (node (node (lf 1335431) (lf 524323) (lf 1335431) (lf 1335431)) (node (lf 11745468587) (lf 95665833639982) (lf 11745468587) (lf 11745468587)) (node (lf 99740291179273090748661770) (lf 7231862349700968775702) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 13503516619794991923246)) (node (node (lf 42333143932939) (lf 13087244366) (lf 42333143932939) (lf 42333143932939)) (node (lf 1482805) (lf 1130511268005314572) (lf 1482805) (lf 1482805)) (node (lf 16309182611) (lf 7969930296323065118788) (lf 16309182611) (lf 16309182611)) (lf 1908953)) (node (node (lf 9731940489) (lf 100066161770526) (lf 9731940489) (lf 9731940489)) (node (lf 2056383) (lf 1130537658029604902) (lf 2056383) (lf 2056383)) (lf 1827027) (lf 3424567)) (node (node (lf 14832345237) (lf 13422559304) (lf 14832345237) (lf 14832345237)) (node (lf 1630279) (lf 7305793433487435923464) (lf 1630279) (lf 1630279)) (lf 15638241445) (lf 3195245))) (node (node (node (lf 10000343173) (lf 14362001475) (lf 10000343173) (lf 10000343173)) (node (lf 130303739076749) (lf 98964368638004) (lf 130303739076749) (lf 130303739076749)) (node (lf 130305886871749) (lf 8781397866791225835556) (lf 130305886871749) (lf 130305886871749)) (lf 7986896979)) (node (node (lf 95118293082253) (lf 116557896908816) (lf 95118293082253) (lf 95118293082253)) (node (lf 103915996881045) (lf 1130531059349127182) (lf 103915996881045) (lf 103915996881045)) (node (lf 134704738771093) (lf 9076870070726705397868) (lf 134704738771093) (lf 134704738771093)) (lf 14093884496544902529118)) (node (node (lf 29139004465171) (lf 11543363628) (lf 29139004465171) (lf 29139004465171)) (node (lf 8389107757) (lf 1130533261996294212) (lf 8389107757) (lf 8389107757)) (lf 6510338079) (lf 3293509)) (node (node (lf 303139) (lf 14228095060) (lf 303139) (lf 303139)) (node (lf 8486466154191170060422) (lf 6051207673089068548108) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 16040927463) (lf 3252619))) (node (node (node (lf 4764917767) (lf 918841536836894748) (lf 4764917767) (lf 4764917767)) (node (lf 61026049777679) (lf 954873077803106376) (lf 61026049777679) (lf 61026049777679)) (node (lf 44535523106831) (lf 7969885242734605287460) (lf 44535523106831) (lf 44535523106831)) (lf 16443547829)) (node (node (lf 43432789794823) (lf 7896026197850478526480) (lf 43432789794823) (lf 43432789794823)) (node (lf 93696104730989123407855654) (lf 1130511268676403222) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 65426915254295) (lf 3547567)) (node (node (lf 954862087519248516) (lf 11677974574) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 12819292335) (lf 1130533262801600592) (lf 12819292335) (lf 12819292335)) (lf 876645) (lf 3244369)) (node (node (lf 1026919682161262724) (lf 963856087936253980) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 57730333745221) (lf 7231862345302922264590) (lf 57730333745221) (lf 57730333745221)) (lf 1908965) (lf 3473791)))) (node (node (node (node (lf 548871) (lf 13087522846) (lf 548871) (lf 548871)) (node (lf 7046750217) (lf 94566456721452) (lf 7046750217) (lf 7046750217)) (node (lf 128106595131529) (lf 7305739396888977145876) (lf 128106595131529) (lf 128106595131529)) (lf 15906676941)) (node (node (lf 109960827576454) (lf 918844288233209928) (lf 109960827576454) (lf 109960827576454)) (node (lf 368657) (lf 1130522262853320712) (lf 368657) (lf 368657)) (node (lf 14027432081) (lf 9076861025044543668262) (lf 14027432081) (lf 14027432081)) (lf 2023657)) (node (node (lf 44531361898509) (lf 10469507100) (lf 44531361898509) (lf 44531361898509)) (node (lf 4362543157) (lf 1130533259848810532) (lf 4362543157) (lf 4362543157)) (lf 1549287205854937160) (lf 3490077)) (node (node (lf 237595) (lf 13422362688) (lf 237595) (lf 237595)) (node (lf 125907840344261) (lf 7969633025762309292040) (lf 125907840344261) (lf 125907840344261)) (lf 1925315) (lf 3539297))) (node (node (node (lf 1335443) (lf 13422362659) (lf 1335443) (lf 1335443)) (node (lf 15772016811) (lf 900815591442022446) (lf 15772016811) (lf 15772016811)) (node (lf 1053954476615417994) (lf 8560027923010472411158) (lf 1053954476615417994) (lf 1053954476615417994)) (lf 16040960233)) (node (node (lf 42334217805837) (lf 10939777148) (lf 42334217805837) (lf 42334217805837)) (node (lf 31339638464533) (lf 1130533258238197772) (lf 31339638464533) (lf 31339638464533)) (node (lf 46734814781461) (lf 9076861041537218084932) (lf 46734814781461) (lf 46734814781461)) (lf 1108019664322756792)) (node (node (lf 936828446616682632) (lf 10603839518) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 2056363) (lf 1130517868027969592) (lf 2056363) (lf 2056363)) (lf 1728715) (lf 3522875)) (node (node (lf 10551960982613777399830) (lf 116561923440716) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 56630151012359) (lf 7674737322161552801800) (lf 56630151012359) (lf 56630151012359)) (lf 16443547813) (lf 3211631))) (node (node (node (lf 11074117765) (lf 1597536) (lf 11074117765) (lf 11074117765)) (node (lf 1062952877763674252) (lf 963870384137617462) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 130306960629957) (lf 7674674287159932289060) (lf 130306960629957) (lf 130306960629957)) (lf 16577880243)) (node (node (lf 112710479093893) (lf 9664708624) (lf 112710479093893) (lf 112710479093893)) (node (lf 9002857885867424759972) (lf 1130538755930636302) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 9003002018649834406084) (lf 3187075)) (node (node (lf 10182981059645083369476) (lf 11543740460) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 12684992669) (lf 936857582399258694) (lf 12684992669) (lf 12684992669)) (lf 8523604047) (lf 3227975)) (node (node (lf 1351843) (lf 14362329174) (lf 1351843) (lf 1351843)) (node (lf 48933166964805) (lf 7305649320498383061004) (lf 48933166964805) (lf 48933166964805)) (lf 16577847527) (lf 3449251))) (node (node (node (lf 11208302727) (lf 89620667678748) (lf 11208302727) (lf 11208302727)) (node (lf 105015105872015) (lf 112158642536524) (lf 105015105872015) (lf 105015105872015)) (node (lf 61028197556239) (lf 9002902910864219226148) (lf 61028197556239) (lf 61028197556239)) (lf 2023543)) (node (node (lf 81605370723237347941498886) (lf 954842291477413904) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 105015777091751) (lf 1130531059885998102) (lf 105015777091751) (lf 105015777091751)) (lf 103367511432038939215151174) (lf 3178765)) (node (node (lf 47830836371463) (lf 112162266251316) (lf 47830836371463) (lf 47830836371463)) (node (lf 1597507) (lf 1130531064315183192) (lf 1597507) (lf 1597507)) (lf 876647) (lf 3391829)) (node (node (lf 100617059360903) (lf 85770363469852) (lf 100617059360903) (lf 100617059360903)) (node (lf 48933703852041) (lf 8560027918612425900046) (lf 48933703852041) (lf 48933703852041)) (lf 7449976939) (lf 116561319460899)))) (node (node (node (node (lf 77978150488493595035746308) (lf 11677319203) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 7046733833) (lf 7379517380278345973806) (lf 7046733833) (lf 7046733833)) (node (lf 8560262142083443769540) (lf 7674728321559367811092) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 1067481769849749676)) (node (node (lf 2885804043) (lf 954875284275494988) (lf 2885804043) (lf 2885804043)) (node (lf 92487031301390908245950482) (lf 1130537656016338952) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 7718232147) (lf 8560172056890246201400) (lf 7718232147) (lf 7718232147)) (lf 16577798329)) (node (node (lf 44531361882121) (lf 116558702215196) (lf 44531361882121) (lf 44531361882121)) (node (lf 516123) (lf 1130504672680280102) (lf 516123) (lf 516123)) (lf 14564384969) (lf 3490079)) (node (node (lf 1269907) (lf 14362001472) (lf 1269907) (lf 1269907)) (node (lf 125908377247941) (lf 7969669054559328321544) (lf 125908377247941) (lf 125908377247941)) (lf 7852597349) (lf 3260771))) (node (node (node (lf 872488965) (lf 13690830915) (lf 872488965) (lf 872488965)) (node (lf 59926403964941) (lf 95665968119854) (lf 59926403964941) (lf 59926403964941)) (node (lf 59928551710733) (lf 9076861016248450646038) (lf 59928551710733) (lf 59928551710733)) (lf 1958097)) (node (node (lf 86321394720907) (lf 94567664025616) (lf 86321394720907) (lf 86321394720907)) (node (lf 101716973740197) (lf 1130485979371716622) (lf 101716973740197) (lf 101716973740197)) (node (lf 64327403610133) (lf 8781623065464292442182) (lf 64327403610133) (lf 64327403610133)) (lf 2056435)) (node (node (lf 5570207763) (lf 10604216350) (lf 5570207763) (lf 5570207763)) (node (lf 4362575925) (lf 1130534360702631992) (lf 4362575925) (lf 4362575925)) (lf 14832804045) (lf 3440961)) (node (node (lf 14966579351) (lf 13691240524) (lf 14966579351) (lf 14966579351)) (node (lf 98531217821732469624815622) (lf 8560226073697495678984) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 7986815079) (lf 3482023))) (node (node (node (lf 13221798021) (lf 1597564) (lf 13221798021) (lf 13221798021)) (node (lf 3154468903) (lf 117653516173376) (lf 3154468903) (lf 3154468903)) (node (lf 8117504253868195217548) (lf 7305793448880598712356) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 68727329415221)) (node (node (lf 7527046280383705464964) (lf 7379481334988652527632) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 9002857885867424645268) (lf 1130511268542185492) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 9003002017000365523092) (lf 3260675)) (node (node (lf 99516339626117) (lf 11677466670) (lf 99516339626117) (lf 99516339626117)) (node (lf 4362592303) (lf 1130533262130511942) (lf 4362592303) (lf 4362592303)) (lf 14967029918) (lf 3244363)) (node (node (lf 1351717) (lf 7379472334386467536924) (lf 1351717) (lf 1351717)) (node (lf 57729796874311) (lf 9076536751577721241612) (lf 57729796874311) (lf 57729796874311)) (lf 16577781927) (lf 3391869))) (node (node (node (lf 13355835527) (lf 107212987547678) (lf 13355835527) (lf 13355835527)) (node (lf 1071961176664260774) (lf 117656200904790) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 100949364644900102929465358) (lf 8781587017975575740452) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 69826975031351)) (node (node (lf 96216999387275) (lf 7896107262643771342864) (lf 96216999387275) (lf 96216999387275)) (node (lf 100617327796375) (lf 1130494776941264932) (lf 100617327796375) (lf 100617327796375)) (lf 135804116066455) (lf 3211535)) (node (node (lf 100615985488019) (lf 12080382004) (lf 100615985488019) (lf 100615985488019)) (node (lf 680003) (lf 1130533264412213352) (lf 680003) (lf 680003)) (lf 942187) (lf 3277145)) (node (node (lf 1035927981531652258) (lf 963857190132301854) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 110514274869385) (lf 9076536752677232869390) (lf 110514274869385) (lf 110514274869385)) (lf 1941613) (lf 783715955024183312)))) (node (node (node (node (lf 1335429) (lf 12080930868) (lf 1335429) (lf 1335429)) (node (lf 7046897673) (lf 819750798149206062) (lf 7046897673) (lf 7046897673)) (node (lf 8560262142083443769480) (lf 8560226080294565445652) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 69826438291535)) (node (node (lf 13624270987) (lf 116561319460942) (lf 13624270987) (lf 13624270987)) (node (lf 12282388627) (lf 738667312957390860) (lf 12282388627) (lf 12282388627)) (node (lf 16309199059) (lf 9076861034940148318264) (lf 16309199059) (lf 16309199059)) (lf 2007225)) (node (node (lf 9731956877) (lf 10470015004) (lf 9731956877) (lf 9731956877)) (node (lf 1548459) (lf 1130522264866586662) (lf 1548459) (lf 1548459)) (lf 1827037) (lf 3260711)) (node (node (lf 1279055281468424212) (lf 112163608428616) (lf 1279055281468424212) (lf 1279055281468424212)) (node (lf 7822338331541218279556) (lf 7969741112153366380552) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 7852564549) (lf 3211625))) (node (node (node (lf 4630618117) (lf 14228414548) (lf 4630618117) (lf 4630618117)) (node (lf 95119232770189) (lf 98961281515572) (lf 95119232770189) (lf 95119232770189)) (node (lf 59928551661581) (lf 7674593222366639472676) (lf 59928551661581) (lf 59928551661581)) (lf 1908945)) (node (node (lf 112710479093899) (lf 9664200720) (lf 112710479093899) (lf 112710479093899)) (node (lf 103916265447589) (lf 1130504671069667342) (lf 103916265447589) (lf 103916265447589)) (node (lf 117112149942421) (lf 9076843033735778336848) (lf 117112149942421) (lf 117112149942421)) (lf 1711436586065756220)) (node (node (lf 12013723795) (lf 100067101294636) (lf 12013723795) (lf 12013723795)) (node (lf 4094074925) (lf 936856485035114564) (lf 4094074925) (lf 4094074925)) (lf 1826911) (lf 3178821)) (node (node (lf 10671595665) (lf 1015886) (lf 10671595665) (lf 10671595665)) (node (lf 127008023044231) (lf 6051171644292049518604) (lf 127008023044231) (lf 127008023044231)) (lf 7449927751) (lf 3309941))) (node (node (node (lf 1543626759) (lf 1597566) (lf 1543626759) (lf 1543626759)) (node (lf 7449468967) (lf 117656066375744) (lf 7449468967) (lf 7449468967)) (node (lf 8707854109071898083468) (lf 8781532974780047196196) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 13724904574675183108148)) (node (node (lf 1171471) (lf 810727102059282448) (lf 1171471) (lf 1171471)) (node (lf 31339772698647) (lf 1130533258775068692) (lf 31339772698647) (lf 31339772698647)) (lf 65426915254355) (lf 3326211)) (node (node (lf 810733704834072708) (lf 116559910174766) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 8523341879) (lf 1130522267685158992) (lf 8523341879) (lf 8523341879)) (lf 193520556818520) (lf 3359055)) (node (node (lf 125906229436549) (lf 819740902410338332) (lf 125906229436549) (lf 125906229436549)) (node (lf 57729259986953) (lf 6789068429939049660430) (lf 57729259986953) (lf 57729259986953)) (lf 1621353597059760200) (lf 3359103))) (node (node (node (lf 1122313) (lf 819750800632234030) (lf 1122313) (lf 1122313)) (node (lf 8781505959233624260750) (lf 1130484879457419272) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 53331750412361) (lf 8781623046772594769956) (lf 53331750412361) (lf 53331750412361)) (lf 13798732086115580952630)) (node (node (lf 96217938911371) (lf 963849490866487312) (lf 96217938911371) (lf 96217938911371)) (node (lf 9076653869361651925158) (lf 891802890870751259) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 9076770979996205891734) (lf 3178773)) (node (node (lf 118208171532423) (lf 109963377180726) (lf 118208171532423) (lf 118208171532423)) (node (lf 1728707) (lf 1130534364192292972) (lf 1728707) (lf 1728707)) (lf 548899) (lf 3391835)) (node (node (lf 319525) (lf 810742499248603180) (lf 319525) (lf 319525)) (node (lf 128107668906183) (lf 9076861011850404134926) (lf 128107668906183) (lf 128107668906183)) (lf 68726792429613) (lf 107212048171024))))) (node (node (node (node (node (lf 286725) (lf 10603487262) (lf 286725) (lf 286725)) (node (lf 860199) (lf 7822320301741961707564) (lf 860199) (lf 860199)) (node (lf 114912455598217) (lf 7674584206371291693076) (lf 114912455598217) (lf 114912455598217)) (lf 15906726093)) (node (node (lf 900799099506311300) (lf 107214061666350) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 385041) (lf 1130511267736879112) (lf 385041) (lf 385041)) (node (lf 12396576851988690042896) (lf 9076870031144286797860) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 16577650871)) (node (node (lf 783713206245908614) (lf 95667980976156) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 1515577) (lf 1130517866685792292) (lf 1515577) (lf 1515577)) (lf 53332287348809) (lf 3375389)) (node (node (lf 963870386419851410) (lf 12214599734) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 97926681079912863791333380) (lf 7674476113383164837896) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 1925351) (lf 3408225))) (node (node (node (lf 1597575) (lf 1335360) (lf 1597575) (lf 1597575)) (node (lf 11611234443) (lf 95665967857710) (lf 11611234443) (lf 11611234443)) (node (lf 15772262603) (lf 7305649325995941199894) (lf 15772262603) (lf 15772262603)) (lf 16040943791)) (node (node (lf 24740957921293) (lf 116561319559252) (lf 24740957921293) (lf 24740957921293)) (node (lf 31339638579221) (lf 1130512367516958732) (lf 31339638579221) (lf 31339638579221)) (node (lf 8929188018558074372242) (lf 8560226106682844512324) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 1908921)) (node (node (lf 114908697043081) (lf 10603724830) (lf 114908697043081) (lf 114908697043081)) (node (lf 1466539) (lf 1130538757541249062) (lf 1466539) (lf 1466539)) (lf 1827019) (lf 3359035)) (node (node (lf 14832345229) (lf 13422788680) (lf 14832345229) (lf 14832345229)) (node (lf 47834058006599) (lf 7674728314962298044424) (lf 47834058006599) (lf 47834058006599)) (lf 15906676933) (lf 3244397))) (node (node (node (lf 11074084997) (lf 14362894422) (lf 11074084997) (lf 11074084997)) (node (lf 846771849111306380) (lf 963869284760207412) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 112713566560397) (lf 9076545771971115532324) (lf 112713566560397) (lf 112713566560397)) (lf 16443662547)) (node (node (lf 112710479126669) (lf 117657408552976) (lf 112710479126669) (lf 112710479126669)) (node (lf 134702859460757) (lf 1130533258372415502) (lf 134702859460757) (lf 134702859460757)) (node (lf 121510330671253) (lf 9076897092324469669996) (lf 121510330671253) (lf 121510330671253)) (lf 14093884496544902398014)) (node (node (lf 46731190509587) (lf 116559775957036) (lf 46731190509587) (lf 46731190509587)) (node (lf 8389107741) (lf 1130534361507938372) (lf 8389107741) (lf 8389107741)) (lf 6376054863) (lf 3342661)) (node (node (lf 319523) (lf 14228111444) (lf 319523) (lf 319523)) (node (lf 1035945575395639430) (lf 6125057699778824273932) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 16577798375) (lf 3277175))) (node (node (node (lf 4765048839) (lf 107212853329948) (lf 4765048839) (lf 4765048839)) (node (lf 96218744414351) (lf 7896161336625625464904) (lf 96218744414351) (lf 96218744414351)) (node (lf 52232238784527) (lf 8560181053094384680996) (lf 52232238784527) (lf 52232238784527)) (lf 16443416757)) (node (node (lf 43433863667727) (lf 900799095143661584) (lf 43433863667727) (lf 43433863667727)) (node (lf 93696104703966975552176150) (lf 1130512368188047382) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (lf 65426781003847) (lf 3178761)) (node (node (lf 1237015) (lf 100067638165556) (lf 1237015) (lf 1237015)) (node (lf 12819292319) (lf 1130534362313244752) (lf 12819292319) (lf 12819292319)) (lf 942181) (lf 3162451)) (node (node (lf 8412526040113556504708) (lf 85770229104668) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 48933166948361) (lf 7305649321597894688782) (lf 48933166948361) (lf 48933166948361)) (lf 15638241481) (lf 3506559)))) (node (node (node (node (lf 155659) (lf 11544059948) (lf 155659) (lf 155659)) (node (lf 466981) (lf 810743594733699118) (lf 466981) (lf 466981)) (node (lf 119311039013001) (lf 7674674278363839266836) (lf 119311039013001) (lf 119311039013001)) (lf 15906676909)) (node (node (lf 109960827576452) (lf 109964249645128) (lf 109960827576452) (lf 109960827576452)) (node (lf 4362444817) (lf 1130531058946473992) (lf 4362444817) (lf 4362444817)) (node (lf 14027399313) (lf 7305793459875714990136) (lf 14027399313) (lf 14027399313)) (lf 2023641)) (node (node (lf 1140973577) (lf 109961632350236) (lf 1140973577) (lf 1140973577)) (node (lf 12416639157) (lf 1130534359360454692) (lf 12416639157) (lf 12416639157)) (lf 1549291054346977352) (lf 3522845)) (node (node (lf 253979) (lf 13690830912) (lf 253979) (lf 253979)) (node (lf 112713432342661) (lf 7231790284410349322248) (lf 112713432342661) (lf 112713432342661)) (lf 8929278100447367282850) (lf 3162467))) (node (node (node (lf 1597587) (lf 13423108168) (lf 1597587) (lf 1597587)) (node (lf 1417261) (lf 918829989951537198) (lf 1417261) (lf 1417261)) (node (lf 1679437) (lf 9002749780780306956310) (lf 1679437) (lf 1679437)) (lf 1958125)) (node (node (lf 80999653353768227677749252) (lf 13087260796) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 64325255864357) (lf 1130534357749841932) (lf 64325255864357) (lf 64325255864357)) (node (lf 64327135158293) (lf 7969930297422576746566) (lf 64327135158293) (lf 64327135158293)) (lf 2056315)) (node (node (lf 1204243) (lf 116558836432926) (lf 1204243) (lf 1204243)) (node (lf 2056347) (lf 1130522266074546232) (lf 2056347) (lf 2056347)) (lf 2056403) (lf 3350935)) (node (node (lf 10551960982613777399822) (lf 117661435084876) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 98531217821735768226848834) (lf 7969885227341442498568) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (lf 15369543845) (lf 3244399))) (node (node (node (lf 13221601413) (lf 1015843) (lf 13221601413) (lf 13221601413)) (node (lf 8707709974640019669132) (lf 100064014630966) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 121509793800333) (lf 7969822192339821985828) (lf 121509793800333) (lf 121509793800333)) (lf 9224480056519836713138)) (node (node (lf 112711552835717) (lf 7526983229984559317008) (lf 112711552835717) (lf 112711552835717)) (node (lf 9002857885867424759956) (lf 1130493676355878932) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 8117540287063797563540) (lf 3195139)) (node (node (lf 99516339626131) (lf 11543756844) (lf 99516339626131) (lf 99516339626131)) (node (lf 103915929829532) (lf 1130517868967493702) (lf 103915929829532) (lf 103915929829532)) (lf 6375989279) (lf 3260743)) (node (node (lf 1368227) (lf 1015904) (lf 1368227) (lf 1368227)) (node (lf 57729259987013) (lf 7674584201973245181964) (lf 57729259987013) (lf 57729259987013)) (lf 16040911047) (lf 3187075))) (node (node (node (lf 13355786375) (lf 107212853723164) (lf 13355786375) (lf 13355786375)) (node (lf 131404458746023) (lf 117656066375758) (lf 131404458746023) (lf 131404458746023)) (node (lf 61028197523471) (lf 9076689887159191650340) (lf 61028197523471) (lf 61028197523471)) (lf 69826975260759)) (node (node (lf 81605370723245044590043146) (lf 79173159223312) (lf 81605370723245044590043146) (lf 81605370723245044590043146)) (node (lf 101717107859607) (lf 1130537656955863062) (lf 101717107859607) (lf 101717107859607)) (lf 135804250415303) (lf 3195149)) (node (node (lf 47832447049751) (lf 12080234548) (lf 47832447049751) (lf 47832447049751)) (node (lf 565315) (lf 1130533263338471512) (lf 565315) (lf 565315)) (lf 942183) (lf 3359063)) (node (node (lf 127005875364007) (lf 7379481342685233922078) (lf 127005875364007) (lf 127005875364007)) (node (lf 57729796874249) (lf 8707601871202370748430) (lf 57729796874249) (lf 57729796874249)) (lf 16040960235) (lf 10939924496)))) (node (node (node (node (lf 1106053) (lf 11678277678) (lf 1106053) (lf 1106053)) (node (lf 466953) (lf 819750794927980590) (lf 466953) (lf 466953)) (node (lf 7969930299079227113608) (lf 8560172037099036901396) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 1957999)) (node (node (lf 5033287691) (lf 112161125564492) (lf 5033287691) (lf 5033287691)) (node (lf 12282405043) (lf 1130538755527983112) (lf 12282405043) (lf 12282405043)) (node (lf 5839151123) (lf 7969930289725995352120) (lf 5839151123) (lf 5839151123)) (lf 16577667257)) (node (node (lf 5435957261) (lf 117658213859356) (lf 5435957261) (lf 5435957261)) (node (lf 94905178124558540946620442) (lf 1130511269750145062) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (lf 14564368585) (lf 3522847)) (node (node (lf 1269899) (lf 786496) (lf 1269899) (lf 1269899)) (node (lf 117111747289221) (lf 7674584199774221926408) (lf 117111747289221) (lf 117111747289221)) (lf 7047258181) (lf 3309923))) (node (node (node (lf 1409359877) (lf 13691805772) (lf 1409359877) (lf 1409359877)) (node (lf 3020201997) (lf 95665968349230) (lf 3020201997) (lf 3020201997)) (node (lf 59928820162629) (lf 6789149506826970382372) (lf 59928820162629) (lf 59928820162629)) (lf 1941737)) (node (node (lf 95117487743115) (lf 95667175669776) (lf 95117487743115) (lf 95117487743115)) (node (lf 101716973740181) (lf 738675560569667598) (lf 101716973740181) (lf 101716973740181)) (node (lf 64327135043605) (lf 9076861042636729712710) (lf 64327135043605) (lf 64327135043605)) (lf 2056427)) (node (node (lf 10134659219) (lf 10604232734) (lf 10134659219) (lf 10134659219)) (node (lf 4362575917) (lf 1130537659237564472) (lf 4362575917) (lf 4362575917)) (lf 14832803997) (lf 3506497)) (node (node (lf 12819095695) (lf 14227767374) (lf 12819095695) (lf 12819095695)) (node (lf 98531217821735768159698950) (lf 8560262102494514708488) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 7047274567) (lf 3178869))) (node (node (node (lf 1105927) (lf 1032227) (lf 1105927) (lf 1105927)) (node (lf 3154468879) (lf 6443089984) (lf 3154468879) (lf 3154468879)) (node (lf 8707800064226900869260) (lf 7674728330355460833316) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 68727329300533)) (node (node (lf 7527046286980976582794) (lf 783705505234534416) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1499191) (lf 1130517865612050452) (lf 1499191) (lf 1499191)) (lf 9003002018649834291348) (lf 3285391)) (node (node (lf 117108525670533) (lf 109962840309806) (lf 117108525670533) (lf 117108525670533)) (node (lf 4362592287) (lf 1130534361642156102) (lf 4362592287) (lf 4362592287)) (lf 53332690018385) (lf 3391821)) (node (node (lf 3557138469) (lf 774704906136551452) (lf 3557138469) (lf 3557138469)) (node (lf 44535120453641) (lf 7969930265536739541004) (lf 44535120453641) (lf 44535120453641)) (lf 15503777959) (lf 3416479))) (node (node (node (lf 11208417415) (lf 963857187447791646) (lf 11208417415) (lf 11208417415)) (node (lf 1071952929991475342) (lf 138002668584987) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1712209) (lf 9002947946860493013028) (lf 1712209) (lf 1712209)) (lf 13798732086116386390070)) (node (node (lf 87420906365063) (lf 900799098633388048) (lf 87420906365063) (lf 87420906365063)) (node (lf 135801968418967) (lf 1130504672546062372) (lf 135801968418967) (lf 135801968418967)) (lf 9076798002144061571270) (lf 3244303)) (node (node (lf 118208171532435) (lf 12080611380) (lf 118208171532435) (lf 118208171532435)) (node (lf 1614019) (lf 1130534363923857512) (lf 1614019) (lf 1614019)) (lf 876611) (lf 3293529)) (node (node (lf 1035923583015338118) (lf 6715398563727063498796) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 119311039013063) (lf 7969885230639977381902) (lf 119311039013063) (lf 119311039013063)) (lf 68726792478797) (lf 819744752043212816)))) (node (node (node (node (lf 1597573) (lf 13087703092) (lf 1597573) (lf 1597573)) (node (lf 1400875) (lf 918829986595995694) (lf 1400875) (lf 1400875)) (node (lf 8560262142083443753096) (lf 9076861015148939018260) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 69826438291503)) (node (node (lf 7453250302387237781643) (lf 117653516173379) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 16308953267) (lf 1130493675819008012) (lf 16308953267) (lf 16308953267)) (node (lf 14295916691) (lf 7674737355146901635140) (lf 14295916691) (lf 14295916691)) (lf 16443580633)) (node (node (lf 9731956873) (lf 94568603549726) (lf 9731956873) (lf 9731956873)) (node (lf 2056381) (lf 1130531060959739942) (lf 2056381) (lf 2056381)) (lf 1810643) (lf 3326247)) (node (node (lf 1279055281468424204) (lf 13422411848) (lf 1279055281468424204) (lf 1279055281468424204)) (node (lf 8412634141899923931268) (lf 8560036922513145774088) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 6778560549) (lf 3228009))) (node (node (node (lf 4630683653) (lf 14228676692) (lf 4630683653) (lf 4630683653)) (node (lf 130303739125925) (lf 98962489475124) (lf 130303739125925) (lf 130303739125925)) (node (lf 12249124497688531386436) (lf 7969741127546529169444) (lf 12249124497688531386436) (lf 12249124497688531386436)) (lf 130857723298000)) (node (node (lf 86321394720901) (lf 109960827043856) (lf 86321394720901) (lf 86321394720901)) (node (lf 103916265447573) (lf 1130511268139532302) (lf 103916265447573) (lf 103916265447573)) (node (lf 134704470319253) (lf 9076861048134287851600) (lf 134704470319253) (lf 134704470319253)) (lf 1711436586065690684)) (node (node (lf 14161207443) (lf 11543248940) (lf 14161207443) (lf 14161207443)) (node (lf 4094074909) (lf 1130517868833275972) (lf 4094074909) (lf 4094074909)) (lf 6510338135) (lf 3195205)) (node (node (lf 1294492) (lf 1032270) (lf 1294492) (lf 1294492)) (node (lf 1035945575462789314) (lf 7674485122781442850828) (lf 1035945575462789314) (lf 1035945575462789314)) (lf 7986798663) (lf 3162487))) (node (node (node (lf 2617368583) (lf 878296495806578716) (lf 2617368583) (lf 2617368583)) (node (lf 7449468943) (lf 8456503360) (lf 7449468943) (lf 7449468943)) (node (lf 61028331806795) (lf 9002893903664964468772) (lf 61028331806795) (lf 61028331806795)) (lf 16443662549)) (node (node (lf 43432789811215) (lf 819734301314039824) (lf 43432789811215) (lf 43432789811215)) (node (lf 65424767508503) (lf 1130537656821645332) (lf 65424767508503) (lf 65424767508503)) (lf 48934106587159) (lf 3416479)) (node (node (lf 954848892909928580) (lf 117659421818926) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 4228243487) (lf 1044949469739221019) (lf 4228243487) (lf 4228243487)) (lf 193520556818512) (lf 3457359)) (node (node (lf 810742502000967812) (lf 85768349941788) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 48933703852101) (lf 6051207674188580175886) (lf 48933703852101) (lf 48933703852101)) (lf 1908967) (lf 3383707))) (node (node (node (lf 9740205138888510980100) (lf 900827139535339566) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 385069) (lf 1130485978969063432) (lf 385069) (lf 385069)) (node (lf 53331750412305) (lf 9076770951952484466724) (lf 53331750412305) (lf 53331750412305)) (lf 16577880279)) (node (node (lf 96217938911367) (lf 79173159338000) (lf 96217938911367) (lf 96217938911367)) (node (lf 9076653869361651925142) (lf 891802896575283236) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 9076798002144061472918) (lf 3277077)) (node (node (lf 118209782210711) (lf 112162400469046) (lf 118209782210711) (lf 118209782210711)) (node (lf 1613893) (lf 1130537662727225452) (lf 1613893) (lf 1613893)) (lf 106994141370981130044981282) (lf 3490139)) (node (node (lf 2617548809) (lf 819749694476828716) (lf 2617548809) (lf 2617548809)) (node (lf 119310502125705) (lf 6125057704176870785044) (lf 119310502125705) (lf 119310502125705)) (lf 68726792233005) (lf 89619862355984))))))
set_option maxRecDepth 524288 in
private def p24586 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x31c463c8c7709c60b8c320867b0f8e1ec438e825b03d536f66ee83a11b7a2e5a1d0cddd002e009c6318777079231cc1ed83d118e2315c35586930d3e168c6c683a1189a31e463b8c0705a2144c158820912e630f42758077185136f60368dbc9bbf17b431247a58fa21e926eecc631bba1ddc63883cd18ae0f241ed8dd5172d37763528c729bb7167425b865c9bb306ac0c24dd798ae3756024808a8de71f3c37947af8f8a1eba6e9c23b0b3610f46d64dd1808a022a6c6c5a31b19040600c81009b7718c413c4d8d89863632393c7df0e4e0c5a6d3c3c9011536766d38d4b18ad1dde63987770d4e36740368dba9b3b36745cb4dcf8b7a11bc1d94dcd86de1cfa3bbcd99172e31cc3bb8dcb86f2172420083c29ae7073c4fe47c98d0e0c023bbcd99172e31cc35385eb1ae5135e022808489a7134c28f84d68e7f12cc01f850d0ee61ddc3e887830e7e1f241c485670cf535ce6b98c4d0d4a36f46388c63039e172c0fc808b05f201240228c7918ae301c27084b31342268c24d84cf0a3a13da6b9c5eb1ae5372609884b30ef305c428687050e5e1de26b9cc29189a318c6e48c3d05ba25f418086930d0e35cc6384dc99852318c0e785cb03f2022c0228dc90d3e31c46e38d729b93301c6268c7705a20ac44b54dc78d0e13f26e2c3770741370e0768dc18dee1d326dfc52d0a4e13da6dec203187936ee61e8203189936e619382729b6f010c09280849b6b00fc2598131071205c439e87018f9e1c026d9c2df0cf536a61bb804f1b5136c623786249b4f130c2628da718ad36be15f82b7066136b62f686049b5704c40b84101836204026d4c451073d113e22784470a6536666cc8c729b4f167463b4da580b636226d1c7d10f2215fa6d0c1cf03f11b6e36d87449b3f1f3c3df4d9d842e31326ccc2171b31366e3a886250f061eca6ccc6a71899365e12e86249b2b0bc40fc4d9386de00e41c44d8d86ee363233ec22d066119e633e856f0cf1364601c8d7a9b1b014c6c64d8f8b9634ca6c6c4090741362e0d0804b01b536261b885bf09c20ed26c3c6410cf53616680874a9b071d446bfcd7f0bb9360629384529aff1e0c3d14d7d9a921e6a6bdc36f0b3a12c41c447d58346359a27fc37907ea1f5227ec4fd0a4a13fa689c07b1a2535e624d84fa9aef12cc1c44d758b5613046a5471986ee1c626b9c4e3134535c62df84eb076935be0da8d629adb01ac04543038ba601bc1e2430186020c8418146f78f8a1bda6b5c01b002e060a1dfc379077d1c0e3d8870285ab01d41e142d185aa0c6c1684cff831e1acc2a183630d8e1c540d649fd80f633fa0c5c33b066a0cdc4fe41878316008c0c346778b6a165432085dd0f361f3c3df86769ad3073402681de9acf04dc0ae41e78b5e079a25ec4bd0a6535961b282fa9ac704dc0c24099813203523e6c103044e0264127472d862e1cec39647258f9a1c92069c09901a5358624e864e9abf1ee43a54d5d8f3a1ee63e887b89ab702640804d5983a2089c0184025804a163a6abc5c307670dc41d94d55852e0cc26a9c1cf0ba2163a6a8c5d100da07da6a7c7490f9e1b9a6a6c3ef07aa2a226a5c37708161f5602483a08c97163c35a864b0a651aee35d86df8faa1b7c3c3855c870f0dbc1c343af86e20eba6a4c7cf0e91351e03580868c8f1ad43234d4586de165c1f083868c8f191c29940db826e057a06bc0d70032036a6a1c535071611526a0c18f06be039c0d74d3f868a17fc35f4d3d8f121e2c39b4d3b8a1215620cec18d0aba12d40ce416182c2006c0b240b1801e001421c80b0811f073402385ad05860792046c08f002e0232368c0150da21b3a69cc5f1085934de2af86c91a6b1f743c24cf3801a00046794d33839e0bbc0fc4d31853e0cc2697c53508b134b633386ac87f30de41fc85c9078934ae14b82fc8eeb014c0b146d78dae1dd42864d29826e06221e0c3790781349e24d85328f7b089412347ab8f9e1eaa36dc6db0f792b265658ac90a6534962d78055073d348e3c18744820b06c408243c189e20fdc1e04d2187f2347e2e48d189a3b12cc4d04cdb82720cc20cbc1b119b5027e0cb809e99e71434679838899ef1ec43ba471199ee1c4268dc379078134661bc83c29a2f173c2eb82749a270de46894d0d9a1a1c4268ac61704f11aee35886ba99b7040401481828ebf336c3af4d138bae0f0a688c5d503f107ee0e781fa9a1f04dc0c14d0d8fbe1e12685c15702a200c2684c22504f1341e29a84ce878f0de41e34d0586f2175c1e34d038e821bc63e286f08ebb1f7c3ae46ff8f621bfa3d3c7c50f4d34063e8873e99ff175c0fc476f8fbe1dba67ec7090f0d1b86370875e99f71e142af4cf999ae1e1a67bc7df0fa533d62868cf38e7e1f443b94cf18e7e1f443ce4cef844a09d225fc4bf0a6533b637187d899d707440e9833099d3089412646bd8d621af2673c73906d5339639987098fae1c22671c37b06fa14ca670c1430ca2134266fc29719bb08941a483308f1f06340ce473999ae1cca38cc5ab0741041e3e78718820b041401081068dcb1b9439c46cd8d9a1e3c2bf4cdb8f6a1f9266cc49b09a1335e3eb87d499ab1cc4669c7df0e211c563f3878b0e291f763ef87dc99a302841264ccf86920922386c7dd0fbe1cc2371c6e30e1933362a0855e9997063419c819c9993063c2a283570359) (q (ReplayFast.packedGroup 6 0x16dc1d943c58b9e0f12638cc5107aa312a631cbed07aa2f9a62bcbed07c22f925f8cbeb07d62fb2500cbbd0c5a092c5f7823b14011f7e31887988faf11a463587c58c5a1f12118c231054e0c5a3e8c4391a891f163e28bcc8f9f0f541e58c5a8f8f13844d147c5849631a411d89408f6b357432e47b18432319a05ac0b500611e66232846317e11e263c48c6507aa31ea3cbc219040631023cac5d103ed1e4e3c98c65079631623c9c3df07a631523c5c2d7030d1bfe37f80148f130fac1e98c668f07175c1e247818b920f12253cce3094d040603b8100832f16f46d8407180e2065a1d0c37707411dfe1b88d708efb1ac469f41af831e06ba0cfc18d033d0e0e1b78382870b0dbc1c241ad831e06b20f5c1c703d50ed61b883b48d8f1acc36346c58d661b121d8c37107610ede1b883b68d7f1ac435f46c98d661b2239dc3e51b511c5e39d87168e1f1cec38747298f161ca23adc78b0f111cbe3c5875a84471cbc11146dd8e5e1b72375c72f0dd51b563c186d48db31e0c36c47518f061d4237dc7830df51d663da87588e471f5c39143178fae0c5a3abc7d70ead1d563ef8754852b1ec414a477b8f621f1a212c7c508491d963e287648ddf1f4437747218f9e1c82365c7cf0d9515fe3cc857e8ed71e5c2bf47698f2a15fa3b3c7930afd146e3c0851a8eab1dec28d47298efe146a391c77d0a3512663b584988e431d9c24c46d58ed21262212c75508490c5e3948316852b1c8c14a42238e42088a00ac6d500291b4e36980148d971b2c00a46d98db2005236ec6dd002930f62e1806708ca0eca614c0611b9d301e0358db697d30f6c6d242d586f20b520f3c1cd03cd2f3e0e78d50972f1ad46b04b0780ce355a582c37b1a71153e2a78d40878301e41e04141832a0502327c6b50c9d07de0e781f683eb073c0fa442d86f610b20d4c191035107960e681e483c307340f041e3839a078a0f9c1cf03e50e761bb839c87470ddc1d145f38d6e17ca1e2c37907890a8e0e982a283bf07340ef41bb832606ea4fec3470d790e7e1bb839e87370ddc1cd47d580ee344227ac5d309e91de603b8d8e8e930ddc692474580c2019c5f043a188960e7a006c3a118c61d240308be9172e047c0064101839e061c07d81f2801b0e846318749172e0034035806117d2040404242c7858e1f52264c1a50992036a39fc6f30e79041608f81048af706ac07843a19bae30f40068d951bc10c0e2cb8da904a335fc3a2400d801a3782125c24b063a0942175c6870d5900365cb8deb00da0034638830305d61d22181cb97001a31c46f5806d1852019463182eb8bae0ffc68c400d874230a4181805d17d237ac5cb81cf00da019463185d703ee2c1c58289fd05d60bb4133833105ae00346268c7909ca34641e483f50af6315c603859719e6011425481648af70e842da8b9707920fd439f8c56860737ac5cb81cf00da1d242eb81f713fa0bb417582d706f2313463c8c2909ca0e842da8b05160e0c0c1e483f518ae0dbc2cb8dc9180e01140428db517d236dc3bc8bcf0662024c01e822b00621774097857a9b6b1d241bc8b971bd601b40e78c29074203d4018812f0bba36f40b847bf87ea3462137c51b062e09bc3bf464787ca191a181c74906062e5c03783a11ba2022c603804918ae0dbc2cb83e51b690c0e1bc8303172d1b3e037808a8af71e743cd87d10f9e1b3c3df80150af619ea181c4d909ca0c0c63c4de380de34626eec09301d936a601f864699bf173c68c4c779b0a0eca63ac5a71b511cae1b28cde84df1e2c39541f980da073c6a885d104d209bc0fc4c4d80da1dda38fc72f0e3d1d266eb8b97187a01b41d08c630e9231c41ec85b71bc21ddc63c8d890ea21e0c3d185dd0742165463b47498e92318c63a86a9189931d61d08c750792378c5cb8d9d808a379a63acdeb1b3a2e5c1d085b706e201b46ee8c4d0eee31d463c8c291b0635c20fcc1f905d60cc26cecb97074216442cb8d9c9be300640814ded8092102c6b647498e9237ae61e8dd7840e0e823a4cde1180e0e846318b9700da1ddc63c8dd718e20f642708d890e921f3c3b8850d096a31de34e8c769baf2e5c0368c63074237ac1e483cf1bad37ae6f08c63172e01b43bb8c79074216dc1b88c75185237b46b84c75972e01b40e783a10b6e0dc417781f303f2174463a8deb09b20ed46f6c7510f061e8c6f68c771bdf16542ee4ded972e0e842db8d7518ae165c2ee4deb84a62e5c0c381890356006c042810901f62fa46e7846f0e9a1bdc0784de98092379e036808a9bcb25cc1d3896e9bc7082c61e4d11839e0be46884de1989a377610c83a09b7b1c043cd4779857e068c0b2815d095204bc3bc4d778cf6159c2ee4165857e068c0b24777839e1dda3b6c7d70ed9191e1b785971aed131e1b88dbc894f191c299813f094d12f626384bc87130dbc1c44b97972e086c1d04d95839e36526dec4e3076936660e782f113f9365617789fc98e701d41e347778baa36521e1c07b1a090e8663983a10b920de43bb83c91b320f0c5cb4d378e3e15fc397879889eb0de403c84f507891e46312857f0f5a1f443c847cb8a6a13421e1c06f07851c162a18d36802716ec2f6867b0f821f2c3e8872f0f221c142bf801302e10e866398c631bba015c1d08b9700d601b40348c29187a2fa40e385c31b7a313435586950d42) (ReplayFast.packedGroup 6 0x3461e87530e3e170c12d846502221d3437b80ed0006041c601840d0e9634046118c251af61a846174c0380c60f24058800d187a1d4c38f874d0dee170c03084650222096c07680f103d6041c10380931b7a2f4c3c5c16f024a231a083c78b01e102c603183c9001a02c461d8111080201bc1fa8107188236dc61c8d41178e1e4e24387930b811a562cd8093007a08ec16ec0b31a060e1a058c00d00c60b740588d610c62354216ec00d00c602c46a8840d18aa104c63281110792017c5e68125180e309c16e869511f9017e12d811100be300a058c3c9080201bc1fa8db70161312e1038c7a81630444037820704b6017c0588c5b17a6300e04984390f012fc60d581be8f1706ac3c581ea8da33404030837118062f2c098809317e21b42623c4371a891e2662383ff0f11311e63283f518b11f163e286a117e5239625983848d2b1a5469242dd984e312c16e868d060234944724bf18b8200ec601450f9b1213842874b0180d6021257ec5931b05280627189b8905b164c2ee450f8e9e33dc28747d78b9e0f1a075c36f021a024c21c80eb0e7a0e12075c6f30d9603ac0978dd88fa31e644dc47cf89c6231a3c4c40b18a9098e0d0816084c30b7c2728984820f11a41e385cf188902c623483c70b9e3202031c00d0162041c031806d0f0609845ef8be7011601240218be5177a098c5f687891345098e0328da909d62fd43bb846084c3018c0368783020e0034130808b0086098c23287d68e7f03b439f83848f8f309c6128bc508ca018404984390e371c6c076426180c601b43c1810701620034130808b0066012402180451a2201746338c55179a30141b785c1012604c439e882d0d951e5e0a981408b8300f43e8426180da1e0c0458049008635fa031c1070162098458085c117be2f845f387970d422fcc03186ab17d5018e2e1806309c60ed43a7877b0f8b1a545fa82e31b0d1e5e5f0820317c51e262718d5c8b83041c0068d110b811c762ce83888b8300340838261011a2c042e08261160230ec12d80b1184e01740068107011a04240928bcd01261c743c0c0ed0de61d8424345c19ac204943e242618b820982367c20717d9170608380b1001a313c2e084651aa117066de808d0212354461b89a309d6138c36785c1187d1b3e4d1805d0f1230f46ab875302de1c7c12d81ea8b831a5c6234263933e041e08385c1001a1b3c3558107001a17043678b0104c636345ed8d7517e62f9c5f182d105623792367cc630d9e315a083c5c10d4a041c0368783001a37543e746d38da603b238ec42f087231541dbc0490b460e7a083c1070d4a1702083cc4f0b8202c4006810700ba1e043c4808d02121e5c63881250e3a3544049825b040e119407686f70e9a0edc275869719051e262dc85c318cd1e0661d83d518811c765e983d517991706006871d0b822fc45f58b0107a62f9a38ecde90f0117060068781009202c45008c4f0f121f1c02e808d0212049457e80930d2a17041e98465187e31fc2e1825b09d603b46e083b68b831a5402e8c651876096c2e08c6f1a4a0b8c0f5871d0e061dec6d58c0518c2361c63645c18b821a546374a01801a28043c086cf80921b3a611cc23040630826e4c4eb18fd30c661584e1186136f66108207185936d614c81409b6301b40444c51853a050261bc79718a2081c61b4a63896e298a369c6f70da536a601e85b70fa236166c283b49b4b14d46c7c4cf0a5a11526bfcbc5185a309c61285b708ca018401e8c770fa1349627184e518dd1e4e3b287408f031e4c03787811a4a31641f08c7a9ae32f142718bd09ac311a42328c6a98c3132c38c4c4f80de346a580c06f0f012bf65e683d317a128065008afd07a6080c61f4a0198960f4c62747c798560f4c61346f58852027a0c2caff160614ca083cc2d07aa309a077c703002902c6006806b1ada006c0198049008602c45808185031206ac16b808d021203bc37a8bbd17ca10e43e3874517c231842e1879904062f8c3508bf30b3a0e1c39e810703d60a1450047c78faa2fd43e38d5d8d4a2faa630cbe1160e1d343b284868deb11940308d571a7e1f542e581f704a603c437a86f71a021d341d985630b7e31845ea8439070d34fe0308465178e30e46a0809301d61c6e37a86f71a021d34179c3870ac60eca077c08d021235b400d806b030a06ac0c48b0101621e040228043009200cc0068be7179a3154602809308720bcc2e581f704a61c6c1c2873d0e821bcc37880ef016611a411d8c6b1a7318b4634471b895212cc28c8c6485e72f9c5e6809305ae30ec57e805f04b60bcc0748c6f0dee170438d4b0180d602c43c08d6d00920034352879295fb30ec1018c4a88cf1a7c26a426397ce0f2c5f240b19ada006c035800d1a7e06140c4808d1a7202c4177826317da118610c8be284c711943d840b1821206ac0228043009200cc00680b104c32fb40cdc20717c102c6232846108ce319c57e8b01179a31546028c3b01260dbc3e881c700be1cf43a086cb0de61bc409a8133016203a40cd826104c609ba69ccd6d001a012469c899e8f631ec46254d5780c230f43a686f704b603c26a8cc67040e30ea69cc06b1a711c6e38d81ea9a832f1c21c8c389a7f01ac68d4c49989210e45e44d399a361f3e3e78c6707c23152692c3eb07be316a688c465133d33ce217848698f3))) (q (ReplayFast.packedGroup 6 0x18c45f640eb801a018c05880ef0b862f9c0788bdf00ca01b41e4841308162fb45f2810717c631345fa84eb1b5203aa083c0ef00c6104c10c8bec81e303bc2e18be715722adc058806d00c60f2400687d51b6e2fd45de85bf01e22fac27081070b9610343bc81f71b422f9416b836505ea00f4463808302ca2fcc6e68bdb097e0b1c3cf41658c8235ec33d877b0e85041e07780b10faa2fd42e18be7001a018c0788beb09c216fc03683c917da041c3cc83af1a9208643cd8be30bba1a742ca8bf2820f041c5f640f180da0f24209840b17da2f940788799020f17446d082ef08c103c60368db7177a10e43c940ef801a044405880ef00da36dc2e581f704a6018c206840108260f24006816508ca0184078810707622f440498439007a1c6a1d8c06d0b9607dc1298db708ca041c0308da105ae13146b88bc507621d343a786f70e06003e076800f02e113160308465012600f407687c70dee138c3a683b0820f018408387c51b820ec2078c0ef0c6202c4077806d0b96368417a87d50ef20594030800d08ca36dc0fb836505ae094c031840d08260f242b284bf01e231f42628bd0897f01b40e7804509ae04dc6b78d63032606f413c8d67063a0cb411582cd00620dec25f40f180c2132c54d8a9d17aa03c428744cb80c21194049803d09961b3c2598c088acb018462e8bcb098b30a40498dc282cb02c4077806d1b6e018c20684010792003462a8bcd08720594262878a82cb10342008c5500da36dc5e6800d08720f240b284c58d2a34e20b2c06d1b6e2f3400684390126172c0fb825318d60594613805d0f0105960368db7179a00f421c87d518de16ec24387630ec234043d586f9070d041e62c84e3184903be058806d00c60f2400680ef08ca01840838c4d1b6e05946418bd30b7e043404983b30e9a1bdc0768253179e097c6404165801a044400680ef08ca018403183c90b6e0ecc6a4879b0e9a1ebc37b874b020e02c40368db7074a15ec2b3840b1afe17742db806d1b6e11942b2856b0b2a165c2ab8c5f15f62be43688c5d03f2011426281648acf00342328061079216dc1d9874d0eca01b46db83a5082a121c217804900c216dc1d98d490f361d3c3bd874d0f5e1bdc626806d0bba15942b385910aae0e8c254873f0ba22f3c6d0825305ae03b40498bd51ae219ea39fc06107661d3c67b8c8718fa138428644cb812610e439f4107801a018c1e480b100da03bc083840b0996044462d806108ca1ec45e98125001a11943ef47b1807a10e417947a189ce1e262ae87230f0d0bce24387630ec234046a482f28997018423285b707661d343b281110996121a37cc5650aad132e10c8db71891041e006811101de01840068465016201b403183c9020e31ec265812517a6024c3678c810ba207dc6d0825301da1bdc3a683b11b12138c64182f918591b3e0308c2904be370a265c0ef001a1194461410781de0e94031841500c2003423280b100da0f242db83b30e9a1bdc08385d1099604940fb825301da024c10c8bc8899702c402482ed80da0212083c00d08ca018c1e480610b6e0ecc6a4879b0e9a1ebc2ee85650432155c62940ef816201b403183c9001a03bc28183ff0f12041c6db8bcd021a170421c87410eca1a542438c690c5e1e2a077c0b100da018c1e4800d0f6231346db86cf0106170c57f8b0318ce319420a8c6f179a16d404982ed0f1617440fc8da105ae0bbc613805d1a4a03bc6028165099631b42ca86410ae7177433d877b0f4103be01d81311b56210442280ee85db02c40368db7179a024c6268c6f0b6a0034088806307921be4635825f0ae6121c217843b18d2169c1d184a912b60bb418882a50cce31b42ca86410f6a1772176c2ed04f208b411286148df3313463785b500da17445e78da104a60b5c1778c2700ba349407686f90de61dec3cd8d768d9f02c403680630d9e02123d8c5c30f611f7e006811111851f166128bcb00ba37723cfc26906611326116858e897f132425f84a68f1734146b047458f3a1772367c0491a0a10522bdc2ef03e6061c129857a8cf31ebc2abc25f0c49065e26583a281e3155c03084650b7e3624270874d0e9e1bdc3d7877b01e203b433d8679012e15d432283630e461f840cb86c88b8702c40368d048ae716cc3b087650f561e7c31285650bb9066e6928c26820f041c633841318c9041e1ff840118f502c603180b117c21b3c058800d0ae6045c5de8c0717be2f84031810717ce170c3a283c909c60ed43a7877b03362fb410187c517c5066e058819a8d9f2fac20986ce8ae702c45f0800d00c6041c5f383c9040e2fb42068be50fbe2c1c3a68765090e10dc31b8bee820f100436740eb9b6e2ef2058c06307920034058846500c2041c0758c3f0826102c6208c390b6e0e162cb8d83076503ae03180b1001a119408380eb14023082075c111079201ac6038bc7012603ac206878b188103ae5e3806108ca30e46a0803d1a7e06ac6b18bff096603ac1c2857318ed1e2e088806108ca16dc1d9874d1a921bdc3cd80ed105a097c62187538c5e3112083c0b100c2003423280630792170c61e874d0ea61bdc38f8c030826044412d80ed01e207ac0838093184630ac3c58bd0984702c403080630792003461e87530e3e170c12d81eb08ca04443a686f701e2308c0b789b8984702c403080630792) (q (ReplayFast.packedGroup 6 0x1c7603c8d1a8e3712cc01f8cf507111be62d286f7808e078a137c49304dd1ba603a8cde8d9f12dc38e46498b5e100c0fc40f180e603c22f9c04d03c50e862d783a082cb01440b245c3809a04b22cfc6490545143e0fb872b1b41118603b8d32882701442d682c903c91006027839c87fb16bc02a83a28137026c5824033806610043188cc287f304dc1608162874301546e242dd80a631820fcc04f074107d60b884d9078d05962d2805f85820792020c4270be500ce66280411776017c2008cc302ca00cc5ec804d05b905960208bbb042e084464e8c8500aa32b435583e7198100ce2008cc30066005c0208bbb040a085c1088113191a327464285cb0ef201540288da1186a32b460f82d700b204c403f86e90dce3404380817109b2059465f83f9196e138c3558cc082cb01045dd8035196e348468f8cbf07fa10e40b28cc080bf01045dd81f900be104c6428041177616940f281e303ea085c64e41f580822eec22b8205191a172c18781f4882701041088bba8803010410d8bba822b175c0fb405f8436330a01ac5bd00b600d4231811500be0eca0fcc041177607e416ec211190907e60208bbb05ba32740fc820519190b760208217177507e6662804117762e0c5c0821b03f2330c65f850f00f601cc65b8bfd08de043c09488c283f301045dd8b831702046410d8cc30b4a143c0f2805700f601cc1608cb717fa307c1eb80371852017e6a7807e808301040fc805f0826330c1038c8d00da36da0fcc05f038b0494046405f8082017c65f840f020f04ac046405f808207e464e805f0092102c045806d191a081c3558cc280bf2f6408b8107186a32b41b7803d08720b741da8bfd012601740e2806f00da32dc64683cb08ca017a0e2c107186a2f646e8808b183e011c0988c85038a08dc36586ed01650ed608f808c85bb01041e483ff082632dc6618065040e0bcc646846308ca01b466280f117f9041e5ec81f9193a01040358ded195a0b741e483ff081e104c65b8cbf1986045c21c85c10e821d941038487191a118c23282ef198a041c5fe42dd9ada011c2e18c8484e3046c04341f983f2080c64642418b5a07920fcc1f9041e32120fccb8317021b3c10c8cc283ab0a5c1b282fe80830b74661840103aa01042308c8d061e35ca020c461191a0b7466181d50b3e0fec65f83f5195a01bc0208c85008e0ed40848b831702077c117863f01e22ff410c8c9d03f209041388bd888c30b7423046d78a3a13ea323c5811a31167e0ea806f008232142b3c0470115115e1a48ce885bb115c0ea42c7808e369a0eac2c7198607540208c85008e379c2b342c783aa32dc0208c85076a330416383cd07a632b465f848d0e910b1e1da82c7076a191c0208c85008e16940f282dd03aa32dc0e683b5021204942cf46cf808e01b4287459f88ca01841a48bd9049a024c19382290d9e33142e287b1195a0ddc6e2858f0b3b199c5cb42dd83aa32dc0208c85008e0ed40848cc1023e04ac0928bfd197e2f6403083d308ca0b74661857b8b4a078a16ec5b707661ec43a68cad0eca33cc3a441d5876a191c65b81d5076a02040208c85008e2e0c5c08477082a143c2d28c8d03ca0b741018c9c85bb075465683b5079201046428cc1011e0b046638c1f0b3a00fc368873d1a9230f4163c11f17f907561da83c900823214023810917062e042d7840d080e07940f18cc3197e0d240ea8bfd08ca04945ec8219040e024c64e8c8d0d9e07e466241d5823e0ed2020c3b5024a1b5c0ea8cc117b2092c11b82c7008210342bd42c7997e0b1c4a04041995a01042cf83b50212330408f812b024a2ff465f8bd907be08dc21c809305b91b5e09583b48c8f04ac65f43b58c8e0ed2368c4b30711191e2e18c85008e2c022e1c21303fa083c6618c8d0ef232722bdc2131985100610c8c9c876b0ed465b806f08022f642b5c0430109159623c88c2876b159466083a509fa02342b58cc3076a159e1038c8c876b0f2461a84e317fa01742b58cc30b6e0ed43a58d0100da159c65f8407195a1cec26b8c1e8acf30d4271856717f915ae61a84e317fa104465f856788ca044447e456588022f6402184c580d20212230c2071985100604684c517fa01a42308cb708020fec661863f040e03c46464461998230d42628bfd00d211841e483a500ca138c27e8567198616dc2b28d7d0769159e050840d082232b465f81a3087223e22b2c21904263274642808f1bde331a230c3c9022e32fc1fd84610822135c65b8cad1986307c03284e3007a16dc6c286468a1f172c2d284cb9b4207dc0f2872b03c51316046810b186a33042628cb709fa1f3a263c5af03c9131605083f507f632b465f81a30872230225fc323049911860248407011111762d781e288af01bc6e543b181d6138c36b874e858f0fac1e98cc3196e01bc68f42bf808e0212138c03d012610e42e08d030165068e22b852108b9059601f88e4825f184431f410784e217440fd40f184e21e52077cc3109c63722058c36705fd018e031810901de02c4036800d010a010c08b8bbc81d70194263406381de02c403183c9001a170c5f380f117be01940758beb09c6041c6268bf50efe1d3c38187d115722adc03685d103f2368416b8dab17b6011415f81a302ba04bc5f88172820f03bc2e18be701e22f7c0758beb09c600343e88be30432) (ReplayFast.packedGroup 6 0x384e16585ad059d384603c818898df0a5c6374e0f82b23362706c2cd0b52344266cc51319b1382e2a981ba8e731ce44fe4e098a6a114a703c55302fe06ea702c6e30fcd380e2978523099d3806672836a9bb708946ed8dff80d201b41394dcf869207646e74dfd868e0c4a6fdc217043608146444df9868e1e3a6fbc291132d37d6250867f0cc234526f9c3cf175937661b18dd89bb70d246ed4de9814237a26b3c3471acd37be3e987dd0e1537b65428219151d31a629b8c689b07152c1b1870b02de360a6f5c2b9066137a63718c548e4b01ac0c442e78e4a0b9a6edcddb01093766112827319de037430b8dd9183d37960358b01003606226f0c1ef04e9377e13c82730ba237760368da09bb736dc5fe4dd98e2a2be26ebc109038133761b48cdc98bb183c62e4dcf8196091a6e6c68702fe0bfa643c537190d372e21d86be9b7b0a5c6b0872b0d6a36f26e4c30b130d370e19d86bc9b8319b46224dbd852e1cac1b286b718c536ae22e82d09b5317343444da78c22092a3c5c54d0f15364663f87e89b0f344c27e4d859ae613f26c1c71503591cfe622873f035935fe1d08d778a3e14b422d4d7183a634126b7c1ef19dd355e1ac8d56956f2be455b8c1e9acf1afc6768c54908b14744224d638d6e08a41984d618692076c33282cc9abb185c31f4d578fa61f6c6a8cc4118fd353e03480889a0703446814d45832a0a6466e4d41868e35043c74d1d81fe34725ddc1551775350667689fc9a7f12240974cbf8c821b6a0d3c60f197d026e0d380d1013507de03b81f69a7314ec2994d33829e05540184ca78a6a329a692c38b0345348e22e84d289930e34656432b864e0c7419584c89a430c9c18e82cc9a3b03f40184d158536193a36dc6db0d9d344616682cf00a2078a682c299006131ae29a838b18d61332681c539035133d6656801700920f1c20e4cf384ea331c13c4cf1809e107a264cceb09920cc266fc04d0af5331e0398da0998b11741694cc385360cc2660c37706f21052630cc6105a532fe0ed824a996f00a40c44cad883e105403783c683e701b40f94ca78716114a64ec1d90495323615a8330990f05640d44c85869214e406881a90582092a641c2290081319e28b8c6699030d4c6734c7f8dca0daa63ec9fd028619442694c778a9606ba638c34d01a20932637c367066131b60b7854b035931ae296845298d30d240ac80d10351319e1c584d298c7163c62f81ef05f93186193824e8ca7194c6d14c5f8d021a142c740b1852e02c262ec34903b608941244c5b8c4e18a42c747b187961ec2382c6b30e0931661f38d1c97b30cec5ec4c038cce300a16ec5ab05b930ee29b8c3a98af16cc416444388f2110a34ac10b0d291e562a88794806b0f5c01a46d1807e1b4236ac3750da91c861ba872089330dd424c429583960a52111c1c9044510961b9842497b70d0c5ed4c458aa23112385c35d0e1531561a3819e98a70f9c6c846cf807e1b3a3bfc0650efd309e23785bd04be377a15dc2bb184d065e2d5819688bb015422e43b7881a0eda3c1c07b0f05079e02a81e6989f055c0d44c03852e05646014c498aa21f4c66987dd035e097c57c4c4586c61b1a3e2c3470e12335c3c787c513f91c2e2a4870a98871a04342860685bb0e6c29c82dc9883154466987dd035a0b7c3634c3d8a86157261dc1591873199c2684c3586920644062872b0a4606a2618c53f0ab91bbe049803b0ddd30be2ae8c2d9a6a1b1a615c61104990c4e054819e85d31114226853285cf0ba418982e6984f04e42cf419780a6065a612c06b1a5100960138024984711243a44245809a0912610c45101b11b6e36d8dda848b16a412281e2946312dc5184bed97da2c0260fc551035d30262ee8cf10b81301e1a386be980b33541b5411580f6045237fc77709f51bbe37f814c8dcf084c00641f5846e0032005c439079600f424387b10ec6002c37780b280b30164098807f0dce1c040fa4c03861e0b3a5ffc0531acd17be2f78d5297fb07641234bf58b4e100c224839e97e7161c30a4bef8126042c0594695887a1a523d4c7a91a460e1a5f6c2ef1ad52fae2a28b8097cf06440c981be97cb172c0fb4be389de0bfa564c25d15912f7e1ab836a97b702b40cf46078c0e18342c74bd999ce1afa5eac5530d0e05fc27d47358e4a1cd25e9c6b70be214ca1c7c489071e107a5e8c17702fa00c25e7c5430d6606343914bcd893614442674bcb845609e25e4c41f082e17241e34bc7814e33f42ae4bc588fe15040538bbd99fa157a16ec5ab05ba37145ddc0cd03512e0e296852709f52e060d78b059a1a1572053c343014e067a13dcca7176a0f44658409b813614ca13bc27b064609da581c7ab0ef92bfe251814095f30d8c2a886c8957316a40f147c582861f1255bc0dd1a2907862d481e08887108c2214a9d83da359254dc6d90ed5182630786090b1d28061ac86c691f30d0432c86bc816f030405b803091cb0a5c16748458a4e1162397c5a71b8910fe397843e9083108c21f47df8fba1b223e8c2470b5207923e7c3470bea1afa3e3c49b09f11f1632882ce8f6b108c23a47ab8fb21d6c2ac479f8c220324126479586c61b1c3c9c715035d1e2e31186c88e1719d436344418e1611023acc0fb04f11c2e3ac870a8e5f1cbc3ec478180a2077a39fc1670cda0bfa39dc5a503c1)))) (q (q (ReplayFast.packedGroup 6 0x1664258843707053c0e5a98b4307a22a3a780c5970b2a2d2215ec06d05793bfe27085bf0cf500061e584370b360ecc000838685eb0c9c17a4efd987a34f472e4efb81be11fc74a4ef98e661cdc77bc70919ae1d6c54dc19d13f9151e60385470846372c05285f708ea11c403083a91535090616182409deb01ac6e84ef3818e068a778c0c90119374e271850c8f5310f401e87a91ba536466c88a009d33150c74c8a009a6b15142af8d3518893bbe296852109993b2e2a18eca9ddb14d42664e4b8046392a732c7870e12335c62a8c0701423992775c54306760d642af87850f0e1e343ee8cd70dca280435e836b0cda194418386ac9dd3145c2f1841498070cfc3c7478b86c22e7a252c3610f150a861a58c0280b30a842524037806e0162179c3cb05e53b9e1a58d331ae20b4a772c98d0a12264a509c35d1425380619c8e0098930d546244ee3833e27aa3efc5430fbe1572770c35906aa0d4c50e4eab86f2073c7554edf995632345d483e1176d3b761a286bc9db70d0c0cf4ed99aae1df2010c021002e0362700ce01033d27d62a185450a7e27d276bc4c31c113b562d583a29da713041674ed199da1df2767c70918aa02841a4824d064e1f12668c7c518aa0c9c6684b8784be307a087c10f021604445c34ecd8f0e157a0cbc1971a412e1608c811717092f062eb858e971b1514383870919a61e1c0d781110abd2e265c48b8d02262f02756cead117d3ac675888be9d2f142424089ac97f31f5427b4ba39d2e2fe408c8b8c873b2e8c1ce4bf99d2e2fe275cccab1bf72ea475c8bb6973b37ec5db820717392e26085810f17113a6674c87e69d9730b42af47df8fbe1e12764c54314013b1e33384d4827704ec0af4ebb839a3aea762c51708393b0e20c8377071a163a760c3fd08313afe1ac870481a7012c0694cf3864e0a5c6794ebd80360a640a98e22990f0d2c6434797893e1e5a2cec29b0b3931be0c98c6e9bdb37b410b821b16613ade19c819e99573adc65583d119653aee0e882489d730f3c5d74eb787ba0fa46504eb58b521852759c3a103453ac628488c48133012c04c4eaf82ce13f2756c507118d3aae2eb86069d530d8c5f54ba19742085c10c8bb697432e8410d8c9a9d4f16842d282cc9bf7081410d8c8a98c3264c2828994985f271428289ca974701546304b9f8a8630ba5cdcdfb173e081c10c8b9a973f37ec5cf820317453a9634e82d29d470d2c6b882cf059a07346994b999d462e740fe8b989d4708441028c3e9d4314e42294e9f818600c23cbc2990f2d1bde2d486f697e716045f94e9d864e0c7471d4e9b88ba133c16484cc99731c245ed4c8d995e32e41ee8bb28737169c1cd4c7b808a0b4a4ebc339066e0cec4eb4b0580de0af60238088842b151458281ac841b0af46464201836205020ffc1ff041a080410a8b9c841b2e641068c3e83ff31ec5db81ff191531861a4804f00a63182682c327063a0b4a675cceb1a0a0cc274cc75b0abd3a5e087811117653a562a283571a1b157c68681ae9d2730140d74e91818a07025c0c54506ae2e02747c5ff17b132de144828f12712ade0108cb68cc71f74669822506ca2ada32fc65f0cc51cd60c987350375078622e81e11ad2068a73fc3470e12335c62a86bf014239fa39ac33105ef0bdc39a4e6d803239b239ac13d0c9b193415140e18a9a038439a4d03869a340a627c537069a032c6274e8d8aa635e2733c3651ccd3a2e02882469d130cec35f4e878cfe128427b4e858cfe1a0c304464b8ba6192a739c61118e11cd63118e7285cb0a4c1a98e5d0e6a0b9266accd51cb90ace159878e9d0700a401181029d0314d4299844709a939fe2fa824a9c530d6471444a5894a193a73ec68f0d36193a73dce750d9139e666987dd156d39ae3c789fd028639aa73bce6119da23e2738c5531ce139d61a387e10fd231fe72a8c7e9ce7108c23d84749ce3144c6bc4a4f86a60d645274e6f846a1c9a2e4c5c90b1d39b600b81029c0f0d9c7034e6b8ca2336272ac3471ca90bd617a82729cd3197c5cb4e6799a61f7439f8327156d39962fa81a29a4b12246924e639c5e14b46a142b3856627f2730c33f02961e3a72fc7331cbb0d4c1b54ab786c62ada636c35b18d9396e30b8cf29cb31c243c74e5780aa131a72ac70919ae1e3c729c2b113f9394610f87269c9f006c01180848cc7198c2c74241809a0902726c37d06ee1332725c01702bd392606d8e229c8f0b3c02882cc8be706842f940d58042005c06a4c4186ba31043834e458aa20d8c0d64e4386c6310260fc363183d39061cb815b1a0d38fe29a845b0a5a135271ec049034538ee7118047059537266e489969c7314940dd4e378772107271ac22b017a1bd2719c61701ba09da718c511093638be1c58d06953b05ec54e4e2d82aa38ae0ee82d09c5336443644e2783a2073c13a4e258696321c0ac85f28f272be41b185510f25356e13c827500e6356a711c2cb1c26078a710c2970cca1984631467d8d6e19f270fc49b0a2214d41c584cc9c3b11dc31f4e1b82f605d40184e199c2a01dc1394e178a6a3362170c35d0aa2311417081ac99871ad4661404b809601341684e1584f209cc6e6c5d11b41349e29a8d26977714e41a58bba91330d9c6e64897912e22640184e0f8cce14dc70745f39c2617cc165473f8aa20d8c66987dd0e7d) (q (ReplayFast.packedGroup 6 0x48631e821d0a06001435a8ded024216b420981738586380c33541218c7a00142db8ded0b2e07ac09085a900be086c54a8a7d04a21b3a090c21d0c7a00142db8ded06e207ac35584b104361a4432d8a9681d7086c5484005843a18f40f58047000a104c04780eb02e6048410c8ad282e707ac31e821d008e0014209808f0a1603aa090c1eb0c7a08740238005082603ac2db830281d72d0c56d84b302562c0457684e30762158c38d4005843a140c31e85230a5e13340028b4316f203ac0b98aec81d712c428183a50a5214bc0b384e309f22702002c21d0a0614bc29184cd008e07ac19683250b6e3c040028b4905be03ac577840f0242081c592440f800a1c7a16fc1eb0e9634043688adf0e3e017c160840f0b520b1c3c04005800a0b7c10e81eb0b6e081c58b84b107610b7e00282de88b7081c10c8b1485bf05cc1038ae082e7011c0958b0080cb081c58b4005843a16dc281852f0a4613340f5806d000a0194075874f0ef605cc25884b516962b543208eff05ae0b7c6ee8b290b02017a0b9c4e30a520e94281852f09ee011c0f5817280cb14a41d2821d0a0614bc29184cd000a13dc036804703d60cb4192806502422bc457284e1096205ce533848f010904860368b0105de048470a81f280cb0874281852f0a461334002863d0d5900162db821d03d631343ea800501d6116a002c5d51bba0b5c29783a50a52087428187d509f23134336847703d61d2c3a78d010e0633dc23580650a1612c46bd800502e5142e10c8b2888d71f54626845b84322b8a0b9c4e314e6142c69a8172843b192c2df821d0c910fe62358754843b16fc32583f90d1e2ce410e820b152e116c59345bf8c7a192c2df8b6c8e3f086459b464b8d520fe431e8b7316da192c62682071639103e02382c11c9e058a1fcc40f0d520fe2355c21b1529196e2cb86410bba1e7468087b91b260e241c1865b1e3a2a421fcc63d16da103c1fc864b84362a32207c63d081e2db4324c219165d103e207863d0b7f2cc46f6820308b62c7a207c6ab0c7a165c2df81eb081e082c2ee879b1a921dfc3248dec881f165c0f5863b0c6a2ccc6f68b350f52081c2078aa3162a049c15e46498c92192a355cb290c7a08645a1464b88b62b821fcc0471682165c2df81eb0a4614bc04784cd16e217743ce879b1a02352478d877f15b20fe45754385958e2d1403083848c93011c2078d6c80bf014402f445b808e103c6f342c7865a0c7c32541eb87920b1c324845b0e9207ac31e846788ce0f5c1e88b3e88cf2a2c1e58a8683d70b1c1e4845b0e9207ac3248a891e322cea22dc6490792119c1d0845a8c7314c429186aa88cf14c429184670c721aae22a824508a518e631e864888cf119c32480510b4a078c16381eb07920cb418f8d8d0c72308c225824c8c7318e45448b4f07da2d4231cc63915160f4c546463987ae0f6c5ae445b88b6091429885230c7a114a22dc5310a461c7c22e84550c72116a233c649058e07ac291852f0d56395c2338f0e8d570c7c29183290a5e199c26886ab059d1c7e196831f1855192638f82c703d63c0c5478b5307b60f5c788864916c51c7e0f582c70e3e235c54483d9079e2a343248a8691af07ac163871f07d20f741f88b3b0c922d4238fcd4d15160f745a7464b824e0932163c2c700d207ac38f806b00da009c35b832d0d6a0c9419481cd04e6235c1e08f0d0c962d3c5608b1915ce2d4c12d85a50d26163c1828b5b0b8a0b8c7858b568c970b1c0f5871f11ae3c3401386b70d6a073432585a50bbe163a46bc3c908ba1d243dbc7b701191eee232811111ad1ede196831f0f3d1c7e1e481068c93192422e464b96860f2c5b1464784062c6a1e0c3c10c8e2d441e58b5c8c8f0f7c1e68b4e87832cec59f83d3168107ae1e481eb1e260f022b3c32d063e077c0f285a9049907ae0f5878304362d0c059c783039a16bc3298f2080231edc3dd86cd0de2004405943c1839a07ac54385af077b194c5418783040e2a3a0f5c3790d6e0cb429886b5065e14a41928523065207341b783c10b2e0fa432386530c96163c2d885cf0ace015c03c807500de0ef453f830504fa29ec5418a9715260b8c13281c71432285c50e81eb0c3219bc69b456787820fa40e686470ca60f242b38697840e2a0a323c3c107ca0fa41e482d58b5a16a42c0859706de0c9419482d50c8e015c03c807b00de29fc5418a8d15222a5453d85b917ea2a4c2f682650e3e2a5c34b82fb17c51c7e0e3864105c615fc38f81ea87831e0c1e08a8f07923c4e03785668f0707342d285c887830f9c1f183c916c62db43c183c11e2635cc790c205163d3c4e34b83250652344c182478387920f04598832506521e0c1048b1e97c71ad42e98f128f0735cc5f187829e3f354c31f4bc1934e26742ff89408ca71adc35a8379178118063d286530c013c762fb80071b453b4e1d084c31da53c6e1e786ce9b27165c1f48d928c930154196831f0c912fd635b832d064a173c37482730c5519263248bf504993c661f1863d169d172635b86b506f2172278bced307413c5621e83869e2713bc3444f1196da0f745464f0f9e1e2a345a883d116813c3e7878a8707b62cea787c3cd07ce2a22786cf0d07aa0f8459d4f0d969e0f3c59f41f983f20932785c469142d3c2658d8067169d3c1e35b86b5039a0ddc2d7858e9e0b) (ReplayFast.packedGroup 6 0x2a4a080c63516ad015e35a85ad0826015a044c0470c2e07ac1968529064a0af46a7808916322b0413e806b04ca28a446a81bb01be27ba076c00301da001408082de824f14a429785d71ae601ec6ca82f11a320f1c1fb84fa8203000c07685b300fe164c2fa81eb0f52040410d8a7904822a54128836f0b6607ac3678a7d00be049c258865b152e081c6cc8a82824f2a341fb82d48203176c6f640ed800201fc0f5859316761ea4553820704362c64544806d024e15aa03fc00100fe18ec5aa407f839a1e0c03f8b750b52194c58f820501d70014547407f839a01fc32985a91a260fec075407f840e086c541800587f604ac5824003800207345a7878316c6000c5b285a90ca6081c58d400380022d3c3c18b6301da00045a7878316c600145b48003045e2cfc2cb8a7703d61abc03f8b1b1ae601ec6ca82d705e22ba45b586410b6a04045b385dd0f36367c33d84d909ca0f145ae83ff04362a2a080c5b50c82165c1b785ed18ae19dc3ce879b0d861b043d28d011b46367c6d686030392001c0e5867b08661ae4137838880ff00045a78783040e2d8a002c001169e1e0c5b186b5039a16b42098653000a015e3518172800b2c6c1058b2c800700045a7878316c618e40f580031552002c5b2800501d9002e35b8eb4800b2cfc2cb840f1a021e743488b6b0b6a1772001c001169e1e0c5b18b3f03d601346b481e3054a16b45b480050582000c56b400580022d3c3c180ed16c5000e2cb86cf0db634042b7874480030014080800100062d8c0058b6900ae01fa076c2191659015e0f582450b52086c10c820715162cb458d8047189a017c2b38b6b00ae2b5a03fc005000618fc00080050202000c5b185970b6e07ac10d8219040e2a2c5968b1b189a17445b5846115d217746be877e8017086c10c8a8b011e2cb2001c6370b4a00040808005074a07ac35b832d0d6a0c94291852f039a2d943188b670b7a17b4001858f0b8e172c5b58b1b1e12002c554827504ba08141018a8b165a00fc047816515862da456b84d508de28c2005c1c70b360dc4207873d1a921b346c4864116ba1a7c5b44003803e15ec00080050c620cb418f824d00061a9c5964003804e0cb4192821704062a2c58d803f04f22f92000c00b0c62040400084370872000c5ba82451555000e005862f00160404000843903ca16dc21b81eb043a11941c24001801618bc03f800b020207ac1d78b751556000456280f1163e081401f8a8e8003166c03084650222121c17987630ec2000c3d28d011a921bcc00080ed0ada09fc30243af801601fc0f581e5043a1194271874d0eca0444243421d8b6e07ac563805b0ba2086c10c8a7b157a31342308acd156a2bf43bf41e581e2046c103821b007e2a0a08dc207154101fe08d81010016001431c81eb01420cb418f824d021a0e9403f8b75158a08ec0788a05163e105410186a91661046e317800a821b0184232810d0f61016e56282071575002e08081eb0016016c5be8245155e18dc5bb807f8b6e165c604405b801604040f5859b086e046c549805b00720e1c3a386eb023201fa08dc101086e17d400580050c7218fc0f586b7065a1ad418f81cd0b4a1be420d84651596093401fc0690235002e002863902020e941d7846303d61adc35a85230a5e073421d82450b521854117800b007e18244478893083210e410c8aa300be023c26a821d156212dc44e403f8202118c12280050c721adc2d48615045e002c0f5858b007e10e410c821b040e2a8c53c8aa100be023c02385d5043a2ac40f28ab300af0a9465f403f8202118c12280050c721adc2d48615045e002c2cb83a503d6298420c803f070e340402b400b9556045c005403f8b52091401f803d153211ac02f82191545015e23185bd03d61d2c3b183b3090e015c08482be8877001431c81010c7e0ebe23181eb0d6e1ad40e685a5075e158c2c743af88c6172c2d281eb0d6e0cb435a8325039a178420d84370c6e2c8413a825d145104060808b43075e18dc5a243af800a2cfc3248b4708c619245a385bd000a0ebc0808b430b4a2cfc31c81eb0d6e1ad40e6841b0b7e10ec3d98aa50ea20ecc02b805b0c4919261d785f502022d0c2d286b7065a1ad418f81cd0b8a163c00f81e3049a04045a185a50d6a1adc2e280f1162e00941028625950e046e08d82be8b7f04045a185a5000a18e40f586b70d6a073420d85bf0b6217142e58b47162e17b46cb45bf8d6e1ad42c78025114a17dc3188b470b7a1894129825d17ca2c5a20dca611126106a1d7c101168616940028b3f03d62afc23285bf075e1d322dfc6b70d6a2c1c6148b17168e354c2b1c5eb111d0ebe3d78c270c622d1a080c005167e07ac2db8101157e138c3a887a303d6086410d8b29150e023c78085dc8203158c2db81eb0432086c1038b29150e2c5c0238069011e1ddc7808b4b0bba1e6c6a483af0efe13645728b0105de04022b1c005167e118c2328b47157e03c403244e380c2119463c446b8d6e1ad40e682450b522aac20dc5e10b1d103e01e8f14876336dc556421d886e10e456e8245153104862f58cc0800b0874281863d074a001420d812116862a3c1d884131c06316456d43b18c7a04845a18005151e08740f58b790962314c39e87431a9233dc5f48dd316f62bb43ea8b1f04121a445984121800a048416fc21b150d))) (q (q (ReplayFast.packedGroup 6 0x1e0008e57063e0ca4354800708063b4a003c00b0006001c5b1400b8d52000472b831f065210246c68f16800f000c34d8b690d52000c59680011e0e395c22e831f0652194416784c307420ff40038b670ba2082c58d40078bb6185c69f40038002395c18f8329000e000c0058d75098600d635482ce801700d40008f070016016c2ea845a80cb2d542318b7c80b7000c0008e57006a176c0058d2c807f0d1c6738c068017000c00380010b5e148c297808f001500ce1878d2c800700d42ed800108ba16bc1bb86b70d6a0e841fe80031aa634fa001c00107fa0e8401a85db08ba34fc00083fd0b5e001c6a5800308ba00cc3088b6e806700042d7800709fe3c1c2e683fd006a000c2d8845d03d600cc047845a806700cc3088b7e806716542ee86110f362d5459080331a92019c6c440378c8236246af865c806b001c00180010b5e1174291852f006a10342058b75006e023c02f84d10c220ff201bc007000200d4206840b08ee3c1c72b85af08ba0ddc35b86b51662080c58f8d530baa04bc69683fc806b00043a480070f6e1172003c001000e00d401b80b300023c1c5a985cb00c900de10d80358002001c2d781cd077a2a22003c3a508ee000478385af06ee1adc35a80070b96354c01a841d0002117423b812f0e9100d60008f07000e172c3548dec800f07ac0008f07000e00dc01a85c51e4100d6001820516422c8c1228035154100de196832515062a3c2e282751526118c12e85e11451001e10d8696800700042fa83770b5e000c01b8007151e11dc35b86b5040e3c7c5414007806e000422e85f5065a0c7c1268f0700f601f42e8803f000e2d4a01fc07d000211742fa832d063e093401f8f070ba200dc03f846500b501fe0008f0700fa17342e8845d0bea0cb418f824d00f6015401f812516020c9419682730a520ca429781bb0a020c1403f80890f76044412d88d111fa05bc570408995762ad41718acc80ff285c14388e080fb17d401b8e1c80f7000422e83f5160a03243a44037800211742fa832d063e09340018f070b6207ac3c185c50b9600dc2068ef1076d00e62328463159500de5448a93150617b4231825d1b362c1a001c5f5000611dc0008f07006e1e0c2e7863e806f000422e832d063e093478381eb006e17142e585e10e92032401c811911e500e601c846300cb081458c4039840a2c8a01bc00108ba0cb418f824d00fa11dc78381eb083a18fc3a485cd0192086c294852f09ee01f423b841d16da2d4c5bd811909c223d2005c05f09a1000e00080030bea11dc22e832d0a62148c28b83fd08b231c406481c2800b0cb418f824c800700041d08e570a6217d423b874908ba148c22c80c918d2070a000c001001635cc16b807b0bae1e0c002807d000611dc0f58325065200e408c8d13078e107c27884ef0a222bb417f803715b6014416082630acd002e00280010f06086c79040018002002c5a9803984360012005c00500022cec01c800303d618dc5aa859b086e0e1c3a087a7001608bc6d6863116ad002e0008b3b000618dc5aa8437000a00e40f5859b070e1cf42d2836f0d6e1ad40e6873b0af6007c2c785cb02022c645ac820905862caa002c00308ee18e400081eb0d6e0cb435a831f039a00142d2878316762a2437c863716aa093421b863116ae106c01f8056800b00040028a8900022d4c005800680af11a4560400b80022d4c00582191655002e00180011676002c5aa81eb00ae31345ac8b5b0b6a03ac3548b508017000459d8597000611dc31c81eb048a002c553822f007a10e42e087411a021bc43ce8bef1582001c0788b570b661772003c207163100160e68005000e019454885a90ca61a5a032c06f00ca03b41d88065011201fc076859700061704680879d00de07ac2ee85b9024e2c82076c3790d6e1ad40e685a90ca6163c2e78207164502261bc86b70d6a07345a28b470b52173c2c74065839a02245a285a90ca60192044c1eb0b66000c2cb85dd0f3a34042e0806f039a0ec412285a90ca6046a03fc06f008e01fa003c00506f2000c23b86390d6e0cb435a8325039a2dd45a182450b522aac329858f08722c7c2e78b7704ea09744ac400583d60014003804700de02245a18085023e2b14092869515550226037804701122d1c03f8065039a1ad435b83790b9e163c2d68b411692164c03781eb1ae60b5c2858d950eee2b945a585b50c8213942b94089808e0224076806f024f073432985ad1ae6175c1e382eb0a5214bc6ca86fe81db000c21b85930bea0de423b863903d61adc35a85230a5e073431f85cf0b1e16b41038b2501da2c742668f05096203ac3a0856d0f4e18141458a5081db2c9403785230a5e0ffc6e88ad109aa298a075cf051a021e74416408980de01fe1ff808a800f00141bc800303d61adc35a81cd151e2a4c54385930b9e0dbc21b858f0b5a2a5403f882d0f3a1e6c6808d9f188e3c141c18007151a18042ba86970b9e35cc03d82d7078e1364277867b152d01fe54785b90b6a2a0c54b807b0eee37b2002c5f50c2e3874001c001000601fc2fa800501da02240758b5281131e0c54484110df218cc163808916ad03b60028003000203b431e8b52820316c42e285c70b962d5c5ad8b190bda19040e386cc81db000c002878300fa37b41028127163d001607680030436000408080050c6a) (ReplayFast.packedGroup 6 0xae16182e3005503b6076855e881b122c1284121891e0482204c339024d01962c685850c2a0df41bc888f07ce01945b243c586f20ddc1e242e3894a0b8a203c0c5048d05ce2a18172880b140c08c4403906e204c5818854805f0de40178027030613f42aa43ff986e083c10981fd19110fee42e883b094a206a1fbcea911550fd635f8c07068a217a1f4c00116122bec2588b1087cf223443c85ff11210f76587821316ed0f3636f86be86db0cb41b6405787aa0fbc5d2403980ae00e45b3846f1585015e1be837916ae015c5a743c588ce2d3c54483e316750ef65f38ce3063e0cb41d9c001048d0df61be884c8763140c1d7c01f024220c21d6c0fb1c0d0df6415837d070a21721d3c3a71126120444743a788f211f4446437d86fa03b21d2c87508f221ca1d0c51502410e260b181a8870f150c36243858c2e3afa1c1c35d0e090df61bd8377040a18d43178ea086df03743c9425186f60ddc128436d80020922181c7df15f20d6443842f3868608ec0cf402b915e00ac43742f180020cb418f824884a314e412842eb9046207c4238309066a33546364263869a098a171c8610056221a16fc3dd174d075e0eb806285ab34f41b542c788f2157a161c86700562292120c1590481000e1098002857b1e146698c6c84fb15042a2887484df14d426a42658002132a131c0c519d109761bd83770a721234128c0c708a909160638c8684830ddc1be85371d8d087629c80c70351082e0f182d0841333943c74205900a07e6015885483eb22a4015886883d70d645cf41e582ce19b427e41c78f0e335c47c41738906157a0a6c001161a084c5ba4119803e20c2033c21303fa322a00fc0670792009c00f808a80cf0ddc1bc8119023618f4033411b99560f6c1f883e719450466033863d02360de41bb811901670f341ec8baa80cf019c059411b86f20ddc6fd4119974a04061f28bb081670de41bb80b317522ebc1e58bb281670de41bb80b307ae0f8c65040b386f20ddc65283d1195d019e033837906ee046203ec3e91be500ae01583c9004e007c045807d00560de41bb8101016604660888ba507a62e9a088c3df079a2eb2059c37906ee04445d98ba7175a0f3c059411186f204441e583e1175e1a945d8411186f20ddc5d48ba507aa1a945d5410180fa00ac1bc8377109a04043c380670ac20f8c1eb83ef19421a94651406787ce019a080c3770e12335c08c802b06f20ddc078811100ce327c1ee8ca501671a9413d4089811237e203ec07d1099023e7688bda80fb11dc08d807d016600ac1e4849080fb20fc29a808f00fa140c3c38560816711dc24680b3107620dc2a081111d9902ce2468129023611dc0158347031a1ac41b683770fd620ec41f88370a82108c2af81010f0a1e1c2fa85fb0bfe17dc3ae87550e12335c05988131bf231544fe803b026a190c0b9881f029a115c37e881b0d9a1c84310854682e70de41bb82b10a26211c1d386a9191d05960e481cb062d046e41d84770056213428485610f0e1c246fc8cd713fa12bc3c28199031a1ac42a087550846070c2468836820310fc603402b80562132075c0df183d023e1bb837d1a0e01fc0e3402b811e03ac015883710620ddc3c3870919ae315460380a10bea12240d1402b805604043c381118e12335c62a843d180d040604780ea805705940478831068e00bc013801f06ee00ac0b9810102221e1c075848f1146225c3fe8423062602a4220410182e6046c0b2808f10620d1c45388950202157c3c3848f0e120c4c3fc41738236023c418837d02e607944fe87d90dc61d6c6fc81431c5e03ac45341e5823605cc328883f038f14d472641739062046c28b883e823705944188489011e0634358811b0202157c3c287870e12335c6fc8c5513fa301c2578755086a20da08dc1651062123c08d4165909a023c1bb817302ca0404732855e82e7023c418837906ee0df428b8111082a1e1c346855f0a7a14fc2a084f7114105961bc808f06ee327c59e8b3f03320634358836d0a76338c29e855f0f0a1e1c3848cd71bf231544fe8c070076166441b80a50bee10d43aa81350c86059425786d5093222743f6876b075a1b720b2c4e709b632a43478ca48223145c05940eb8202157a047c831109a03ac047847719ae301c1bb870902223152047c787011e140c42681010ab9049e1ac836a823737dc3fe411998aa301c088c0a10bea068c41b41018a8220ea078c3470e12335c6e58c5481db20dc075c479107502ce3848cd718fa37e2047c477024102266768c0680ff19440a18d4080fb0ddc1be870919ae37e44fe81430ca2135203dc0a11acd019e1bc837707da0f6c64f405f8a5a382202dc04319e100de095812503ea2f5a005c5b507ca0c0a003c5750cb900163a480c908b9000e1078c988003000c0028007165a000410c8b62800300140018001000e2cb478385cb0c8d001e0038003000a2d740008e57054a3c1c2d7845d03d6148c29782c300be2da42688ad707fa12d40058b630b2a04bc2e785d10b9a2d3c784803716d5002e00380011cae0b0c2d7805f0a4614bc26883a10bc23c1a002c0010b5e1174196831f0016000420284071cae00141618dec800b000422e800700b616bc02f85230a5e13441fe844b0892001202dc00100b610142038dec80b7000418f85af08ba0cb4005cc2303f1)) (q (ReplayFast.packedGroup 6 0x1af21eec73906d50f4660f8e3315f10f3623b812c878b073c0e88369076d0f062a186c8877b1f7439382590d910ede07d8272876b312c61f43b1861239fc72f43af8e6610220cdc1cf03a60d9c0bf86870609044e089819b18320f8c609419b87a20f5c60a411397222e3c1e58b9281df03bc0cd8c64821f043c5c28b8b02262efa0fec27903fa09ca1d3c8d108f2233a088c11b1dbe04441d2c0b317490e8613c8e2704350df660281ac815302a4700437b8356375a1bcc4a302ee13ea014c0290046007a1bbc5430dbe23e2104c339041210221b6c70919ae39aa195c4d117fe1332194c5f500d10c963848cd71bf2338435e42438ef2365420a41f385de07ca11fc23f04860cc218fc587061e0a5c2c4858103ed0c0e22e86f703450bae03a8d1a83cf068c0f3800c84fb37e43778c54803f007c7514271803e3b9a12fc01f1ae1097600f8cea84b7007c6994251803e197a120c01f1c3508e600f8e84846f007c710421b803e347210cc01f0655081e00f8dbc840b007c62141fd803e17ba0fcc01f0c1107de00f8c6283eb007c62d41e5803e317a0e2c01f17a1053600f86068253007c68540b7803e02da08fc01f1ab1041e00f858e8063007c0184105820a2fec2328cb4820b118c2348bf68023004432e408780de1efa035c30f1a5501a62a183cc804b2fcc31f400b804a002c000821904262bda031c3091cb90096012800b0002018c542820f1501018e0008211042e2bda012c025065a0c9403180690b9607dc046811f1b7501a600f806300161a940358329064a0bf427a85c7038a1adc19685310d6a148c31886370c7a09d422c8105076e0f04417858f0b4201a4094406b8d1a01ac294852f1ada006c00e818909ee17942e440638d4a1a34005832506520bfc03185cb1bb9018e1da852f0a5213ec0058001011a04ac0318069841e07f458a402580160004585820f1661002e353800b004a01a4547812b00d2023454740698002084458540258016041c102400b8d4e002c0fa8049004a379c00081e5001a2c2c1f5821a804b021c35b800b029a169c3178c7503ea0124353832d0d6a14a41928de704ea081c128806f00d601a401285d9037607e411c866d13de27e45168a290f2a08dc2348aa88473097c11c8aba83f300040fc8b0a840f00041ee4087801607d41208207009205340438125030a2502103c6a7001607d4103806d03cb084c0f242418d4e002c0fa8251040e01bc03681fd048109460058dd503e9090658f8b1907aa2c6a11cc5310a52148c297825b1591081e0248001161600041038de715e907d635381f483f3081c57a41f5840a00040fc8b0a830b00040fa8185161907d611c823715590536000832d063e091c63a836c80171a9c000800b161605340fa81f984222a3a0fac32d063e00041238b0b03f207960fe8b1e829b1a9c0058b4316c607d4353800b029a1aa40008b0b04222a3c0fe8b1f1b3a2b6c0368b43065a0c94291852f16da133c2598a07046e09fc5558a2b0c5e090413c400b83ca002c1024241808609c2005c0010426081c57a8d9d189a2b3c589800b04371aa45844205843600041098a8083f3007c02183290a5e073c6ce806d1b6235b40a080b683cb00041098afa829b1a9c000814d15f6084c5a1414d8d4e0534291853108a60794000832d063e09243538b0b16c608e421b8a0503eb0f7c3548b6c83cb148c298845300020cb418f824903ca0f8437341e58002084c0068437140a08ec54f821b051a2a0409288f0830b08ec54f4129878214bc29184cd000214c42948185001a0fa43cc8a6481af04a406b41b988fe33320d2c35706722e340cf41238352133c268804f0b56111c1cf412197ce1caa08cc327063a0b2a02ac05508ba115c26340bf803e02e474f40b5803e02fc05a40ed98c2265a032c4a50e2a153a01cc5490d66124c2ac87850fba1dbc36386c509da0c541fc401f9056007c14887f2805f30f469e8408803f007c0de8204804f03ec1b48d08803f009c017851310ba20340df884d04fa007c0178379105620c401c8785081a03b201cccd30fba33240f28a00805f2034013837d007222840178503109a06fc2aa81910a6e338c1fb8325065a03740738279110100e6426854b005e140c01381bf0482145c12e83a70aba1e143ee882b10ba0fec201866305d500be0908118804f009c41d402b861e1cfa013c855109a1504013848d08ee123c202855b0f0e20ac66b87850fba04a4091833b0d7e17d401583fb06fa33a418c8d08805721342a084050805009e426854106f60ddc01c851d076215743c38cd703f2009c128845508a621ac06485f507e9009e42683b10a8215743c380390a5207e466b87850fba14ac1be858b004e00bc0de81b903ea00ac432886b11f211e4581886304ee143c42f402f807221341d8882b0a8215743c38cd70f0a1f7442e84a5140219b442a855506fa0cec35f85f50c7e1a941d0801f005e20341f3866310fd00e61028039037a09741d7882b034a21342a085030aba1e143ee8065101a0e94181885c874b21342a0837906ee063c5c0846f08da30645a68c9f0f1212b441f4065874a11e41ab8b81113611a43ef403986fa16342c2837906ee08140c8825d19c600e408f811d077a0f1430a80650c7e1a9420b403986fa00e2171c3690eb10b0e5c0825f0fbd) (ReplayFast.packedGroup 6 0x13b21cdc7a709e90026004839a82bb00240ae427d801209f200ac0090029142e00486dc89ff002436540138012004a27ac0090ecd13c6004876a89df00246d144ed80121da2273c0090db10e861138240819f0da40c986110692089462e845719860bc406781f51a8a0e82272c4150ba632b221bc38b0a2e10da271c6111a49138646382911329133e4d182998a122702100c225069a0da40c98c5d1986373c0fa82790742053c6a282990a5e0802265cbbb06960a5c18788e5153a00a412d821b1c69118e0688da681c303843af84a4834b15044dc411788c61af2075c009068a0d8c2af87050f0a1e1c66987dd19ae03ac6228edd0d7e19042dd85990bf21e42085c1a50216045c74a44c7852e1f1225bc7dd1b8112d60fc804c827b04f403b8188896707d413c44b188f2188c75f44938efa33e416342e186c61acc0c78cd30fba0b8439344678ca21ab222dc7070fa60bcc603437582a238ba1b9c3631c02310475b42b18a6a02fc1cb8d8e819b1c1c3c287d318aa372c2af40098012216a008c6671c3d0026414884b0a8603341ba8373179e1e1c2af86b3031a1ca43ec845b0e1e1ccc2be8579001215c42b4857706720d641b58ccb1d6e045c42989fd0d7e372c0ce82b105e6004222dc0cd109606341ba83730d66150c28d44418d0619fc08340cd819a212a06ec553038a06ea066c0dd100502f605e80cd0061037606e885286e314dc0be81c50252119a06ec0dd10b50c562f58eea81bb03740de84b10629037606e83710882063c40544418a861ac41ba83730e461f84405836308b50dc61b885430d620dd41b98877031e0d8c3aa87230f0a1f84389855f0d9212cc60f437189b2150c35883750ae215dc1b9831506e21fc40de880b1052063c1b1833b0e461f8438984410d92307c3e184690cf10dc623f8838862b150c358837506e6157c3c28755031e202c0de882905221fc206ec80310b6212c25a837506e61acc2a18789062a1f7c30b855d0f0a1d7424987f1101620a4144828f103220441b481cf1a1220e441a80dd06e112d635981bd0926202a259c469113d12c641c847f0fe112b61a981cc89270dd41b9818f0a8a1e2223dc4a302ee053c6da40f381ee03cc0184473843a0702237caf908d2307a22dc45b08d71394622446787262f3221cc297113101ee1c584390ca231ac77785f500f6350a232c0a11cc5118e32886bf0bea31aa1b8c37106e611ec239445b831e0dd41b9851b0e2e06b2224c33b17bd11061ab85790ae21f843898733188a06b46d98bde887f154c3e343b583423a2c0b1406780ce0ed221ec21b03750b2e21a8954847b321c0ac834b1c4a08f4165404d844a0c6c14e824919d20134018443b82e6066e67e819a887314d46a089fd02861f646f48d8e886f17ac244841e886b0d8423f84338c461c1220dc3211ad9104e185898c882303ec13b440f8cea07aa1e2c64f172e147c296845907f9007600e83c4863f007418f40b5803a02d205fc01d017d09c600e8270881b0074761425b803a096a128c01d04a1090600e82408473007411c4237803a08da10dc01d0435081e00e8206840b007410241f9803a07e20fbc01d03ed07d600e81f483cb00740f241c5803a07120a6c01d029904a600e8128816f007405b4107803a041a018c01d0061101e11f81e28807070c1a58c6e87f317d46ae401d904e0a2c00e43f58f5623e21e2c537025233621d8cd7317f10e760ec825e8737017404986d286f30a7457f436f8d020a7c17f43218036005c0c44319808e379a189c3590a8639ea006ce570345000e001800c85eb12347794275866a09d211bc30f046d08fe000823e85cb064c66e40b387b602ca03ec3e100f90b5619082f48567154c1bc4029803600a2101c32304050abe3058c82855b0d1c735409b8322026a0fbc36503ed09d618482e484b30cfc1594257869617ca11bc365046d09561cd839c84330c846794207861e081a106c0010419080e196821883a30a7c32741cf844a39ca0e6c2d50ab904760648da6803b080c40781d1039a096475d824b199e0ccc1a68827103a028440082ad05120d5400e8e0110a2063405081cf039a1ac462a87070e1e1f6c4fe82a9055e1c9c12a8257023a2f8200ec801039a1ffc3fd8275003a1fda156c801039a22144418275003a21f212cc203101e209c1898817039a0744107885106aa200419c818d0bea073c0e686b1180e00fc3e987d9060e1b8c1fc8df9103a0a9c156872704aa09643a94313850a0a443fa4203904e203c10182910fdd080e0e881cd041e200419c83c50406202213ac3390761080e0e681d1041e09d40e6820310da2f7c3998e7f1159083e1a684068407073c0e6830b0406083c186888b15ea2bcc395888884eb073c0e6827505fa0c641838ebb0c6e0ffa17ec3f517bd09d60e781d104ea09cc30b836e83a7150c5de419b867e0c4a0aec6570caa15fa016c34706160daa00ec1bf103a100c4008339003a00b41b3819b02ba10340e9866d10b20d6473a8ec883a7073c0e982fd060e102442c440d8e661cdc3848cd70eb6315442180a10a7e30c42af85030a0e11dc6e5882f1cc620ca202c5071861100e4008851103a39dc41e43f986920fe21fdc2d30d460b2a1fcc1d3039a0b3403f82ca87ef1b9420443f58e62334c3ee83d087d30c241f3c33b1902))))) (q (q (q (ReplayFast.packedGroup 6 0x17d43178d090d5a0c1c0aa835917b223ec47f84b111b1055647488eb055e234c23c843281c3150c0708ec90fce1d6c065855e81c3150c47488df11d60d7461682c6813701c4466809b0381032e2b288c08137154c28a834d0196026c3438e0706ce2f540bf82b31b8e01d40b8838905ae39b204dc0cb00e222f4465851502c6026c2f58eeb08ee03841ac85430e621ccc3ee8cd70d920fe474440e19dd611dc15983590a86154c19d834d03220dac18386ad0ca2167c6e187d30fba1b2430b863f0c1e19ac2c480e1013a05f40d9823f0f7a07ec1ff409b819601c445e83590a86232c043866d0d8e1f843f38cd70eb63a242af85f508ee1a3431f82f10d06145404d82f70366055204dc63f05e2154c1a681bb06460934124809b07fa13cc20a4163819614540b180cb00e222f41ac8543119619b434186c70fc21f9c66b875b1d12157c2fa84770d1a18fc1788553069a06dc0aa83270c9a0934251809a82ab0d340c883311ac6089431540cb80e2232c45e81551c0e076c0654155849e1a1c0aa424f80e2232c45e815503b70d642a1833b0cda1b1c3f486e503b30dac18588ba820723b447788f911b9032e28a810303661454081809d0566154c1a680cb0352147c29084f703b204e2081c2b30aa60d340dd84fd1706040c19183bb02e206a404f825a82c70acc2a9834d032206dc0d884fd020613ec03a852f094205c415181a9066208942b1415588f614541a681b7036213f4081807502e205540d441038a3e1b5a043c1c101a2040c681856f026e15a404341038382040c03a8d030572076c0b181cf1a32158c3418e7082c7340c06881cf0c2234942b141038382340c15c81db01a20d342a9816300a2093c08183890d1e1402127c553087e0e2427c41639a060ae40ed80d1069a040c2b181030aa6089412781630c26182c2208500859710a409442b9836207020edc1c1036e076c681814f0571076e0e08553036206dc0ed846285732eec68180d1069a064403a811f0576184412741db98d2340c068834d0322076c15c823f1ac6110427e85010a2a35fa0aac155069a064403a83b9023e330c15d81f9049d01c60e082cb00e109561a682dd04a90b2e10082cb0aee266a01ac69b00690b2e14882ca857700046f5427b84f601f416f8c9e855f0d8450941d99bea0ee40ec8665020e08a46e741d983b20d3416983271b9d04e60be81c5023e027a065cdf508f605f404e817f069a06440aa825b023e027c298842b1b5e0cc415c82bb049e08e46df86ad097e347a04ec0bb019501c60e08071055e02744cd8d0301a215dc1b483b502720fca2b8c98b061225e2157c2af013915b647c89c68713147c2518388897f178c2f4810687e708941a6819107e5027604e80710a2612fa21ec36908790276038809d097f15b42a089be813b070429b849b0aa60d342b885731d1a10fc34584d1034233a404e84bf037515ce627834d02ee05f40e2811f017609322b8cc4f0aa60d3411c8d79056605f40e2811f01761f422b5c1b9137d0fce1d98330876b0894681834d0769058e25187750c2235da038c16300e2340c1f981c10ade073c2b1c5631d0615aa2b7c55303760c8c739416387e601c468181c102ee058c2b4c05108c50fce03882af8a2606440e085530a72126c15780d1189e340c0a8808706a33a3421f85d306a10abe5e982ae86a3126c1288441021f0e54776408782fa06c40e2811f0de901c60388c4f0a6e07042a9834d03220d440bf817702fa06cc0d881c5023e02ec04f85310e6a0cc4151859f0b12126c2b484f7099a346404383f3021d15a62888d470922043a1a8c1c10aa615a40dd836906a201c424d85430a2613ec33686c70fce1d6c0b985728ad3070403885530ad20274081c513087d027629b849b069a064403a8103013a14cc35a800100161f341dc81f88ad3126c2a980ff01fa144c00e868b09f5032e06581c481c3128473e84fa80e3070426c80e106d208942b4817f02fa01c470a456989b203840e083690afe1e143ee85530376161400d80cb05af08941a68191076a33a412381a9047e147c16b86870c990b5e280857109f503862bf878719ae1e143ee854301c215d41ac8ec90ad215bc36485bb05ae0cec35f8dc3051216642f6864110f6143a2c2c1c1036e150c10d82250b0a19b434386831cb61b122c2c4a30aa60acc28085718a2a15c22bfc173037226aa2b8cd130dd233ba2b5cdf102c503862b580e1086a15fc52945698ad215c2031c33500c505c605d81708aff23e452c456d93a626d44bc89c7090615b22bec7dd188a334c6648dc31d12112432085991c86004a2b5ca25141e28842b58a1e8af3120c4d54577851225922b8c28912a115a62bb8571136615a44bf45758aea15de144895c8aeb15c42b9c9ab086a25622b8c1730f0e0a2466b88f912c50b2e16589908adf291450884b1148515b60e3855e8ad723e467c81728ad30c2432c83e68acf120469d44178776105a070ca3b141e038451e45638046005c0b1413d827a09ca0b8c0cb006100560b8870300290dd624f83748ab70cec72a8bde8aab17d42a5cd571d110e6e2cc839a87ef1e1c3c68e5507ed15266fe8cfd02e50b9e17387e28a8f0cfc0cf452d8bea35da1cdc39b1b59139e27384f08a57157c67c877c8a471c24668451b8d6a34c2287c67b0ef6) (q (ReplayFast.packedGroup 6 0x6f470380ab041e087c0e985410a61074e4df81d30871087e482893d129e25140c6833906a60e0c35985431d320b1c30b87870f1a09e4372821f024e0b6c18b420f844a3852055c99b12f624344c880ab07060b1c30b87871a121c245ed893e815715042a18a5a807b00f449380ab00a222cc147891e815700f4055813483b30a2c48f40ab926e150c49a81d9123e02ac29541d9924e1364055833b0a86201c74c8ebf0abe16ec3c3878d19ae1b9435e86bf0c8217d42fd85f709de098c3e08903005a19ea055c479125900f60e08135007a266c0ec80ab13a5076623c89be815715142af852b0f0e1e344a78cd70dca3a2422485f5060e098c48e855b1d9e25e201ec03d08f226f410789450efa0d143e981d90156355c4c0420f826a00f423c89bd08ee089415781bf018a098c10785f5047209b43e98e8903b109b666987dd1cf20f44136812d0632145429742af89f606fa055c135007a11e41b18e67060e07644de8e8f128900f61b181350a8a13642af87051d9601d43c287870f1a19b46698cd70dca391402e84ff007a0abc2be894d13120cdc039403d89b215142af83630e0a3b2c03a878519a6391402e80ab03321e34372878719ae1d5c084822f04c617d429b857d109e26240b4803d137914de02e8109104a25ec0b4803d132102ae3c28cd31c8a1e1c66b87090b7614dc4868825133225ec0b480aa8a6f1e34372878719ae1e142be898912360ce403944ff99a639140b385450cc6075473382af031613fa298c55f0a561e1c65c891a8a5f1f746698e4507a2059c6c244ff860e049a221c3651aa907c60f88276841f089410740af86ca06441a68225018a33a40d8851b03f207d46b7403d81c6110c420803d09fe02ba27dc365069a089427d8dd9041e03d4291c001049d14863e9877c89fb0cdc50644fb86ca06441a68225018a098c28d81b103f906a661a82bb041d02d61b2853719a61f7473c83d1063a08ac0f68129016a06a20eac30f03a903361a380cc89f30e4426943f58a120fd227bc62308fa1c12279c47912b513c6489808f13790a0e4a28283118512fe3be8944896b19b46c344af9a263aba250c9350efa247a240c7dd094a24b2231c66902b638aa1dcc481077110fe4d48509138d10e64898bdb128910ce4a78bc5137d101e2a082c6858b16a4203425588f2095215dc2c5057510ae2828c30847b0c9c11e4171866a05c21fcc05109c10c7e1b2831e86db0d1c1b643dd86720f721bec35706f900e6282803887e70d1c77c402d86a600b21ddc9ab08fa26721dcc479133d0ae619d81cc826b04d415c828512b10b7e1aa8359145d04d609a82b908f20b7a1c4c77d127d0ae609a81d9931e11e44c84135826a13641c482b912c6259449083590a863afc74a855f0f0a1e1c3c68cd319ae1b940d6805d0af902ae4fe8641014b315460380ab014a17dc2fd84e6816b076405a43b580ca26aa1c4c28505710de6258892c85af292c3be89fe815f1bb405742b992aa04d44c8892702ab0d7c0aa42b385022532157c98f133214ac49f4135826a256414282b2826b0ae409a893912b60abc4b1413585720acc09a8281051206f445a42b985660ae409ac4d9050a241c40a895b12ca258c0c6854108461acc75f8e99058e186430e87850f0e1d543848cd70c8a332c7448dc3026a17ec25782d686e30d241514351860e0a8a180c93917b6241a17bc281129d0b7e142895a85bb0a044a242d78daa13c215cc1bd00a10ace4c8895513360d8421942af8a8214aa127c225049d0a8e66b87cf0a450a7e12886ac84ab15043da424f83da093c5f38330849f0a7c0f784b4848f14746c041159736045420e423f89ae0afc168419787fa065a0fdc485133d076e4908c4512c907660bc8378836f1c4c669870919ae1e1454d41b3832a336a0d8c24d0b52091a0c0c1ed03021f220bfc543126d05c61a0833f13c1048e1a3812282c733f46fe415581ce01d2091c7e11dee1f9a087c41500921072081c33b00e50386334810e80f3126c27b80791af102762ef863e80ff387c03f8e308137144c1a840878f0e1e34372855a80a301440e140758a8a3432038c4690abd014603888cd00a20702039c3590f0a35443c64051813a026c005808700e20d340c8855300a2126c29b8c4f0a262f5429980e1024619b40a88e8d09ee05f40d9811f1a320cc42c482a280a301c44658103013a026c038834d067601cc0aa86871c0e2f540bf8dc705663ac428f807500d205c42fa8389049601440d4415580e20274081809b06760d642a18eb1039a05540b1407386760d642a1834d0a0607ac03481cd0cda17d4183815502c6381c0bf8899060201cc193829d02e209320b1c8e306ee236a0aac3091171040e0e08071013a150c04388e90136239c240855f0f0e335c081849b0a2614dc47788dd06821af432884d10d7e17d41a68bd5034233a40aa409d80e223340e0809b010e383c12a8071027202740d8849102c506c604e8071027206c20b1ceb102c6240447d88f70702120465241b18a06232c0b1cc3d0f1a1b941ac833b03b102762a1809b010e383c03888ed11ce23a42b387850fba027209cc30f0871027647584a50402234a04dc071119a070404d8c4f0936145403880870aa62f54070866d1d1a0acc27b809d06e206c40d983b9027210ac2f5857304a2) (ReplayFast.packedGroup 6 0x54c09f87ca89472574282895e82731e1c276412f812a04e4308812e827304e4142818d1dc213c4276895b0a82128c2af814302e624e44b2896312ba1acc22d84ab02461d5422f83c089e33b8419c84678f1a1b9423344ed987a15742a08a3289cf1c24253c47d1d99128e770833919961c24399846786d60c2c4a943bf94e211f453543238a76129a126c48b00f5069629f81a4844f05d43cb412f9bea03241a4879f034e0c9c11482270882041c09785cf0aa60d2412683bf0646119a079c0f3025a1c940dd446781ba071428084a301e50f16064833b0a860d243cf81a7064e08a409786170c560f043ef8e290b9a17143f08503060e335c2338dc2855b14d4156435181920ce42a183490f3e069c1938229025e185c1a883c0825f032424686110346047409785df0d1a1a641e28106822f145c08b44c78a0614142838915022e243a25bc2811209125626e875488930bcc7444439936e10d44e340a79412029c4f342a386920a8c3f087870e16101450a43e7867613f20b9c6671c2d025604a88cb12c6274c21a89bc812b0f9c04a8951116e259409c84e102e61e1c66b8dc30ca202c465b41738a8605cc61e855f08562564281850708ee25744ab82a100f6241a04ac289117210e43c38cd71b86194404a44398272138421588c50cce0256058809487cf0f9c4a988bb131610d44c043e788720c2c1a9833b17b239741f385f50e621cdc32887dd0eb611242a186c90e16157c30b84e107f211dc0038df50c7e17942ef810700820c9c18e86a71a2111262b588cc8873254414488b8801b12340648611001a0472204c98713a219d44e4403f8d62116c01f8e6f1c01078624681e0862f08cc18b43d9976a32341ec8bac87e733d476a43e98106020401843bf818232721d5c0f517950e8605f8147834611641cb8429006100560a38014860b0cc41348304870736e41824325864e0a6c0fe42fd896e14ba178c71118d9072e0e481cb0e4d0bae1a3834512090b964a9867512bd09d61868908845f0c2c186896684470bac4cd415d85e2266a090c34706490316185898881530b941df409585020a2445a401d9362265c1d08121130e0e0c11289cf13a20254499819306d226ec2a6801d12ea31741a48df7198623240fa8026803b02544998369067608941a9830900c60fa432c8e290e6219444e186170fba009c13c870b119203f407f89c90152007448c4095867608bc4248d571d12370c2fa85f7012a25d46fb84571192028406283731231025619d82530612018c17e873103d2334c1708275183e0254339822302b90e0e4d8894b075637dc46489cf011e0e0a1d5c94b0242261c4cb89b1126627444e783a5866e3b62090c3a1132e26c44e8812106b2064c1d2804d040e273c4dd891912ea0cec2a6830d1c5202a430b8027119104861d089d106ca265c49983ab044a273c090833b12ea39e41d9c731061a2f7a1d5c997074b0a2c4a543a192c20a144cb43519c520d443f04383837a2462197c30912150bc64aa82eb80ca2642172c2eb05750b6e75c811b07490b1e4868993029625a215dc5cf1a2609da157c94f011e2472098c13104f90a561ac8e7515f2156c3898b86851b0c34224426d9396093e4e98d83131108e61d483ab09cd087e61e80690f0e1c2417940bb8d660d843c5872d0cde19c405d420f845600c20e9c30f098d01361b3834d0326089402640b18692064c1b3830f052e239472382cd1ac6358415d81e5016106067488c86814b0294238415588f2055209ac349044a0ecc17240a587560ea424a80a481770a5427640b1874202c2026c04d0a36183c0fc81f51bc101361128367069a064467482f10176093c198827301fe0132028c081025900f666181f4800f00f44da803d131e014401e898f136606044bf833b0a86074c0038911037a24ac0398d570aba157c7448e9708ee17d44ce85eb0c7e185c1858e28800f00f40e989ad000e250c09a818112fe263c4d9833b06b2150c359818d07e6048c22d802d08123b24364892b05b6185c72882e283a700f40038943131e26cc0c0897f06760d6435981d3122206f4707892b12da063c6ab806305263a2439882330e4d074e01e898f1366144c24d8007128604d40c0897f06b2150c22d87dd1d921b243368617005a24ac2a98e8d07621042016c45b0676355c1708233180d001e01e898f136606044bf833b0a8604d400389ad005a24440de82630aaa24aa016c03d131e0fcc0164007807a263c4d9818112fe0d6409a80071222383c131896d0bea0c245ec4007807a144c24d8135044a08bc0c0800712560da42a980fb1c160ec41394007807a263c4d989ab095206044bf833b0a8613640398d57187a157c60386bd08ee11f42fa8599133a14342f587730c7e1e943dc86170c0a0c4c0034181807a263c0c0805180a223041478942830300f40c089430516263a0c0c135007a26cc0578911030226b473b896d0243081c1978120830304d41128365007a263c24d851317aa24ac73c873108122f9c186820712d905e6343836503220d2c187831f052e37d40ea81810cfa041c0bc82371c2638b401882cd04560aea01ec03d03a60a2c02882911169074e01e8051117a02ae146893e807b02ac23c803d026a0da407d8e0b02fa06f4703820f09e22512055c03d026a0da407d8e0b02fa))) (q (ReplayFast.packedGroup 6 0x14ee0238c7a8a6f3b9475f843e8a6315743c287870fba1c243628ee281bb03ec1b48e0b02fa05dc06e8319817e0c62164c2c91a220c9c14d8da904f114be13b82730b8a080a0ccc34b01fa03fc12d81988a5b0c9c18e84fc8a030c9c18e8e4689ff26644e980c5005d13f67538d108417036c10544fb9c8e3922278c41d08321aa434d8daa8827104c4be44ef8642036c0f182d2806f30cc01b8caf197613ac4a444ed81da138e4e68209122d0a6675c8507053100e64d1899f134200e44d444db921e263401789a889af24f4385894e826704cc4cd44c98a0a141c4d044bf971222f446688b511760cdc77e427181fa03fc0f182708947091c0dd403d86d2064c1128c5d069200f40134139827226f21cdc29706962a741cd447b808e170a239c9111bf226ca107c20f1c2911a61908b010312112603b8b9a8197032c224857888cf08b413c41f18c5207c2224c47f019510e631e863517420bb413b42bf80da0afc70a84d702310f160b181f48737096c711434386861e3a1b9cbbb0385097e12f8e48827b0c9c09e436787861f5c2084351844a0d245fe4115935e045448b4329825a012422a431984561bd2180c49b1c810b961b4847b1776086c71a80dc8593160c2c08688854726d405d891c848b26a46c1897c835b1e143c38cd30e7e1c240d68c7710ae24744e9816d02d609f20d3c1a7125d04c603289b6812b004c142801300d6249c1af8825012a14fc26c8999048a140c282850701da26342f5899b1b0625ec01982a10cda24343638cff0f2a0d1c7028130847725ec6c1899a84530d2c23941b792fe360c4da41a79306360c4e3414f8192138a08ac949011e272a04ac115002601ac04a893102aa26e204ac115012a26ba08fc3470a8a2fac10a855d19fa04c208ac007012b004c0358229034e26542708095047604544dc854500ca153c4f581b714e50456246834b177608740a782a30a060b94308879f0592047c64285eb01020452172c28112910a8e1af8beb01ce26e211dca6f00ca29d211ac545068e157411a823b0f0d06de1a381b6833b14240ce89d4834f092c0d382a30452004c16e806505ed0b5e4de806513a5069e70781a707f10a8e0098223045109161af82448453004c03582a300d608a470781be859303dc1fc422980d608a4009424b80d606fa114c1bf124e070414381a7818e0d2c10e848d0c221e7c0d380f7049608a464285150bd60b2422086ac85470a144f842878502247a141c221037d09165f580e7132108ee3848014846b1514034855d0f0a1e1c1708709046a31520b4c0ad06e504c602e81310f1d028e2a28cd30fba390c66481af15f23804104816908d208ea00ac3431db6028c3c7803b0029004e4a8806b002606fa11dc03b0011004e035892112aa258c0098965047625944aa896312420d5c4ad8efb116e0f140edc28b1271004e19d86b1124215140c78357102a15745c082150f0a1e1c02e87dd19ae3a246e1859912ca076c3ef80730c8216ec2f6801309de13a43d6878908da155a11dc00712be128c6c182a112a5088612281c0812b09140df406b812a01ac4aa41d38f0e10aa0ccc25f1c45058e2f384c8828f04ac71e412398aa301c050852c814f1e143c387dd19ae1c2c16b8a48812b01ac04a8123014d04e625f89aa824706f448640a780d6266c45e843513210256053854100d6266c31184a50fc21f943f386e10eb60254003898f132a11e42118559179e136c238409580d602540538999133612341a384a50fc2335c3f3875b0a82157c23e898d022e048c4c941338e1625ea053c06b132102560358095026604e405388cc827310d40dc89b502c6274a099c287119a0d8431184a50fc21f9c3848cd70eb6232c1a386bd068e15040ce87df0e0a2314281847708fa01ec45f409580d602544df80a7917a26642a4898e812b01ac4df842f012a029c1fc8282814f140c2838505118626f421c899f091201ea04ac3610fbe1e2c30d861f012a0fe446185430aba1e1c66b870903322f1c05383470d7a1904099409586c21f7c30f861b0f1619bc09c88ff012a04ca09cc543178e2964099c5430aba1e1c66b87df0d6606341a380690d7a05941cd412f8a0a271a05dc5030a0e01ec4d4409586c21acc1108343031a30c43ef878b00d21e143c3878d0c3619d42fe87270e12059405d81330f1d01ae04a806b12a10256097806b012a06f4484412f80d604bc4bc896d096225ba097c06b025e25bc4bc83550c461f7c75f850308ee11f44bb807b12d504be4b789790a8212944bb812312e103de06486111d660472058c70919ae1122035c285012a01ac05881bd120d02c6003895912ca257c0cc80b1094630c40f5878705ca1c24180834903a6258a058c66712c614fc04780cd12721f74058870b12a501ae04a81bd050a241c1428095025e123419c813900d6128c27687870e1225944b1835900d20d44179893880d70c3c19c85350cce13c427687870e12335c0cf8ccb0142050c63382d1044e01ac07b814712ca0ca44b1406b844e14d41b3806b1d1217d442283a102f606ea035ca3703d619b40358319025904e619c8ee10272128c23384ec82733b8419c866709e213b409c878d0e121b940cf8ccb06d6050c1838c670616287450d8a1900d20a8c11d89f689e3140c4b1895f00f6141c4ab44ab8f2e) (q (ReplayFast.packedGroup 6 0x1c01e808500b20c7419380fb06d214b42808d211c920b3c6888e0d07fa050c7258581078e031417d81d504d219b431f8477091e04ac34782990071031600381a5054a02541b482c90d5a140c2ae87850f0e1f743848cd709ae11cc09c8479018901661528095007a03ec3328661006e016430a81f50bbe3872042c0070229011e4da852b13a5011602282a5012a00a41b480cb010a0c3c6ed8046810b021402282a5012a0da411f81051bfd011601482a5012a011418780cb008e019e10081c2808f001c27080c500cd01160148007054a02542708369008e032c04280d301fa03fc02281110bd614642648c97042e2eca088c00700063b041c740ff8a5a044207ec2a5012a034c24881190bd60442069c0ff01fa0d2410080d30f7a0e7409a41198132032c00384e10c76019c0c28403018b14fc2af87850fba0312088c267173502160148007054a0254270853f032619442af87850f0e1f7466b808500ce081c10081331b8630bc27f891a810b001c270853f0abe1e1c66b8edd11960a3c4cc4067916a0a4449f40478052032c014808500ce001c152809506d2041413c82730c620f0c02383fd0005011e20c8046820b14040824085800e1384065805880cf00a4152809506d211dc0428067020b00a400382a5012a138429f82250456070c1cd80ef8abe033e3c287dd09ae03161458132810b001c152809509c211dc02c83690a02019e31a827880b314fc152809506d21944332866103ea157c13c87850f0e1e34112822d0fba335c372823709ae04cc6e1833713a603140934047800e146404684e109922e8c65288c1118a0e0445f40459a2e31ca01bc6650cc2080c0fa82e2805300a40de848d054a025407d80cf06d2019c01b8045061e1a746ef8327063a14ec0458e4b0a9a0b4a022c0450116392c74e8dfe808b030c0238045028e0b4408c860d0cc207f201bc067005206f424682a5012a03ec0678369032617ac041808101ba0214183830f0d3a377c1078327063a0cb4354805904ee18fc62683c30bea1bdc20a82d3089a11140a1813b01b614cc29e803701da30bc2718bd906b204ba01bc55d0f0a1f7401b81051372260438589be80b30a9404a869d0d5218a40b182030d220162042c2a5012a00a4033808301ba17ac0de848d01f6033c1b4808501de068435682e31bbe1a14313816303c903be15280950052019c042808301ba02042f581bd091a03ec06783690ca2199433081e303ea09dc17183ab0c7e0f0c193831d045a04642fa841503ee097c0a1837f037614f40778111185e14146a0891482231aec2ae89990f0e275c384876d0f1e12e44f440ef81de30bc6a0891681df1aec52e8a4d14ea275c1858efc810b02040de848d01f6033c1b4840b0d3606841718db70c5e068a033c1b30d4e0a9404a8029091a06cc34e830f01f604b406180dd010a02a428c81bd019e1a4407782e30c7e0c9c18e860d0e5e2ae4277811100ce268a077c2a5012a18a430b81b3060e00a424680fb025a030c06e8085015214640de80cf06d2064c34881ff08c209a40dd820d0a7a082c033c0ef09920844033421987ae32ca105c5191346082c07689cd13ae38a2105cc8d08fa0efc52a802f13c907fe1528095005212340d9869d060e03ec09680c301ba02140548519037a033c1b48273064e0c74105845d05a6050c10c84c903fd086628c84ed03fd082e28c8111134613245ce41b3854a02540148085091a03ec09680c3037a033c1b4821903420b8c0d985e50c5a371410584a283670a9404a802906d2033c07d848d037a08640d082e30c2e09cc09680c301ba021428c800b01421ab4317866d0faa06ec29e824708ba0b440af81b306660e3c2988537137211f44d14219854a0254014848d01f604b406180dd010a02a428c80a1037a1994330871903ea1a64088863f0bea0e3c4f18d6714d1021624680fb025a030c06e81bd019e0da42f5808504320c3c354841f083a11742288d730c7e09cc3eb8327063a152210cc0fb010a17ac246812d018603740de80cf06d2068417182730c52189c1e18555081a0b4414d813b1cfa10720d0c327063a348427d8e0d08ba128a042c5eb091a199433081f50d3609dc31f8eab0839019e5dc8b9509d62eba014c1c306960a9404a80cf005217942ef86a70c621a6410c8d1080530a9404a81c309960b942708bbb00520c1c354869d0d22021403381a101da30bc09785051dd6231423f89b683430a9404a84cb05ca033c0d0800b0152095c5d188bf191a11f4461425797760d2c067827104ba183431f41a1883a107c6b9845d1731019e152809505ca138424484c9054a02541728489015211dc26584e11776033c2b087850fba068445f8eb908ba112c6e28067097e160466341a1852204ca042c369011a379404284c5091206ec0f8806d04ee14940b18d1503e900a615280950386132c17284e11776033c0cc8257057e0e3c2658b9b1ae62eec0cc82e506960da4278841d0832068434d845d071a00a4166832510890afe2448519099210e212bcbbb019e066429c82e506d202346f28ddf057e12240dd832704ee149c12b862f08b10e3e28c84c9174109ae28a838e84bb0da40c980fd01fe09ac12e4029805211a421e45558916117420c854d824a0c0a265c29706d2064c1a584cb0cfa08da2a4ce4b05a5) (ReplayFast.packedGroup 6 0x20406b8ee5067605e45dd809d0a8a03bc284898300e6157c23e89b681df0cec2a2894112fa355c03986bf0abe17d423b828f117e3bcc6e285a30c7e185c08840d780a20702062c94112fa00b4487409d8006035a015c015054a025400189351332271428489a7137a3bec06288ca802b000c1418003002a27d4217802b01ae0274069c99b013f0a2c4a7409d8d6215743c38cd70f0a334c152809506c62e7c722866d02ce0754048833b1d12370c0398599130a025e0c7855d0f0a334c3c383630fbe2e7c60f8e4502ca17b42dd866f09d213d43c4846d012e1092015c2a5012a000c00a89f50aba1e1449a89d30056034a00ac2a5012a000c26c801502f2034c35880d7031e151402f855d042a1e1c66b809d1336253c4c583e7013e0ae204ec5450aba1e1c66b805f0f0a063c35884d901de0cec7448dc300e6059404e40ef927e25ec1a282e104661afa06bc91f0516249a069c935129a26644e98989066e01cc61e401581a60bac06b85450aba1e1c3848cd70d7e005448e82f3129d00562a2855d0f0a334c3c3818f05d61ac41b180151c8a307c0b2893f1326243402e823481af0bac48f8937043e240a069c935133200544e940c5837e014602c8229018e096c07c8050817325341a1891a814f274c4cd8857123a0d5c08f409f9d120b6418b40158a8a15743c28cd31c8a307c02e83630f0e1c244eb81cd00e60c1c733890b1306208400a893c813b16640f587df0b7619042f6850e80570d9414b802a8133001c0db89ae812308ec4ca4081800606fa033c97f127a1df44c44061894224aa02fc35706b625ea028c48b00a1016611580f5085202e404f404b8916350a01ccdff011500de05f81a28053149c28e80c30651000614b844300020b3200fc31f0cca198411b8203029a07d4020400380060a9404a803d00cd000e00f830f0052000c00382a5012a199c1b4803901f606f4042853f013a03bc1158477006e1e5c0dd852500b2012c06c820f025a02041dc83ba8097056c0ee8d04806f08ac0de80fb061e199c1b48321036a0364079812d093e054c20d80590a2e13e200fc02900060a9404a8667003e03ec04c8c870385007e0148003000e0a9404a866706d2007c0de80850a7e012c14b831f044e2a7401b81d506de06ec1e3866d0a4e017c018822b0756027c30b81f501ae049404880610bca3b142ae83b90a0e267202fc4630a0212ca01bc04b052e0a9404a8a9d0052089c001801f037a021429f866706d2064c01b803104560eac13982f90c6218d469685030a2e35b42ae800b025a1e1c22180a10e120ccc0cf891100be241201bc4630a0209cc13c82f9006d017e1dc8b031235012e0018029003e06f4042853f054a02543338369013a0c9c18e852d059e050c062401f805203fc001800709c214fc06581c3008e157c00f80a68073001c270853f019603ba01bc59d03e9000e1528095005214d433383690326000c187803701f600e4069804b0f2e06ec10785250a5207c435484d101c20adc6d782030d2239a2025c19306d2199c18780fb0072034c246805f1c320cb46828d29184a07c409681b50d52011422384bc808b14d47768eef01fa114a01bc00300520a9404a8667006e0dcc10d86a9095500de0018029054a02541b480370376070c29286a9187500de15280950052199c001830f06d2386401b81c302b2348c68240378d52000e1528095005214d433383690326012c07d8039091a00dc02281010376149408280e11dda3a6c1c58d2104f2377c30b81f5053639a4661833300061a340d28ba1022211f428389b88223104c4c68e291351000e3468002820b0a9404a8029009603ec1b48667006e01140808797041e07c40dd8525091a0414306814d064a39f2082c527048e3b5c6d54101854a0254014804b06d2199c07d8037008a00e470c831d0a5a3af410787250891012e02580ff8542070a07ec49d0299012e29a866706d2070c0ac8bbb047a06641688e1908ba012a074ce590f0d02ce75c82db023602cc08040d58716122c20a405f8a6a0ad416082c508ba017c26a40d38a6a0e5c0ad8321009738e426a404581f60a5c1138a9d063200c201bc535072e056c2318501006e135424e81fc8073144c18080dc803f00a464380d5000e138429f8667054a02541b480990096007c5e58385008d00de1cb815b009638fa014c2a5012a0da401c804505c600a400380fb0c2e069401e81bd010a0274067863101220c3c01b866d03a9024600381a501220182067c0070aba10ac61789ad122a023c4a340918f0a1e1c3ee8cd7070e04e423c89b480c3157c3c287dd070e011e023894e806f00a41528095008a00e41b482e30c5200dc30b80fb04e6001c0d2803d0faa1ab4281855d0f0a1e1c3ee8cd70272018423c89b5131e0d641e0406180520a9404a8369007201141718629007a001c0d281bd006e03ec13987d50d5a140c2ae878719ae04e428c83c90c6a021404e81750786185c08481ab04a60444001808307d2078c048859100c21084092809e80c315743c2875d08ea11c403083a901d21bec3d185dd16c232f45af87a0813b38546ef80ef00420f3201cc045037a00a41528095000e011401e81a5010a00e4187809d019e157204ec0ed0a0a0a2c4a34059845a18543488d1503ea02741014039805201141528095045a)))) (q (q (ReplayFast.packedGroup 6 0x24840008923124e001c498803b012e249405781d8811f011c49b804712560de44934047837a00ee0df800101e200ec4b4890912da011c49d808f12ed011e000802712de185c4bc84791d7d00ee0498171023a001c08a853f014a00ec0c68047026a26d44d5894313661acc1ac845f08b639d407186c70eaa13742ae4047808e157c04e835901c6253209ac479023f0a2c4a240a585162412049c007004e069430b81710076263c412810b121a266c4c8899908f2101c21180cd0f0e2f3c3ae870919ae125c052403b823e00ec0498479136a0c4c4d94093937e0c4c4de403b800e06942af8ebf0f0a1e1c4da89cd10ae274c4df875d0e12335c2118255033e1e3c35f89fd08e2024c01d81450bee17ec32a8238823f247409a8ebe81e303c4095411d931e24fc486808f133103c600381a50146157c09a813901e226d44c782df135604744d940f1880e26444df89bd01e2048c1d740a38f0a1e1c3c687dd0dca04ec051899b123a047c4e940a382e212944898991014626f209dc78d0dca1e1c0b88955120e25940518962827313cc4ac4135922211e4489412b812a01ac491412386720634091811b0e0e1f4c7298cca82470a9c1548d40823f0d54071411d9cea1292072c6170625038e19f878718fe1e32004c00908da039407187550a1613a4322849882370d8435983bc82330cec2a540c98c22047408180c908ad03ce2a080f2810319d404041118bd609aa085c0071329006e29a83a0802f005c00d41058086051a07bc48d01ed040e00681e08197032c00e40ef86ae03ba060c0c106a10256152809481d71544075410186aa0b0a00dc01b056103fe23b855f0f0e1c2466b8123024103a619f814b0a8a03a42ae40f58a8603d207ec47f13e503e60e3842a81eb0d640e640f388fa0fd2077c36306be289a053c483014d021e0438406807f0d4c01f40e78e0e1c240678ecc813b06342af87870f1a1c243728ccb013a3ada070c5ff01bf1f4c02f806881af0db43c340d386c213da067ccd30fba11ba062c6b30a0e019a05cc46f0abd01d61af80e708fa01d202fccd30fba11ac722405d8672018c02f8730807f0ce4149803e805b0c24016400f86ae151466481af00ba121c3b086f30e02003a053c19b0abd028e72a8126813b0cf435983590462049a01fc309007d025e385870d00c502462838994810b10b469c408185ce1c2a033c0690bfa025a030c47d0abd017e2a280730abe042c1ab80a303920b82028cc451c8a0f4433684ae806711fc06f8074805b05bc1be40038a8a05fa000c001054a02540158003005a06fc1b28225032206a2016c02b00020d241528095044a000c3cf800713ea02040c082630bea00b402f809104da2f6419d86bf0fa61f6466987dd0eb633242ae8261188a03ca016c0071262249c04e8937081e2492015c003038100561c4898e8023001c01689ca80030004008802b054200544da82af13a50056008800100560a8404280150a0e140c0018051031e0c3c14b82a5012a0d9400389f509521acc1b1873f035a1c1c3e9855f00c20bac35f8bc10bd600cc3368cff188a1e540b684df02d61f843f3872902ca10c413e891080c326cc4a68bdb123500560018011000200ac1508051054a12a400a80a680a324ac49a891f011e240a015c011000e000c02885030056141c030826d013202441228067129e262c178877c80cf17ac7758d8308f22602030c061126e37bc492402b800e24c44d789cd139600ac4ca40518022001c00189f5002a157449b89cd057a262a016c007034a26bc4a484931371007e145894c8003034c15280950022001c00189f5002a140c076809d003e06441a58c2f005a0d9414b830f0cfa1cfc11b87850fa6239400084fd0abe3a240cb86ad08ee3a5c2728bc0805b001c04e809901de00ae4a483a51309007e0018011000e005404e82a5012a03b44fa801f06ca0a5c187873f010a1e14067401f800e027404c80ef122e25240b48984802b0a9404a8011000e000c4fa855d0f0a1e1c3ee8cd700c20d8c10a8c4502ce19b40ea809100ce040c1364011802a10bc001801f0cce0884008802b005a27341518507008312244d4402d802a007c3338003054a02541108011005627d4281802d00a202e41b28297061e0c7c39f87850abe11dc022839500821a0473440b98122031428380d680a324c42838928805b199c244838b00f6011448b8903063e360c485402b8a060a9404a8003126a272c1368507061e0c7c07a89a68023000c1528095003e088429a80150a0637d40b9849b0022050c0708041005624dc4e9891d137e26a42a280b88057126c2a1802b00a200b407c404183ea0a5c187831f03ee05341018040805b0bac2a180c501fa157c23e8913130200b44a240fd8f0e01cc1b6890a81f324344c6899101730db42534051937a269c27380b8805724d44948903125a0484253401f802a0a9404a8003005603cc00f80f900a2132426740f9802a00ac07684e10a0a251c14788c481e704bc4e6401f854a025400a802b01da000c04e8c2f067627d428180f306ca0a5c187831f003e1cfc38387850fa61af41458947033a03d62f584890d5a1a0410283c50c7d03ce04e80d701df14140d340d7922e25240168984813b24bc28289308057005400182a5012a020406b843f00560a9404a80150006) (q (ReplayFast.packedGroup 6 0x12c289898d132211f42af8785016a0bf2047c00112d2150c4c988f90fa61f6466987dd0eb602e44c8406b8056266c04f800d039e0042033c0130055011e23e8cfa805722f401583f9051622d2015c8cb119a22f41ac85430056136403388c5008e22d418682b917b23ab42ff801f1181011e45e88cd0056025c45d800d008e01344594047919a00ac04b88bb066a011c0064067919a00ac19a8505061a03d200ac08302210036049806712be001c4b2854312b600540358955012a241c0068939013a11f44ab808f12ba01fc4b1408f80ce02544838015013201aa006c0670126257c003800d011d026673b8962812b00540de808e8127004c047c067116e0a444aa4087814a246a033c067011e021c033801500d6026404980950142003425b83130c460b72006c01500d60a9400640a1918602844584095802a01ac03380870132024c04a88cb0566053c4de80d3134d025604a8067002a01ac05187e10e12029673089c4814712944de4095810e246a049c09501250286311831281330d841528991117a243431184a500221c143ef87e101a611dc2818709131a300c2a3814308ca0b1a04ac34106c2150c00888c1116222f4066818d0246046c10482ab07b9024e00888ca810f019c043808f886a0a244c84087802a06f40478067002a01ac043809301f2025406886111186231469280d3117d025603388bd118612c4460408f802a023c0de809387f2021a047c0131195021e45a8281117901e61fc843280cf266c03c801500d6274c033891d1cee271c29a835501c6021c4e681a51862157c23b80ba810f00540358341054a126c1b685130e662f542b8836a80f3019c00a807500d5017602e8e6080eb0044003891d136a23340d280a680cf00544cd8289037a233200ac067124201d403381c1012a004403c8935002a240c047807f010d023e0098930802b07040338075012a01e40088015010f24a4069892c80f3248c497893511f212043e94075926e019e0e08067012a00444aa800d03b501a6067831480cf070416b806700d2019404a801112de39dc4db8535002626e41b68733052a088a034c06705ae070403280950022244c4b780c70a720d041118c4902021af435f88f90a06123400986510bea26dc4dc8cd905ea34bc4228151072a109c00d844100f1019e16b81c1012a004c033801112f2273473b89c700fe26a403a89be80cf070416b8095002224744bc89bf0a9e01d438989a919ae00542b6404b818e122c025405f874e120c07e405d8e12074a025c04b085238c4288838b06ea0fa420b8128807725345e289bc805700ac45c401f8bd6122421b838b0a2e0dd420a806f017a350c1658e62802b17ac24680c7086e0e2c28b8d4301aa01bc1658da48027000400a8979000200544b48011003e004c0e7802c80270004095801300ca25ba00fc015000200444b4801f019200b6145893a803f092c00ac01500020044246853f085e007c4cd892713320d0407c8993001a24fc0628067131a017c3e98116803f0054008803b005a073c00f809f00ba0a2c03440678d6214fc0334069812e00440e78335127a037c398828c80bb00440e781d8803f004401681cf003d00b6000801100ba00b44b2800d05ed00b607c8069005a04c44ae402d866a0044246802d03b631240808281022e141c4a04069924200b4143405d926a0b5c4b1403b837e0056008803b019206f4246853f02e20054486893f133626644c880f9132601a4281850700b901a600080110aba01a43c385f50e12335c72a8edb04b2045c26d80a108fa079a00ac0110192123429f8015010e274c4a780f9138e02ec2ae80b10f0d021e0c68011019214fc26c86b306b2023c2818507010e14144d08c2f128e26dc2f5845b062639d4775845f092a3b22043c53f0022023c283850306b21acc0c680c900021364043809d0126116c1898e75049a3b244cf84dd08be1d52049c0fb091a269c21b810303ad023e186802e810f14fc008894d01c615742028503049a250200ac0110002123429f891d06b209d41b581cd002a1cca01dc1bd0a7e004401d890d133203e44c980a30aba1014281805d849a263201dc1bd005a00ec25b82f70502253418986231289005666b8014807714fc00889070276258c215855d080a2574281824d12ad00b6000800d0021005600884c71235004604780111336027c01d8545000e27340008979066a00b44c589b5015e274c48e8087137d0046000801112d2042c4c7803b13320d0400a8011133200ec0858d8312f6263c04785450cc602bc066890c8023023c000803b000e00444b689af01320cd4023c0df0765004604780010076001c008897312ee360c19d8967008e037c290893a8023023c00380931396004401d800700ba245c0578263130a17d408c405d84a600ec2a2800700ba02940664093866a023c023809281bf017c733830701e9024e19a803b026a024a023c08f0076011c0578263049e17d406f8e88814b198c4c240939b060d8c3598545031e157c765878519a6017c66480f509d20c1c3c48e6708462602047c03b012600ec047815c802b24fc0708014811f00ec047803b01de0a1401d800712be1acc2a2818f0272256c2af8ecb08461e143aa8cd309d23322049c9b512ca05544df408f876a2562023cbf10077011c49b8047011e) (ReplayFast.packedGroup 6 0x3722033c0011265018e000894a80c300044fd405f8002258202ec0011385014e000899680a300044ba404d800228fa025c00113a1011e0008918808300044e7403f8002269201dc001140500ce00089de805f00044f6402d80022762015c00114ad007e00088c8803b00045114019800226ea00bc00114bd00560008a6c8027000451a40118002282a007cc15183a0f3c60c400d83ea080c13c400b80020072004c68103a1000e6fb80018002000a003c14d020e179431f40038016001c019800d003e03ec008848d0026000c4b4897306b203741d680c3025a08bc004400b800e00cc006801f01f6004424680130006291c52080dd075a030c51c8571025a0d4c004cbd90bea0412003c9770007000c003800b0012003c00a85430022140c1268535001a005c24d81210fc21c4c39987870abe014400c847d12520eb44be806313190066006892d075a26040318990802f150c0088503049a004c19f89a3137211f42af87870f1a395437281270121005600380090022002c0018503001e09340088535002626a44e6836d137e1e1c2a08060801f001c008800b001239dc4e389b70a86003c07b89a1128e11f404e8992801f001c00580091cee271c2a1800d0022000c4db80130d6206341e4899306b20c4c73a8ec901c6143430e855f01921dc422f89471b3e116c01f867b0c8a1d52004c00b000e000c008848d00260cfc0c681090a06003412989d31396150c4de800f095200542a38c03028605240a28e31002e269c06e847d126a157c0048784802b274c2a1800d0e12039c3998935075a26240318998801f00340088013139626f44e98543001e2714043850901ce269c49a801501b9002e0018007009a0d040088503001e003448e85430026245c489800b0d7a23e432889151c3e14d424d890f19b23bb4195847d00a6157c06e87851206334c3ee83d1096a3112005c00f123a150c00687d30fb21f6c3ad86e50abe033c481890d075a0172003c0030032150c003800b005600bc01684e1007614d403f836d0f0e06e40fd855e807700b41fc8e77008100b673b85430a06141c01d8041005a25045e2899e8083251c5e289b68077141c2a18503007600b402081b9133d010619f87870f1a39543728127131900ee26c84c90bd634fc07280ec805f002c0018019000e00ac73b8543005e1384462853500fe0db445f84a7118500be28184d91d5a2314016c07b0a6a0e2c07f402b919600ac1fc803a8057232c28184d90a0e30bc4d3838b086e17ac244841500de00ec3eb8d3e8017001c00c8003009a0d04025802f07f21384016800b0a86140c007890f0a12121448a855f005614d424d87871206335c0c985530d7a349c32884270656026a016c5030bd6003c489847f005900be1a0800f0a0e243c24484c70fb21d6c0dc8912800f00640018503000e1384283802f0082011c21d899d0bd6263c0658eea808f00640018503000e1384283802f00823ab42f580cb1dd622f2020c9b30876232a017c00f1162246c488890f090617ac016ceeb121900660018019005a274c46680790a0e04bc02080ba800700cc001804700ce150c2ae87870e12398466b801100be3954009802f13260ab44ca40678006011c2a1806906ba003c48d8067121901a62a1800f13ba276c1ac8067865e0ae2023c003005a0cfc4c589bf0a82266c2b884ac800700cc0018543008e157400682530212150c0c6833f0f0a1e1c38485471cc2300c0a481450012019c00983ad132a0fdc4e54067924e0fdc49a40098fba334c3598363183e391457c8c4503960022023c003001e011a00fc00f037d000e019802d003e004429a800d13a6004c4e683ad0006035c2ae401f805a00cc006801f138e273407483ad126d017e4cc8989061200ba02ec00f065e049a026c00f1235011e023890c8097003c4584047866a003c13a80f48067003c0e1402d801e247200fc05d138d006603a800f80020064007896880330064007c291001d0066007801908fe264200cc9990682007c2a1800f021200342af878719ae1af447c865100320fe42708007005614e40c88993124e387c66c8553001605440ab8d27087a10a40e2402b8a86157c3c286b3001a094c0c783630066072c075894480331e143ee8133001e0a4400c80ab001d00660068365003e150c0078109044a073c02680cb0abe1e1473c8019124d007e007800d003e266c0e7802a803f266c4da800f000e0694241855f0f1a1b9400f8937000225e4006806313160134015c28f129d007e1bd800e80330d640068225069a04240c8836500be1c1430b8cef003e356c0f681ef00321ef40d88264803f08941b2851b19de07bc29181f90491003e006802b001e004402581cf037a0762007c02b0002012c0068011039e062c007801f00d6150c023802d00e601c42af847d12d500b6025828b008e003c0158011003e00340e7806700d6150c4a48941005a24f2023c00d0056004402581cf023d00b605a8046801f012c0158011000200340e7802d00560044217806b00ce012c0068001039e062c007828b00d101c61ac8543061201cc71480711d2501a64a6894706ee23e407985030fa601a44a0400f8a8600040068253137a26dc4b7837711f214243e987d91aae334c3ad800f0abd012e033806b0a8600ac008800d133226540de8927011e))) (q (q (ReplayFast.packedGroup 6 0x1ca002c005003a09fc01d4007810e005a002c28b050a0182000c36901f606f40008e070aa6382c0be81770016123406480bf01ba04b4002847b00fe3bd40248105007e183470c831d064e04b40038df51c760fec00681f5004a09da003c0690622001c289805d181e2f0c6068c0b021a2f72003ce870126177c0064005891e04b4041820e8003023c1b480fb000a06ec29e8527037a001c00783070d521a9c004812500360f0c0548411076e016c31787d7064e0c7411280010046008401a8ca702bd002600786a7060e001c020836901f600140dd853d037a04b4014803d009a002420886170c5e009c422811d00d638a47008015002100a6183836901f606ec29e81bd0001006e20e8042800300b4029804b000201d2007c36901f600140dd8525001e177c2f286310d321a340068279064e193a007c00b000e003c1b480fb037a002409680050786026c00d861700d201040dd853d019201340298e290095009e0198e29005d006e0278d091796308431f400980820da407d8005037614946ee806d1bbe18a419382250c7e17d45f980090282050c0448090801f0da407d800503761044318862f1736049403e4007800a03ec1b48007076e025c19386911ac9001e1b480fb000a06ec0f681ef0786003c00386810d1e0034005802902c600fc045807a800f0da407d800503da06ec29281bd03aa001c0b08c510016002602c80290061001e00281d506d203ec0f783c303da06ec294851d0a4a06f40c98009069e002c02c802900620a74734867d060a001a004c00f1a120894313862f04a20024006801b05fe1aa426683910072010a00dc31b053a02dc674400f8bca1a9c1b7800c800b03ec1b4800f000a05ec0ba82d5004e1c7404c824100e2006c17c8e69001a0e6401b800a803705d40bd84110c5e006c0054027800a003c07d8369004e0eac11586270c5209cc17782f90bd6145c14f4027800a05d40bd800f04820fa41c985171791001600780fb06d2001403b83c3004e38646d08dcd044a177c774863f07162fca013c00507860c8400781b501f60da40c9804504f20cb4116805500ae00fc03b8da11ada16042ef812d004e0e7a02bc03f04a213042ef8d6d00f50156116803f00ee062409f81370642015412885df00f10156137800a808b001403b8dcc800b0c841b480fb027a2adc00781b5037a064c20883b70c4e18a41968225000a00fc38e82511ada04b406c80270bca14bc24e8e69089e1a4c022402780f6015c26184bb1d0100161b483b7065a0c7407d813d001e009c18885eb000a04dc6128e111d89009e1b483b7044a104431485eb0a2e32b422e83fe801f003c28c85eb010a05ec1b38027001e05d428c85eb013602641f44027801e03ec0ba817b0a32102c037812c801f02740ba817b00aa1c7401f81bd01f6003c0968d8b017e009c200808c801f02740bd80550e3a00fc0de8ef50116009c024805d001e18dc082800a813b01541908d6d0642015438e803f00f606f406d871d007e17940138dc5011b017408940558bd60154042c321037a036c07d836900d23864013822500ba0c440ef8c010426304202ac5eb00aa07bc67a85eb00aa0bbc17c86ad03de090402c808c80ab0da420883b70c5208ac67a8240804f0da407d8055004e0c741718e190c4e0c3c11b82d108f602641204055852e04f2013c0fb06d2064c33e80271c320cb40024027861e08dc472400583260da4198822b036a06f433e803d01f6010403483211c46015407d83691c320cb418e8321027a2adc01e871d083600142468027091a00fc0c981bd036a021416987490af61aa405940858cce0c8a002c03f025a00141fd82d30d4201ea002c00519be026a02ac04d091e027406c811d025a01ac392836b027e1ccc0428cd70cce145c74482d309a617d402a409d891e00d409683031d4900d62f5848f024a00d434e8cc5083d026e20c8057007d02062528018801f0204007405d808e01440a5805c811b0fcc65640818102306c1e58c1681030f541f08c1280e3177c342862903de1762013c42d0be2119a012c025004e1de471b85d7008701ec01f4025804e0bbc03b84610b0200941d8851d0aa62fb46b58d0f1ada090c1888c3900e20e8a012c2ef00ee37346ca8027189a36fc23081f30ef2147c02180250621010e1778077027e060c013849b08c216040f98d950ef2043c12181c505da01641d1402581160234021804901821154012402787861de4013841d01360bbc0f48167060e268c4be80811351009e3bc82ef00ee1c946ee81f3030e393c6e6841b032a04fc013841505c618fc1968bf3036a0ba204dc77905de0f2420d807a811f1234005404d86760d1401d402d82e2013419c802c810f1294015407f8576378a03dc07b010e01fc0478bae8073012401c4015815a005204cc0590015025e1b28382812b025400e8361002d02561ac83550025024e0498c9119260fac64a40938126325c1f08c9a81270f941ef8c98812306f4023408f810e0f545db408780f601fc1f583d3176101fe1f783ed043101f6422800a80f70f6464683f107b632c2038c071037d01e66b6805780f209ec03e805680f309ec03c83e307962ec203ccbab07ae328a03ac3591b2101ce001801e80e30d2c10e4037829a00da037c0bf00150006000840880d7000452740698002) (ReplayFast.packedGroup 2 0x25418387e90dca0dac029400d80020032002c003003e00040028017050a004a002c003003e003c004804700820004008801d0056129400287e08023000c00f8001050a017a002c3710009003e001801f037a011c0208001012a014c02f804b00a239d4040400d86d61cc43ee804b0032129402f4009837a)) (q (ReplayFast.packedGroup 1 0x6fc000c003003e000404a800f000e000c00f80410012011c0028307068e0032003c003003e0004003801c801f000c00f8041000a002402383470002) (ReplayFast.packedGroup 0 0xa6000c02580190002019c005806500be073c14580628007))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24586 : (runProg 6 (evenMask 217) (s24586,get4 s24586 0) p24586).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H4_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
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
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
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
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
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
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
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
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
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
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
  have Z2504 := (m.upC 48 0 [32, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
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
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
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
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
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
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3898 := (m.poolC true [11] [16, 32] 0 1 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4053 := (m.poolC true [11, 14] [16] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4097 := (m.poolC true [11, 42] [16] 0 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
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
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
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
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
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
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5922 := (m.poolC false [39] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6045 := (m.poolC false [5, 17] [12] 0 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [12] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [60] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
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
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 39] [60] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 51] [12] 0 0 (by decide))
  have Z6607 := (m.poolC false [39, 51] [60] 0 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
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
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h12 h20 h24 h46 h64 h76 h80 h88 h103 h120 h124 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u84 := (R u20 Z989 20)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u60 := (R u124 Z3052 124)
  have u127 := (R u128 (R u124 (R u120 Z3295 120) 124) 128)
  have u126 := (R u128 (R u124 (R u120 Z3301 120) 124) 128)
  have u112 := (R u128 (R u124 (R u120 Z3307 120) 124) 128)
  have u96 := (R u128 (R u124 (R u120 Z3308 120) 124) 128)
  have good : Claims4 f s24586 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4050 u12 12) u76 76),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u20 Z993 20),(R Z5454 u96 96),(R u20 Z993 20),(R u20 Z993 20)⟩,⟨Z1854,Z7204,Z1854,Z1854⟩,(R Z2755 u56 56)⟩,⟨⟨Z174,Z4400,Z174,Z174⟩,⟨(R u24 Z1203 24),Z5976,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z2041,Z7553,Z2041,Z2041⟩,(R u124 Z3029 124)⟩,⟨⟨(R Z348 u103 103),(R Z4887 u126 126),(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1410,Z6367,Z1410,Z1410⟩,Z2241,Z3422⟩,⟨⟨Z558,(R (R (R Z4994 u12 12) u76 76) u103 103),Z558,Z558⟩,⟨Z1723,Z6682,Z1723,Z1723⟩,(R u113 Z2506 113),Z3741⟩⟩,⟨⟨⟨(R u65 Z24 65),(R (R Z4073 u12 12) u76 76),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u29 Z1044 29),(R Z5535 u96 96),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1871,Z7307,Z1871,Z1871⟩,Z2806⟩,⟨⟨Z247,(R Z4628 u103 103),Z247,Z247⟩,⟨(R u93 Z1299 93),Z6052,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u109 Z2121 109),Z7734,(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R u124 Z3093 124)⟩,⟨⟨Z386,(R (R Z4923 u12 12) u76 76),Z386,Z386⟩,⟨(R u93 Z1489 93),Z6432,(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u109 Z2315 109),Z3525⟩,⟨⟨(R u80 Z708 80),(R (R Z5014 u12 12) u76 76),(R u80 Z708 80),(R u80 Z708 80)⟩,⟨Z1762,Z6832,Z1762,Z1762⟩,(R u113 Z2550 113),Z3797⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4097 u12 12) u76 76),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1138,(R (R Z5607 u96 96) u127 127),Z1138,Z1138⟩,⟨(R Z1946 u46 46),Z7495,(R Z1946 u46 46),(R Z1946 u46 46)⟩,(R u49 Z2895 49)⟩,⟨⟨Z285,(R (R Z4742 u12 12) u76 76),Z285,Z285⟩,⟨Z1347,Z6136,Z1347,Z1347⟩,⟨Z2176,Z7825,Z2176,Z2176⟩,Z3228⟩,⟨⟨Z455,(R (R Z4956 u12 12) u76 76),Z455,Z455⟩,⟨(R u29 Z1507 29),Z6544,(R u29 Z1507 29),(R u29 Z1507 29)⟩,(R u45 Z2384 45),Z3635⟩,⟨⟨(R (R (R u80 (R Z828 u76 76) 80) u96 96) u112 112),(R (R Z5036 u12 12) u76 76),(R (R (R u80 (R Z828 u76 76) 80) u96 96) u112 112),(R (R (R u80 (R Z828 u76 76) 80) u96 96) u112 112)⟩,⟨(R Z1813 u103 103),Z6894,(R Z1813 u103 103),(R Z1813 u103 103)⟩,(R u49 Z2590 49),Z3852⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4136,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1160,(R Z5753 u103 103),Z1160,Z1160⟩,⟨Z1981,Z7529,Z1981,Z1981⟩,(R u124 Z2976 124)⟩,⟨⟨Z310,(R Z4841 u103 103),Z310,Z310⟩,⟨Z1376,Z6244,Z1376,Z1376⟩,Z2197,Z3335⟩,⟨⟨(R Z508 u76 76),(R (R (R Z4974 u12 12) u76 76) u112 112),(R Z508 u76 76),(R Z508 u76 76)⟩,⟨(R u29 Z1568 29),Z6607,(R u29 Z1568 29),(R u29 Z1568 29)⟩,(R (R (R Z2461 u16 16) u46 46) u64 64),Z3689⟩,⟨⟨(R Z931 u84 84),(R (R Z5146 u96 96) u126 126),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1830,Z7082,Z1830,Z1830⟩,(R u120 Z2660 120),Z3882⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4054 u12 12) u76 76),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u20 Z997 20),(R (R Z5486 u103 103) u126 126),(R u20 Z997 20),(R u20 Z997 20)⟩,⟨Z1858,Z7211,Z1858,Z1858⟩,(R u120 Z2764 120)⟩,⟨⟨(R Z190 u84 84),(R Z4466 u127 127),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u24 Z1209 24),Z5996,(R u24 Z1209 24),(R u24 Z1209 24)⟩,⟨(R u120 Z2068 120),Z7582,(R u120 Z2068 120),(R u120 Z2068 120)⟩,(R Z3051 u127 127)⟩,⟨⟨Z353,(R (R Z4908 u12 12) u76 76),Z353,Z353⟩,⟨Z1414,Z6376,Z1414,Z1414⟩,Z2253,Z3452⟩,⟨⟨(R Z562 u76 76),(R (R (R Z5000 u12 12) u76 76) u126 126),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1736,Z6724,Z1736,Z1736⟩,(R u113 Z2512 113),Z3762⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R (R Z4079 u12 12) u76 76) u96 96),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u93 Z1077 93),(R Z5543 u103 103),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u109 Z1906 109),Z7312,(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R u120 Z2820 120)⟩,⟨⟨Z262,(R Z4668 u126 126),Z262,Z262⟩,⟨Z1311,Z6072,Z1311,Z1311⟩,⟨Z2136,Z7746,Z2136,Z2136⟩,(R u128 (R u124 Z3097 124) 128)⟩,⟨⟨(R u80 Z394 80),(R (R Z4927 u12 12) u76 76),(R u80 Z394 80),(R u80 Z394 80)⟩,⟨(R u93 Z1495 93),Z6496,(R u93 Z1495 93),(R u93 Z1495 93)⟩,(R u109 Z2320 109),Z3591⟩,⟨⟨Z722,(R (R (R Z5020 u12 12) u76 76) u127 127),Z722,Z722⟩,⟨Z1782,Z6841,Z1782,Z1782⟩,(R u113 Z2555 113),Z3816⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z4101 u12 12) u76 76) u112 112),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1143 u88 88),(R Z5654 u96 96),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1962,Z7512,Z1962,Z1962⟩,(R u113 Z2928 113)⟩,⟨⟨Z289,(R (R (R Z4746 u12 12) u76 76) u112 112),Z289,Z289⟩,⟨Z1353,Z6154,Z1353,Z1353⟩,Z2181,(R Z3235 u64 64)⟩,⟨⟨Z476,(R (R Z4960 u12 12) u76 76),Z476,Z476⟩,⟨(R u93 Z1531 93),Z6560,(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R u45 Z2394 45),Z3642⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R (R Z5042 u12 12) u76 76) u112 112),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1818,Z6948,Z1818,Z1818⟩,(R u113 Z2604 113),Z3856⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4164,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1187,(R Z5777 u126 126),Z1187,Z1187⟩,⟨Z1987,Z7534,Z1987,Z1987⟩,Z2992⟩,⟨⟨Z321,(R Z4850 u96 96),Z321,Z321⟩,⟨Z1385,Z6264,Z1385,Z1385⟩,Z2205,Z3352⟩,⟨⟨Z524,(R (R (R Z4980 u12 12) u76 76) u96 96),Z524,Z524⟩,⟨(R u93 Z1593 93),Z6620,(R u93 Z1593 93),(R u93 Z1593 93)⟩,(R u49 Z2493 49),Z3704⟩,⟨⟨Z936,(R Z5176 u126 126),Z936,Z936⟩,⟨Z1834,Z7087,Z1834,Z1834⟩,(R u124 Z2668 124),Z3886⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4063 u12 12) u76 76),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u24 (R u20 Z1001 20) 24),(R Z5519 u126 126),(R u24 (R u20 Z1001 20) 24),(R u24 (R u20 Z1001 20) 24)⟩,⟨Z1863,Z7242,Z1863,Z1863⟩,(R u120 Z2776 120)⟩,⟨⟨Z194,(R Z4584 u126 126),Z194,Z194⟩,⟨(R u24 (R u20 Z1218 20) 24),Z6012,(R u24 (R u20 Z1218 20) 24),(R u24 (R u20 Z1218 20) 24)⟩,⟨(R (R Z2078 u103 103) u112 112),Z7689,(R (R Z2078 u103 103) u112 112),(R (R Z2078 u103 103) u112 112)⟩,(R u128 (R u124 Z3085 124) 128)⟩,⟨⟨(R u24 Z363 24),(R (R Z4912 u12 12) u76 76),(R u24 Z363 24),(R u24 Z363 24)⟩,⟨(R (R (R Z1460 u76 76) u84 84) u96 96),Z6392,(R (R (R Z1460 u76 76) u84 84) u96 96),(R (R (R Z1460 u76 76) u84 84) u96 96)⟩,Z2270,Z3460⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R (R (R Z5004 u12 12) u76 76) u96 96) u103 103),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1752,Z6755,Z1752,Z1752⟩,Z2522,Z3767⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4084 u12 12) u76 76),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u24 Z1098 24),(R Z5559 u103 103),(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨Z1927,Z7318,Z1927,Z1927⟩,(R u128 (R u120 Z2871 120) 128)⟩,⟨⟨Z269,(R (R Z4733 u12 12) u76 76),Z269,Z269⟩,⟨Z1323,Z6092,Z1323,Z1323⟩,⟨Z2150,Z7770,Z2150,Z2150⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨(R u1 Z408 1),(R (R Z4931 u12 12) u76 76),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 Z1499 93),Z6512,(R u93 Z1499 93),(R u93 Z1499 93)⟩,(R u109 Z2325 109),Z3614⟩,⟨⟨(R u80 Z755 80),(R (R (R Z5024 u12 12) u76 76) u112 112),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨Z1787,Z6850,Z1787,Z1787⟩,Z2575,Z3823⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z4114 u12 12) u76 76) u126 126),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1147 u88 88),(R Z5718 u96 96),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1969,Z7516,Z1969,Z1969⟩,Z2946⟩,⟨⟨Z293,(R Z4776 u103 103),Z293,Z293⟩,⟨Z1357,Z6184,Z1357,Z1357⟩,Z2185,Z3320⟩,⟨⟨Z492,(R (R Z4966 u12 12) u76 76),Z492,Z492⟩,⟨Z1553,Z6576,Z1553,Z1553⟩,(R u45 Z2398 45),Z3649⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R (R (R Z5050 u12 12) u76 76) u112 112) u127 127),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1822,Z6952,Z1822,Z1822⟩,(R u113 Z2614 113),Z3868⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4212 u96 96),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1193,(R (R Z5827 u103 103) u127 127),Z1193,Z1193⟩,⟨Z1998,Z7539,Z1998,Z1998⟩,Z3016⟩,⟨⟨Z325,Z4859,Z325,Z325⟩,⟨Z1395,Z6288,Z1395,Z1395⟩,Z2224,Z3375⟩,⟨⟨(R Z536 u12 12),(R (R Z4984 u12 12) u76 76),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6644,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u49 Z2497 49),Z3725⟩,⟨⟨Z981,(R Z5262 u96 96),Z981,Z981⟩,⟨Z1838,Z7091,Z1838,Z1838⟩,(R u113 Z2719 113),(R (R Z3975 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4067 u12 12) u76 76),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u24 (R u20 Z1007 20) 24),Z5526,(R u24 (R u20 Z1007 20) 24),(R u24 (R u20 Z1007 20) 24)⟩,⟨Z1867,Z7257,Z1867,Z1867⟩,Z2801⟩,⟨⟨(R u65 Z221 65),(R Z4604 u112 112),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u93 Z1286 93),Z6036,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2107,Z7706,Z2107,Z2107⟩,(R u128 (R u124 Z3089 124) 128)⟩,⟨⟨(R u24 Z372 24),(R (R (R Z4916 u12 12) u76 76) u112 112),(R u24 Z372 24),(R u24 Z372 24)⟩,⟨(R u93 Z1484 93),Z6416,(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R (R Z2290 u76 76) u112 112),Z3498⟩,⟨⟨Z671,(R (R (R (R Z5010 u12 12) u76 76) u96 96) u126 126),Z671,Z671⟩,⟨Z1758,Z6799,Z1758,Z1758⟩,(R u49 Z2527 49),Z3774⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z4091 u12 12) u76 76) u103 103),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u24 Z1108 24),(R Z5597 u127 127),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z1937,Z7491,Z1937,Z1937⟩,(R u120 Z2878 120)⟩,⟨⟨Z277,(R (R Z4738 u12 12) u76 76),Z277,Z277⟩,⟨Z1341,Z6116,Z1341,Z1341⟩,⟨(R Z2162 u46 46),Z7797,(R Z2162 u46 46),(R Z2162 u46 46)⟩,Z3176⟩,⟨⟨(R u65 Z440 65),(R (R Z4952 u12 12) u76 76),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u29 Z1503 29),Z6528,(R u29 Z1503 29),(R u29 Z1503 29)⟩,(R u109 Z2364 109),Z3619⟩,⟨⟨(R u80 Z759 80),(R (R (R Z5030 u12 12) u76 76) u103 103),(R u80 Z759 80),(R u80 Z759 80)⟩,⟨Z1799,Z6867,Z1799,Z1799⟩,(R u49 Z2579 49),Z3843⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R (R Z4118 u12 12) u76 76) u127 127),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u24 Z1152 24),(R (R (R Z5730 u96 96) u103 103) u126 126),(R u24 Z1152 24),(R u24 Z1152 24)⟩,⟨Z1974,Z7524,Z1974,Z1974⟩,Z2965⟩,⟨⟨Z298,(R Z4824 u126 126),Z298,Z298⟩,⟨Z1363,Z6208,Z1363,Z1363⟩,Z2189,Z3325⟩,⟨⟨Z504,(R (R Z4970 u12 12) u76 76),Z504,Z504⟩,⟨(R u29 Z1557 29),Z6592,(R u29 Z1557 29),(R u29 Z1557 29)⟩,(R (R Z2456 u46 46) u64 64),Z3675⟩,⟨⟨Z926,(R Z5122 u112 112),Z926,Z926⟩,⟨Z1826,Z7029,Z1826,Z1826⟩,Z2626,Z3878⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4332,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1198 u88 88),Z5956,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2032,Z7544,Z2032,Z2032⟩,(R Z3022 u60 60)⟩,⟨⟨Z332,Z4870,Z332,Z332⟩,⟨Z1406,Z6362,Z1406,Z1406⟩,Z2237,Z3386⟩,⟨⟨Z554,(R (R (R Z4990 u12 12) u76 76) u127 127),Z554,Z554⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6664,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u49 Z2502 49),Z3732⟩,⟨⟨(R Z986 u84 84),Z5421,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1850,Z7145,Z1850,Z1850⟩,Z2743,Z4024⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4051 u12 12) u76 76),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u24 (R u20 Z994 20) 24),(R (R Z5459 u96 96) u112 112),(R u24 (R u20 Z994 20) 24),(R u24 (R u20 Z994 20) 24)⟩,⟨Z1855,Z7205,Z1855,Z1855⟩,(R Z2756 u56 56)⟩,⟨⟨Z180,(R Z4402 u112 112),Z180,Z180⟩,⟨(R u24 Z1204 24),Z5980,(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨Z2045,Z7555,Z2045,Z2045⟩,(R u124 Z3033 124)⟩,⟨⟨(R Z349 u103 103),(R (R Z4904 u12 12) u76 76),(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1411,Z6368,Z1411,Z1411⟩,Z2242,Z3427⟩,⟨⟨(R Z559 u76 76),(R (R Z4995 u12 12) u76 76),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨Z1733,Z6684,Z1733,Z1733⟩,(R u113 Z2508 113),Z3756⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4076 u12 12) u76 76),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1065,(R (R Z5537 u96 96) u112 112),Z1065,Z1065⟩,⟨(R u45 Z1873 45),Z7309,(R u45 Z1873 45),(R u45 Z1873 45)⟩,Z2807⟩,⟨⟨Z255,(R (R Z4632 u103 103) u112 112),Z255,Z255⟩,⟨Z1304,Z6060,Z1304,Z1304⟩,⟨(R u109 Z2122 109),Z7735,(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R u124 Z3094 124)⟩,⟨⟨(R u80 Z388 80),(R (R Z4924 u12 12) u76 76),(R u80 Z388 80),(R u80 Z388 80)⟩,⟨(R u93 Z1490 93),Z6436,(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u109 Z2316 109),Z3559⟩,⟨⟨(R u80 Z709 80),(R (R Z5015 u12 12) u76 76),(R u80 Z709 80),(R u80 Z709 80)⟩,⟨Z1763,Z6833,Z1763,Z1763⟩,(R u113 Z2551 113),Z3799⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4098 u12 12) u76 76),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1139,(R Z5623 u126 126),Z1139,Z1139⟩,⟨(R Z1948 u46 46),Z7496,(R Z1948 u46 46),(R Z1948 u46 46)⟩,(R u49 Z2901 49)⟩,⟨⟨Z286,(R (R (R Z4743 u12 12) u76 76) u103 103),Z286,Z286⟩,⟨Z1348,Z6140,Z1348,Z1348⟩,⟨Z2177,Z7835,Z2177,Z2177⟩,Z3229⟩,⟨⟨Z459,(R (R Z4957 u12 12) u76 76),Z459,Z459⟩,⟨(R u29 Z1508 29),Z6548,(R u29 Z1508 29),(R u29 Z1508 29)⟩,(R u45 Z2385 45),Z3637⟩,⟨⟨(R (R (R u80 (R Z829 u76 76) 80) u96 96) u112 112),(R (R (R Z5037 u12 12) u76 76) u112 112),(R (R (R u80 (R Z829 u76 76) 80) u96 96) u112 112),(R (R (R u80 (R Z829 u76 76) 80) u96 96) u112 112)⟩,⟨(R Z1814 u103 103),Z6906,(R Z1814 u103 103),(R Z1814 u103 103)⟩,(R u49 Z2591 49),Z3853⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4140,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1165,Z5754,Z1165,Z1165⟩,⟨Z1983,Z7531,Z1983,Z1983⟩,(R u124 Z2986 124)⟩,⟨⟨Z315,Z4842,Z315,Z315⟩,⟨Z1380,Z6252,Z1380,Z1380⟩,Z2198,Z3337⟩,⟨⟨(R Z509 u76 76),(R (R (R Z4977 u12 12) u76 76) u126 126),(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R u29 Z1569 29),Z6608,(R u29 Z1569 29),(R u29 Z1569 29)⟩,(R u49 Z2490 49),Z3690⟩,⟨⟨(R Z932 u84 84),Z5151,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1831,Z7084,Z1831,Z1831⟩,(R u124 Z2662 124),Z3883⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4055 u12 12) u76 76),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u20 Z998 20),(R (R Z5502 u112 112) u127 127),(R u20 Z998 20),(R u20 Z998 20)⟩,⟨Z1859,Z7238,Z1859,Z1859⟩,Z2770⟩,⟨⟨(R (R Z191 u76 76) u84 84),(R Z4510 u127 127),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R u24 (R u20 Z1212 20) 24),Z6000,(R u24 (R u20 Z1212 20) 24),(R u24 (R u20 Z1212 20) 24)⟩,⟨Z2069,Z7612,Z2069,Z2069⟩,(R u128 (R u124 Z3079 124) 128)⟩,⟨⟨(R u24 Z356 24),(R (R Z4909 u12 12) u76 76),(R u24 Z356 24),(R u24 Z356 24)⟩,⟨(R u20 Z1418 20),Z6380,(R u20 Z1418 20),(R u20 Z1418 20)⟩,(R Z2263 u60 60),Z3455⟩,⟨⟨(R Z563 u76 76),(R (R (R Z5001 u12 12) u76 76) u127 127),(R Z563 u76 76),(R Z563 u76 76)⟩,⟨Z1749,Z6740,Z1749,Z1749⟩,(R u113 Z2513 113),Z3763⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R (R Z4080 u12 12) u76 76) u96 96),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u93 Z1082 93),Z5544,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u109 Z1917 109),Z7313,(R u109 Z1917 109),(R u109 Z1917 109)⟩,(R (R Z2839 u103 103) u127 127)⟩,⟨⟨Z265,(R Z4692 u127 127),Z265,Z265⟩,⟨Z1317,Z6080,Z1317,Z1317⟩,⟨Z2140,Z7748,Z2140,Z2140⟩,(R u124 Z3098 124)⟩,⟨⟨(R u80 Z397 80),(R (R Z4928 u12 12) u76 76),(R u80 Z397 80),(R u80 Z397 80)⟩,⟨(R u93 Z1496 93),Z6500,(R u93 Z1496 93),(R u93 Z1496 93)⟩,(R u109 Z2321 109),Z3595⟩,⟨⟨Z724,(R (R (R Z5021 u12 12) u76 76) u103 103),Z724,Z724⟩,⟨Z1783,Z6842,Z1783,Z1783⟩,(R u113 Z2556 113),Z3818⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z4103 u12 12) u76 76) u112 112),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1144 u88 88),(R (R Z5661 u96 96) u126 126),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1963,Z7513,Z1963,Z1963⟩,(R u113 Z2933 113)⟩,⟨⟨Z290,(R (R (R Z4749 u12 12) u76 76) u126 126),Z290,Z290⟩,⟨Z1354,Z6156,Z1354,Z1354⟩,Z2182,Z3317⟩,⟨⟨Z478,(R (R (R Z4961 u12 12) u76 76) u112 112),Z478,Z478⟩,⟨(R u93 Z1532 93),Z6564,(R u93 Z1532 93),(R u93 Z1532 93)⟩,(R u45 Z2395 45),Z3644⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R (R Z5045 u12 12) u76 76) u126 126),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1819,Z6949,Z1819,Z1819⟩,(R u113 Z2605 113),Z3857⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4184 u126 126),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1190,(R Z5778 u127 127),Z1190,Z1190⟩,⟨Z1989,Z7535,Z1989,Z1989⟩,(R Z2997 u126 126)⟩,⟨⟨Z322,(R (R Z4851 u96 96) u103 103),Z322,Z322⟩,⟨Z1388,Z6268,Z1388,Z1388⟩,Z2209,Z3359⟩,⟨⟨Z525,(R (R Z4981 u12 12) u76 76),Z525,Z525⟩,⟨(R (R Z1629 u16 16) u64 64),Z6624,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,(R u49 Z2494 49),Z3706⟩,⟨⟨Z962,(R Z5182 u127 127),Z962,Z962⟩,⟨Z1835,Z7088,Z1835,Z1835⟩,(R u124 (R u120 Z2671 120) 124),(R (R Z3898 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4064 u12 12) u76 76),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u24 (R u20 Z1002 20) 24),(R Z5521 u96 96),(R u24 (R u20 Z1002 20) 24),(R u24 (R u20 Z1002 20) 24)⟩,⟨Z1864,Z7248,Z1864,Z1864⟩,Z2779⟩,⟨⟨(R u1 Z195 1),(R Z4592 u103 103),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u29 Z1255 29),Z6016,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u45 Z2084 45),Z7690,(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R u124 Z3086 124)⟩,⟨⟨(R u24 Z365 24),(R (R (R Z4913 u12 12) u76 76) u103 103),(R u24 Z365 24),(R u24 Z365 24)⟩,⟨(R u29 Z1473 29),Z6396,(R u29 Z1473 29),(R u29 Z1473 29)⟩,(R u124 Z2271 124),Z3462⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R (R Z5005 u12 12) u76 76) u96 96),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1753,Z6756,Z1753,Z1753⟩,(R u49 Z2523 49),Z3769⟩⟩,⟨⟨⟨Z35,(R (R Z4086 u12 12) u76 76),Z35,Z35⟩,⟨(R u24 Z1099 24),(R (R Z5565 u103 103) u127 127),(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨Z1930,Z7370,Z1930,Z1930⟩,(R u120 Z2872 120)⟩,⟨⟨Z270,(R (R Z4734 u12 12) u76 76),Z270,Z270⟩,⟨Z1327,Z6096,Z1327,Z1327⟩,⟨Z2151,Z7776,Z2151,Z2151⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨(R u1 Z414 1),(R (R (R Z4932 u12 12) u76 76) u112 112),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1500,Z6516,Z1500,Z1500⟩,(R u109 Z2328 109),Z3615⟩,⟨⟨(R u80 Z756 80),(R (R (R Z5027 u12 12) u76 76) u126 126),(R u80 Z756 80),(R u80 Z756 80)⟩,⟨Z1788,Z6856,Z1788,Z1788⟩,(R u49 Z2576 49),Z3824⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z4115 u12 12) u76 76) u126 126),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1148,(R (R Z5725 u96 96) u103 103),Z1148,Z1148⟩,⟨Z1971,Z7518,Z1971,Z1971⟩,Z2952⟩,⟨⟨Z295,(R Z4815 u96 96),Z295,Z295⟩,⟨Z1358,Z6192,Z1358,Z1358⟩,Z2186,Z3321⟩,⟨⟨Z495,(R (R Z4967 u12 12) u76 76),Z495,Z495⟩,⟨(R u29 Z1554 29),Z6580,(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u109 Z2421 109),Z3651⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R (R (R Z5056 u12 12) u76 76) u126 126) u127 127),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1823,Z6953,Z1823,Z1823⟩,(R u113 Z2615 113),Z3873⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4220,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1195 u88 88),(R Z5842 u127 127),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1999,Z7540,Z1999,Z1999⟩,Z3017⟩,⟨⟨Z328,(R Z4860 u103 103),Z328,Z328⟩,⟨Z1396,Z6350,Z1396,Z1396⟩,Z2229,Z3382⟩,⟨⟨Z538,(R (R Z4985 u12 12) u76 76),Z538,Z538⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6648,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u49 Z2498 49),Z3726⟩,⟨⟨(R Z983 u84 84),(R Z5277 u103 103),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1845,Z7092,Z1845,Z1845⟩,Z2731,(R (R Z3976 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4068 u12 12) u76 76),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u24 (R u20 Z1008 20) 24),(R Z5530 u126 126),(R u24 (R u20 Z1008 20) 24),(R u24 (R u20 Z1008 20) 24)⟩,⟨Z1868,Z7259,Z1868,Z1868⟩,Z2802⟩,⟨⟨(R u65 Z227 65),(R Z4620 u127 127),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u93 Z1287 93),Z6045,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 Z2110 109),Z7712,(R u109 Z2110 109),(R u109 Z2110 109)⟩,(R u128 (R u124 Z3090 124) 128)⟩,⟨⟨Z380,(R (R (R Z4919 u12 12) u76 76) u126 126),Z380,Z380⟩,⟨(R u93 Z1485 93),Z6420,(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R (R u45 Z2312 45) u46 46),Z3501⟩,⟨⟨Z688,(R (R (R (R Z5011 u12 12) u76 76) u96 96) u127 127),Z688,Z688⟩,⟨Z1759,Z6807,Z1759,Z1759⟩,(R u49 Z2528 49),Z3793⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z4092 u12 12) u76 76) u103 103),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u24 Z1111 24),(R Z5599 u96 96),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z1940,Z7492,Z1940,Z1940⟩,(R u128 (R u120 Z2880 120) 128)⟩,⟨⟨Z281,(R (R Z4739 u12 12) u76 76),Z281,Z281⟩,⟨Z1343,Z6120,Z1343,Z1343⟩,⟨Z2164,Z7801,Z2164,Z2164⟩,(R (R Z3179 u46 46) u64 64)⟩,⟨⟨(R u65 Z441 65),(R (R Z4953 u12 12) u76 76),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u29 Z1504 29),Z6536,(R u29 Z1504 29),(R u29 Z1504 29)⟩,(R (R Z2381 u112 112) u126 126),Z3620⟩,⟨⟨Z776,(R (R (R (R Z5031 u12 12) u76 76) u103 103) u112 112),Z776,Z776⟩,⟨Z1800,Z6876,Z1800,Z1800⟩,(R u49 Z2586 49),Z3845⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R (R Z4119 u12 12) u76 76) u127 127),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u24 Z1154 24),(R (R (R Z5731 u96 96) u103 103) u127 127),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z1975,Z7525,Z1975,Z1975⟩,(R Z2967 u60 60)⟩,⟨⟨Z299,Z4826,Z299,Z299⟩,⟨Z1364,Z6212,Z1364,Z1364⟩,Z2191,Z3326⟩,⟨⟨Z505,(R (R (R Z4971 u12 12) u76 76) u103 103),Z505,Z505⟩,⟨(R u29 Z1565 29),Z6596,(R u29 Z1565 29),(R u29 Z1565 29)⟩,(R (R Z2457 u16 16) u46 46),Z3677⟩,⟨⟨Z927,(R Z5127 u96 96),Z927,Z927⟩,⟨Z1827,Z7039,Z1827,Z1827⟩,Z2628,Z3879⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4369,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1199 u88 88),Z5960,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2034,Z7546,Z2034,Z2034⟩,(R Z3023 u60 60)⟩,⟨⟨Z334,(R Z4874 u126 126),Z334,Z334⟩,⟨Z1407,Z6364,Z1407,Z1407⟩,Z2238,Z3388⟩,⟨⟨Z555,(R (R (R Z4991 u12 12) u76 76) u96 96),Z555,Z555⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6668,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u49 Z2503 49),Z3733⟩,⟨⟨Z988,(R Z5426 u112 112),Z988,Z988⟩,⟨Z1851,Z7154,Z1851,Z1851⟩,Z2751,(R Z4030 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4052 u12 12) u76 76),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u24 (R u20 Z995 20) 24),Z5464,(R u24 (R u20 Z995 20) 24),(R u24 (R u20 Z995 20) 24)⟩,⟨Z1856,Z7206,Z1856,Z1856⟩,(R Z2757 u56 56)⟩,⟨⟨(R (R Z188 u76 76) u84 84),(R Z4414 u126 126),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u24 (R u20 Z1206 20) 24),Z5988,(R u24 (R u20 Z1206 20) 24),(R u24 (R u20 Z1206 20) 24)⟩,⟨Z2048,Z7559,Z2048,Z2048⟩,(R u124 Z3034 124)⟩,⟨⟨(R Z350 u103 103),(R (R Z4906 u12 12) u76 76),(R Z350 u103 103),(R Z350 u103 103)⟩,⟨Z1412,Z6370,Z1412,Z1412⟩,Z2243,Z3430⟩,⟨⟨(R Z560 u76 76),(R (R Z4996 u12 12) u76 76),(R Z560 u76 76),(R Z560 u76 76)⟩,⟨Z1734,Z6713,Z1734,Z1734⟩,(R u113 Z2509 113),Z3758⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R (R Z4077 u12 12) u76 76) u96 96),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u93 Z1070 93),(R (R Z5540 u96 96) u126 126),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1894,Z7310,Z1894,Z1894⟩,(R Z2810 u56 56)⟩,⟨⟨Z256,(R (R Z4644 u103 103) u126 126),Z256,Z256⟩,⟨Z1307,Z6064,Z1307,Z1307⟩,⟨(R u109 Z2128 109),Z7741,(R u109 Z2128 109),(R u109 Z2128 109)⟩,(R u128 (R u124 Z3095 124) 128)⟩,⟨⟨(R u80 Z390 80),(R (R Z4925 u12 12) u76 76),(R u80 Z390 80),(R u80 Z390 80)⟩,⟨(R u93 Z1492 93),Z6440,(R u93 Z1492 93),(R u93 Z1492 93)⟩,(R u109 Z2318 109),Z3575⟩,⟨⟨(R u80 Z710 80),(R (R (R Z5016 u12 12) u76 76) u112 112),(R u80 Z710 80),(R u80 Z710 80)⟩,⟨Z1765,Z6839,Z1765,Z1765⟩,(R u113 Z2552 113),Z3811⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4099 u12 12) u76 76),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1140,(R (R Z5630 u103 103) u126 126),Z1140,Z1140⟩,⟨Z1956,Z7497,Z1956,Z1956⟩,(R u49 Z2907 49)⟩,⟨⟨Z287,(R (R Z4744 u12 12) u76 76),Z287,Z287⟩,⟨Z1350,Z6148,Z1350,Z1350⟩,⟨Z2178,Z7844,Z2178,Z2178⟩,(R Z3232 u64 64)⟩,⟨⟨Z465,(R (R (R Z4958 u12 12) u76 76) u103 103),Z465,Z465⟩,⟨(R u29 Z1509 29),Z6552,(R u29 Z1509 29),(R u29 Z1509 29)⟩,(R u45 Z2386 45),Z3639⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R (R Z5040 u12 12) u76 76) u126 126),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1815,Z6918,Z1815,Z1815⟩,(R u113 Z2602 113),Z3854⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4156,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1167,(R Z5761 u103 103),Z1167,Z1167⟩,⟨Z1984,Z7532,Z1984,Z1984⟩,(R u124 Z2987 124)⟩,⟨⟨Z318,Z4843,Z318,Z318⟩,⟨Z1382,Z6256,Z1382,Z1382⟩,Z2199,Z3339⟩,⟨⟨(R Z511 u76 76),(R (R (R Z4978 u12 12) u76 76) u127 127),(R Z511 u76 76),(R Z511 u76 76)⟩,⟨(R u93 Z1590 93),Z6612,(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R u49 Z2491 49),Z3691⟩,⟨⟨(R Z933 u84 84),(R Z5166 u103 103),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1832,Z7085,Z1832,Z1832⟩,(R u124 (R u120 Z2665 120) 124),Z3884⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4056 u12 12) u76 76),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u20 Z999 20),(R (R Z5508 u126 126) u127 127),(R u20 Z999 20),(R u20 Z999 20)⟩,⟨Z1860,Z7239,Z1860,Z1860⟩,(R u120 Z2772 120)⟩,⟨⟨(R (R Z192 u76 76) u84 84),Z4556,(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨(R u24 (R u20 Z1213 20) 24),Z6004,(R u24 (R u20 Z1213 20) 24),(R u24 (R u20 Z1213 20) 24)⟩,⟨(R u120 Z2072 120),Z7625,(R u120 Z2072 120),(R u120 Z2072 120)⟩,(R u128 (R u124 Z3083 124) 128)⟩,⟨⟨Z357,(R (R (R Z4910 u12 12) u76 76) u96 96),Z357,Z357⟩,⟨(R u20 Z1424 20),Z6384,(R u20 Z1424 20),(R u20 Z1424 20)⟩,(R (R Z2266 u12 12) u60 60),Z3456⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R (R Z5002 u12 12) u76 76) u96 96),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1750,Z6741,Z1750,Z1750⟩,(R u113 Z2516 113),Z3764⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4081 u12 12) u76 76),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u93 Z1083 93),(R Z5550 u127 127),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z1920 u103 103),Z7314,(R Z1920 u103 103),(R Z1920 u103 103)⟩,(R u120 Z2867 120)⟩,⟨⟨Z267,(R (R Z4730 u126 126) u127 127),Z267,Z267⟩,⟨Z1321,Z6084,Z1321,Z1321⟩,⟨Z2145,Z7761,Z2145,Z2145⟩,(R u124 Z3102 124)⟩,⟨⟨(R Z402 u88 88),(R (R (R Z4929 u12 12) u76 76) u103 103),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R u93 Z1497 93),Z6504,(R u93 Z1497 93),(R u93 Z1497 93)⟩,(R u109 Z2322 109),Z3596⟩,⟨⟨(R Z747 u16 16),(R (R Z5022 u12 12) u76 76),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1784,Z6848,Z1784,Z1784⟩,(R u113 Z2557 113),Z3820⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z4104 u12 12) u76 76) u112 112),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1145 u88 88),(R Z5696 u126 126),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1967,Z7514,Z1967,Z1967⟩,(R u113 Z2934 113)⟩,⟨⟨Z291,(R (R (R Z4750 u12 12) u76 76) u127 127),Z291,Z291⟩,⟨Z1355,Z6164,Z1355,Z1355⟩,Z2183,Z3318⟩,⟨⟨(R Z483 u12 12),(R (R (R Z4964 u12 12) u76 76) u126 126),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u93 Z1534 93),Z6571,(R u93 Z1534 93),(R u93 Z1534 93)⟩,(R u45 Z2396 45),Z3645⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R (R Z5046 u12 12) u76 76) u127 127),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1820,Z6950,Z1820,Z1820⟩,(R u113 Z2612 113),Z3861⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4186 u127 127),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1191,(R (R Z5810 u112 112) u127 127),Z1191,Z1191⟩,⟨Z1993,Z7536,Z1993,Z1993⟩,Z2999⟩,⟨⟨Z323,(R Z4852 u96 96),Z323,Z323⟩,⟨Z1391,Z6272,Z1391,Z1391⟩,Z2210,Z3372⟩,⟨⟨Z530,(R (R Z4982 u12 12) u76 76),Z530,Z530⟩,⟨Z1659,Z6632,Z1659,Z1659⟩,(R u49 Z2495 49),Z3708⟩,⟨⟨Z979,(R (R Z5186 u112 112) u127 127),Z979,Z979⟩,⟨Z1836,Z7089,Z1836,Z1836⟩,(R u49 Z2682 49),Z3946⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4065 u12 12) u76 76),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u20 Z1005 20),Z5522,(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨Z1865,Z7249,Z1865,Z1865⟩,(R Z2785 u126 126)⟩,⟨⟨(R u1 Z206 1),Z4596,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1278,Z6020,Z1278,Z1278⟩,⟨(R u45 Z2095 45),Z7691,(R u45 Z2095 45),(R u45 Z2095 45)⟩,(R u124 Z3087 124)⟩,⟨⟨Z366,(R (R Z4914 u12 12) u76 76),Z366,Z366⟩,⟨(R u29 Z1475 29),Z6408,(R u29 Z1475 29),(R u29 Z1475 29)⟩,(R u124 Z2276 124),Z3465⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R (R Z5006 u12 12) u76 76) u96 96),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1755,Z6772,Z1755,Z1755⟩,(R u49 Z2524 49),Z3771⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4087 u12 12) u76 76),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1105,(R (R Z5580 u112 112) u127 127),Z1105,Z1105⟩,⟨Z1934,Z7390,Z1934,Z1934⟩,(R u128 (R u120 Z2874 120) 128)⟩,⟨⟨Z275,(R (R Z4736 u12 12) u76 76),Z275,Z275⟩,⟨Z1335,Z6108,Z1335,Z1335⟩,⟨Z2152,Z7778,Z2152,Z2152⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R u1 Z415 1),(R (R (R Z4935 u12 12) u76 76) u126 126),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u29 Z1501 29),Z6520,(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R u109 Z2360 109),Z3616⟩,⟨⟨(R u80 Z757 80),(R (R (R Z5028 u12 12) u76 76) u127 127),(R u80 Z757 80),(R u80 Z757 80)⟩,⟨Z1789,Z6857,Z1789,Z1789⟩,(R u49 Z2577 49),Z3830⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z4116 u12 12) u76 76) u126 126),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u24 Z1149 24),(R (R Z5726 u96 96) u103 103),(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨Z1972,Z7522,Z1972,Z1972⟩,Z2953⟩,⟨⟨Z296,Z4816,Z296,Z296⟩,⟨Z1359,Z6196,Z1359,Z1359⟩,Z2187,Z3323⟩,⟨⟨Z502,(R (R (R Z4968 u12 12) u76 76) u96 96),Z502,Z502⟩,⟨(R u29 Z1555 29),Z6584,(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R (R (R Z2433 u103 103) u112 112) u127 127),Z3665⟩,⟨⟨Z883,Z5092,Z883,Z883⟩,⟨Z1824,Z6957,Z1824,Z1824⟩,(R u113 Z2616 113),Z3874⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4224 u103 103),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1196 u88 88),(R (R Z5862 u126 126) u127 127),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2001,Z7542,Z2001,Z2001⟩,Z3018⟩,⟨⟨Z329,Z4862,Z329,Z329⟩,⟨Z1400,Z6352,Z1400,Z1400⟩,Z2235,Z3384⟩,⟨⟨Z550,(R (R (R Z4986 u12 12) u76 76) u112 112),Z550,Z550⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6656,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u49 Z2499 49),Z3729⟩,⟨⟨(R Z984 u84 84),(R Z5302 u127 127),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1848,Z7093,Z1848,Z1848⟩,Z2734,Z3994⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4070 u12 12) u76 76),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u20 Z1009 20),(R Z5531 u127 127),(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨Z1869,Z7266,Z1869,Z1869⟩,Z2804⟩,⟨⟨(R u65 Z233 65),(R Z4624 u103 103),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u93 Z1292 93),Z6047,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 Z2115 109),Z7725,(R u109 Z2115 109),(R u109 Z2115 109)⟩,(R u128 (R u124 Z3091 124) 128)⟩,⟨⟨(R u80 Z381 80),(R (R (R Z4920 u12 12) u76 76) u127 127),(R u80 Z381 80),(R u80 Z381 80)⟩,⟨(R u93 Z1486 93),Z6424,(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u109 Z2313 109),Z3503⟩,⟨⟨(R (R Z694 u16 16) u46 46),(R (R Z5012 u12 12) u76 76),(R (R Z694 u16 16) u46 46),(R (R Z694 u16 16) u46 46)⟩,⟨Z1760,Z6811,Z1760,Z1760⟩,(R u49 Z2530 49),Z3794⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4094 u12 12) u76 76),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1127,(R (R Z5600 u96 96) u103 103),Z1127,Z1127⟩,⟨Z1943,Z7493,Z1943,Z1943⟩,(R u128 (R u120 Z2883 120) 128)⟩,⟨⟨Z282,(R (R (R Z4740 u12 12) u76 76) u96 96),Z282,Z282⟩,⟨Z1344,Z6128,Z1344,Z1344⟩,⟨Z2171,Z7806,Z2171,Z2171⟩,(R (R Z3181 u46 46) u64 64)⟩,⟨⟨(R u65 Z446 65),(R (R Z4954 u12 12) u76 76),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u29 Z1505 29),Z6538,(R u29 Z1505 29),(R u29 Z1505 29)⟩,Z2382,Z3632⟩,⟨⟨(R u80 Z805 80),(R (R (R (R Z5034 u12 12) u76 76) u103 103) u126 126),(R u80 Z805 80),(R u80 Z805 80)⟩,⟨Z1811,Z6887,Z1811,Z1811⟩,(R u49 Z2587 49),Z3848⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R (R Z4120 u12 12) u76 76) u127 127),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u24 Z1155 24),(R (R Z5741 u96 96) u126 126),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z1976,Z7527,Z1976,Z1976⟩,(R Z2970 u60 60)⟩,⟨⟨Z300,(R Z4827 u96 96),Z300,Z300⟩,⟨Z1368,Z6216,Z1368,Z1368⟩,Z2192,Z3327⟩,⟨⟨(R Z506 u76 76),(R (R Z4972 u12 12) u76 76),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u29 Z1566 29),Z6604,(R u29 Z1566 29),(R u29 Z1566 29)⟩,(R (R (R Z2458 u16 16) u46 46) u64 64),Z3680⟩,⟨⟨Z929,(R Z5136 u126 126),Z929,Z929⟩,⟨Z1828,Z7042,Z1828,Z1828⟩,(R (R Z2649 u56 56) u60 60),Z3880⟩⟩,⟨⟨⟨Z141,Z4374,Z141,Z141⟩,⟨Z1200,Z5964,Z1200,Z1200⟩,⟨Z2035,Z7548,Z2035,Z2035⟩,(R Z3024 u60 60)⟩,⟨⟨Z340,(R Z4877 u103 103),Z340,Z340⟩,⟨Z1408,Z6365,Z1408,Z1408⟩,Z2239,Z3412⟩,⟨⟨Z556,(R (R Z4992 u12 12) u76 76),Z556,Z556⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6676,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u49 Z2504 49),Z3735⟩,⟨⟨(R u24 (R u20 Z990 20) 24),(R Z5441 u126 126),(R u24 (R u20 Z990 20) 24),(R u24 (R u20 Z990 20) 24)⟩,⟨Z1852,Z7165,Z1852,Z1852⟩,Z2752,(R Z4032 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4053 u12 12) u76 76),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u24 (R u20 Z996 20) 24),Z5466,(R u24 (R u20 Z996 20) 24),(R u24 (R u20 Z996 20) 24)⟩,⟨Z1857,Z7207,Z1857,Z1857⟩,(R u120 Z2763 120)⟩,⟨⟨(R Z189 u76 76),(R Z4416 u126 126),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u24 (R u20 Z1207 20) 24),Z5992,(R u24 (R u20 Z1207 20) 24),(R u24 (R u20 Z1207 20) 24)⟩,⟨(R Z2053 u56 56),Z7562,(R Z2053 u56 56),(R Z2053 u56 56)⟩,(R u124 Z3035 124)⟩,⟨⟨(R Z351 u103 103),(R (R Z4907 u12 12) u76 76),(R Z351 u103 103),(R Z351 u103 103)⟩,⟨Z1413,Z6372,Z1413,Z1413⟩,Z2247,Z3451⟩,⟨⟨(R Z561 u76 76),(R (R (R Z4997 u12 12) u76 76) u112 112),(R Z561 u76 76),(R Z561 u76 76)⟩,⟨Z1735,Z6723,Z1735,Z1735⟩,(R u113 Z2511 113),Z3759⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R (R Z4078 u12 12) u76 76) u96 96),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u93 Z1076 93),(R (R Z5541 u96 96) u127 127),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u109 Z1905 109),Z7311,(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R u120 Z2817 120)⟩,⟨⟨Z261,(R Z4656 u112 112),Z261,Z261⟩,⟨Z1310,Z6068,Z1310,Z1310⟩,⟨Z2133,Z7742,Z2133,Z2133⟩,(R u128 (R u124 Z3096 124) 128)⟩,⟨⟨Z392,(R (R (R Z4926 u12 12) u76 76) u96 96),Z392,Z392⟩,⟨(R u93 Z1493 93),Z6444,(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u109 Z2319 109),Z3589⟩,⟨⟨(R u80 Z712 80),(R (R (R Z5019 u12 12) u76 76) u126 126),(R u80 Z712 80),(R u80 Z712 80)⟩,⟨Z1770,Z6840,Z1770,Z1770⟩,(R u113 Z2554 113),Z3813⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4100 u12 12) u76 76),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1142 u88 88),(R Z5642 u127 127),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1957,Z7499,Z1957,Z1957⟩,(R u113 Z2927 113)⟩,⟨⟨Z288,(R (R Z4745 u12 12) u76 76),Z288,Z288⟩,⟨Z1352,Z6152,Z1352,Z1352⟩,⟨Z2180,Z7846,Z2180,Z2180⟩,(R Z3234 u64 64)⟩,⟨⟨Z466,(R (R Z4959 u12 12) u76 76),Z466,Z466⟩,⟨(R u29 Z1510 29),Z6556,(R u29 Z1510 29),(R u29 Z1510 29)⟩,(R u45 Z2393 45),Z3641⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R (R Z5041 u12 12) u76 76) u127 127),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1817 u103 103),Z6946,(R Z1817 u103 103),(R Z1817 u103 103)⟩,(R u113 Z2603 113),Z3855⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4160 u103 103),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1186,Z5768,Z1186,Z1186⟩,⟨Z1986,Z7533,Z1986,Z1986⟩,(R u124 Z2988 124)⟩,⟨⟨Z320,(R Z4849 u96 96),Z320,Z320⟩,⟨Z1384,Z6260,Z1384,Z1384⟩,Z2203,Z3351⟩,⟨⟨Z512,(R (R Z4979 u12 12) u76 76),Z512,Z512⟩,⟨(R u93 Z1591 93),Z6616,(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R u49 Z2492 49),Z3697⟩,⟨⟨Z934,(R (R Z5170 u103 103) u126 126),Z934,Z934⟩,⟨Z1833,Z7086,Z1833,Z1833⟩,(R u120 Z2666 120),Z3885⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4062 u12 12) u76 76),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u24 (R u20 Z1000 20) 24),(R Z5510 u96 96),(R u24 (R u20 Z1000 20) 24),(R u24 (R u20 Z1000 20) 24)⟩,⟨Z1862,Z7240,Z1862,Z1862⟩,(R u120 Z2773 120)⟩,⟨⟨(R (R Z193 u76 76) u84 84),(R Z4560 u103 103),(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨(R u24 Z1215 24),Z6008,(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨(R u120 Z2075 120),Z7688,(R u120 Z2075 120),(R u120 Z2075 120)⟩,(R u128 (R u124 Z3084 124) 128)⟩,⟨⟨(R u24 Z359 24),(R (R Z4911 u12 12) u76 76),(R u24 Z359 24),(R u24 Z359 24)⟩,⟨(R u124 Z1443 124),Z6388,(R u124 Z1443 124),(R u124 Z1443 124)⟩,(R (R Z2267 u12 12) u60 60),Z3458⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R (R Z5003 u12 12) u76 76) u96 96),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1751,Z6754,Z1751,Z1751⟩,(R u113 Z2521 113),Z3765⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4082 u12 12) u76 76),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1095,(R Z5558 u127 127),Z1095,Z1095⟩,⟨Z1924,Z7317,Z1924,Z1924⟩,(R u128 (R u120 Z2868 120) 128)⟩,⟨⟨Z268,(R (R Z4732 u126 126) u127 127),Z268,Z268⟩,⟨Z1322,Z6088,Z1322,Z1322⟩,⟨Z2146,Z7769,Z2146,Z2146⟩,Z3105⟩,⟨⟨Z406,(R (R Z4930 u12 12) u76 76),Z406,Z406⟩,⟨(R u93 Z1498 93),Z6508,(R u93 Z1498 93),(R u93 Z1498 93)⟩,(R u109 Z2323 109),Z3613⟩,⟨⟨(R Z748 u16 16),(R (R Z5023 u12 12) u76 76),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1786,Z6849,Z1786,Z1786⟩,(R u113 Z2558 113),Z3821⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z4113 u12 12) u76 76) u126 126),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1146,(R (R Z5701 u112 112) u127 127),Z1146,Z1146⟩,⟨Z1968,Z7515,Z1968,Z1968⟩,Z2942⟩,⟨⟨Z292,Z4775,Z292,Z292⟩,⟨Z1356,Z6180,Z1356,Z1356⟩,Z2184,Z3319⟩,⟨⟨Z491,(R (R (R Z4965 u12 12) u76 76) u127 127),Z491,Z491⟩,⟨(R (R Z1552 u96 96) u126 126),Z6572,(R (R Z1552 u96 96) u126 126),(R (R Z1552 u96 96) u126 126)⟩,(R u45 Z2397 45),Z3647⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R (R (R Z5049 u12 12) u76 76) u112 112) u126 126),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1821,Z6951,Z1821,Z1821⟩,(R u113 Z2613 113),Z3866⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4188 u127 127),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1192,(R (R Z5826 u103 103) u126 126),Z1192,Z1192⟩,⟨Z1996,Z7537,Z1996,Z1996⟩,Z3011⟩,⟨⟨Z324,(R (R Z4857 u96 96) u126 126),Z324,Z324⟩,⟨Z1394,Z6284,Z1394,Z1394⟩,Z2223,Z3373⟩,⟨⟨Z531,(R (R (R Z4983 u12 12) u76 76) u103 103),Z531,Z531⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6636,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u49 Z2496 49),Z3716⟩,⟨⟨Z980,Z5225,Z980,Z980⟩,⟨Z1837,Z7090,Z1837,Z1837⟩,(R u113 Z2708 113),(R (R Z3974 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4066 u12 12) u76 76),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u24 (R u20 Z1006 20) 24),(R Z5524 u103 103),(R u24 (R u20 Z1006 20) 24),(R u24 (R u20 Z1006 20) 24)⟩,⟨Z1866,Z7251,Z1866,Z1866⟩,Z2787⟩,⟨⟨(R u1 Z207 1),(R Z4602 u112 112),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u93 Z1281 93),Z6024,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u45 Z2096 45),Z7705,(R u45 Z2096 45),(R u45 Z2096 45)⟩,(R u124 Z3088 124)⟩,⟨⟨(R u24 Z369 24),(R (R Z4915 u12 12) u76 76),(R u24 Z369 24),(R u24 Z369 24)⟩,⟨(R u29 Z1483 29),Z6412,(R u29 Z1483 29),(R u29 Z1483 29)⟩,(R u124 Z2282 124),Z3467⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R (R (R Z5007 u12 12) u76 76) u96 96) u112 112),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1756,Z6798,Z1756,Z1756⟩,(R u49 Z2525 49),Z3773⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4088 u12 12) u76 76),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u24 Z1107 24),(R (R Z5586 u126 126) u127 127),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1936,Z7490,Z1936,Z1936⟩,(R u128 (R u120 Z2877 120) 128)⟩,⟨⟨Z276,(R (R Z4737 u12 12) u76 76),Z276,Z276⟩,⟨Z1336,Z6114,Z1336,Z1336⟩,⟨Z2156,Z7789,Z2156,Z2156⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R u65 Z434 65),(R (R (R Z4936 u12 12) u76 76) u127 127),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u29 Z1502 29),Z6524,(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R u109 Z2362 109),Z3618⟩,⟨⟨(R u80 Z758 80),(R (R (R Z5029 u12 12) u76 76) u103 103),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨Z1791,Z6863,Z1791,Z1791⟩,(R u49 Z2578 49),Z3842⟩⟩,⟨⟨⟨Z88,(R (R (R Z4117 u12 12) u76 76) u127 127),Z88,Z88⟩,⟨(R u24 Z1151 24),(R (R (R Z5727 u96 96) u103 103) u112 112),(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨Z1973,Z7523,Z1973,Z1973⟩,Z2964⟩,⟨⟨Z297,(R Z4818 u103 103),Z297,Z297⟩,⟨Z1360,Z6204,Z1360,Z1360⟩,Z2188,Z3324⟩,⟨⟨Z503,(R (R Z4969 u12 12) u76 76),Z503,Z503⟩,⟨(R u29 Z1556 29),Z6588,(R u29 Z1556 29),(R u29 Z1556 29)⟩,Z2440,Z3672⟩,⟨⟨(R u20 Z894 20),(R Z5100 u126 126),(R u20 Z894 20),(R u20 Z894 20)⟩,⟨Z1825,Z7009,Z1825,Z1825⟩,(R u113 Z2617 113),Z3875⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4231,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1197 u88 88),Z5922,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2030,Z7543,Z2030,Z2030⟩,(R Z3021 u60 60)⟩,⟨⟨Z331,(R Z4866 u126 126),Z331,Z331⟩,⟨Z1402,Z6360,Z1402,Z1402⟩,Z2236,Z3385⟩,⟨⟨Z551,(R (R (R Z4989 u12 12) u76 76) u126 126),Z551,Z551⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6660,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u49 Z2500 49),Z3730⟩,⟨⟨(R Z985 u84 84),Z5419,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1849,Z7138,Z1849,Z1849⟩,Z2742,Z4002⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4072 u12 12) u76 76),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1042,(R Z5533 u96 96),Z1042,Z1042⟩,⟨Z1870,Z7285,Z1870,Z1870⟩,Z2805⟩,⟨⟨Z244,(R Z4627 u103 103),Z244,Z244⟩,⟨(R u93 Z1293 93),Z6048,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 Z2116 109),Z7733,(R u109 Z2116 109),(R u109 Z2116 109)⟩,(R u124 Z3092 124)⟩,⟨⟨(R u80 Z384 80),(R (R Z4922 u12 12) u76 76),(R u80 Z384 80),(R u80 Z384 80)⟩,⟨(R u93 Z1488 93),Z6428,(R u93 Z1488 93),(R u93 Z1488 93)⟩,(R u109 Z2314 109),Z3506⟩,⟨⟨(R (R Z695 u16 16) u46 46),(R (R (R Z5013 u12 12) u76 76) u103 103),(R (R Z695 u16 16) u46 46),(R (R Z695 u16 16) u46 46)⟩,⟨Z1761,Z6812,Z1761,Z1761⟩,(R u49 Z2532 49),Z3795⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4096 u12 12) u76 76),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1128,(R (R Z5603 u96 96) u112 112),Z1128,Z1128⟩,⟨(R Z1945 u46 46),Z7494,(R Z1945 u46 46),(R Z1945 u46 46)⟩,(R u120 (R Z2889 u88 88) 120)⟩,⟨⟨Z284,(R (R Z4741 u12 12) u76 76),Z284,Z284⟩,⟨Z1345,Z6132,Z1345,Z1345⟩,⟨Z2172,Z7810,Z2172,Z2172⟩,(R (R Z3182 u46 46) u64 64)⟩,⟨⟨(R u65 Z447 65),(R (R (R Z4955 u12 12) u76 76) u96 96),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u29 Z1506 29),Z6540,(R u29 Z1506 29),(R u29 Z1506 29)⟩,(R u45 Z2383 45),Z3633⟩,⟨⟨(R (R (R u80 (R Z826 u76 76) 80) u96 96) u112 112),(R (R (R (R Z5035 u12 12) u76 76) u103 103) u127 127),(R (R (R u80 (R Z826 u76 76) 80) u96 96) u112 112),(R (R (R u80 (R Z826 u76 76) 80) u96 96) u112 112)⟩,⟨(R Z1812 u103 103),Z6893,(R Z1812 u103 103),(R Z1812 u103 103)⟩,(R u49 Z2589 49),Z3850⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4132,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u24 Z1158 24),(R (R (R Z5746 u96 96) u112 112) u127 127),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z1980,Z7528,Z1980,Z1980⟩,(R u124 Z2975 124)⟩,⟨⟨Z309,(R Z4838 u96 96),Z309,Z309⟩,⟨Z1370,Z6224,Z1370,Z1370⟩,Z2193,Z3331⟩,⟨⟨(R Z507 u76 76),(R (R Z4973 u12 12) u76 76),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R u29 Z1567 29),Z6605,(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R (R (R Z2459 u16 16) u46 46) u64 64),Z3684⟩,⟨⟨(R Z930 u84 84),(R (R Z5143 u96 96) u112 112),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1829,Z7054,Z1829,Z1829⟩,(R u124 (R u120 Z2659 120) 124),Z3881⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4384,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u24 (R u20 Z1202 20) 24),Z5968,(R u24 (R u20 Z1202 20) 24),(R u24 (R u20 Z1202 20) 24)⟩,⟨Z2039,Z7550,Z2039,Z2039⟩,(R u124 Z3028 124)⟩,⟨⟨Z343,(R (R Z4881 u103 103) u126 126),Z343,Z343⟩,⟨Z1409,Z6366,Z1409,Z1409⟩,Z2240,Z3417⟩,⟨⟨Z557,(R (R Z4993 u12 12) u76 76),Z557,Z557⟩,⟨Z1712,Z6680,Z1712,Z1712⟩,(R u49 Z2505 49),Z3739⟩,⟨⟨(R u20 Z992 20),(R Z5443 u96 96),(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1853,Z7202,Z1853,Z1853⟩,Z2754,(R Z4042 u126 126)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24586 ok24586)

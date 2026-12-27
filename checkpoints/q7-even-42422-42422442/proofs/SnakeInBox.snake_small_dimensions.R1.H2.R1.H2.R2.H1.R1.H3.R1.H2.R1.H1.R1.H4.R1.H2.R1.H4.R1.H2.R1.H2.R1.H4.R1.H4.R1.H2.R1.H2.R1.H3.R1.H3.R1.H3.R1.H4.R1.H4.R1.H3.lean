import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H4_R1_H4_R1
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
private def s42234 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3285391) (lf 8707745983091911983112) (lf 57349)) (node (lf 127005875364007) (lf 864785697394393132) (lf 891809489148756016) (lf 127005875364007)) (node (lf 4362592303) (lf 9150404802561591132190) (lf 4362592303) (lf 4362592303)) (node (lf 17114603743) (lf 1130512368053829652) (lf 17114603743) (lf 17114603743))) (node (node (lf 1122313) (lf 3424565) (lf 6051207674188580175886) (lf 1122313)) (node (lf 6936768500368374268044) (lf 1116998271643877440) (lf 9076897092324469669996) (lf 6936768500368374268044)) (node (lf 57729259987013) (lf 9372062976718496792620) (lf 57729259987013) (lf 57729259987013)) (node (lf 7986815079) (lf 1130504672680280102) (lf 7986815079) (lf 7986815079))) (node (node (lf 10035389073414974177288) (lf 3408225) (lf 6789140490831622602772) (lf 10035389073414974177288)) (node (lf 12282388627) (lf 1008900880973791248) (lf 12282388627) (lf 12282388627)) (node (lf 5033746447) (lf 7822320312737077985344) (lf 5033746447) (lf 5033746447)) (node (lf 16040927441) (lf 1071964473856475204) (lf 16040927441) (lf 16040927441))) (node (node (lf 1515657) (lf 109964249595920) (lf 7674728330355460833316) (lf 1515657)) (node (lf 3825655861) (lf 7895990175650529263644) (lf 3825655861) (lf 3825655861)) (node (lf 1108003719927611542) (lf 1098963530357309448) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 9372063017957968363734) (lf 8559919828922833928200) (lf 9372063017957968363734) (lf 9372063017957968363734)))) (node (node (node (lf 1335435) (lf 3211535) (lf 1062924286098604040) (lf 1335435)) (node (lf 7046897703) (lf 954870335063883822) (lf 7674737348549831868472) (lf 7046897703)) (node (lf 12819226783) (lf 8265105202209998159902) (lf 12819226783) (lf 12819226783)) (node (lf 843877) (lf 792718756635082774) (lf 843877) (lf 843877))) (node (node (lf 13624254603) (lf 3440961) (lf 8560027918612425900046) (lf 13624254603)) (node (lf 91277957880799342247591950) (lf 963886874261880899) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 57729796874249) (lf 9371810776238875213870) (lf 57729796874249) (lf 57729796874249)) (node (lf 16577781959) (lf 1130537658029604902) (lf 16577781959) (lf 16577781959))) (node (node (lf 10537312403) (lf 3309933) (lf 6494001593950499291158) (lf 10537312403)) (node (lf 93091568025198314593222676) (lf 1008905279020367888) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 15101206729) (lf 8265096218100487585864) (lf 15101206729) (lf 15101206729)) (node (lf 16443662547) (lf 1130537660177088582) (lf 16443662547) (lf 16443662547))) (node (node (lf 10537312397) (lf 878288799225069596) (lf 1062939679261392932) (lf 10537312397)) (node (lf 12953526453) (lf 9371765730346996776988) (lf 12953526453) (lf 12953526453)) (node (lf 12691900403601495457864) (lf 936833944040112140) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 8121131113) (lf 6493929528659879837704) (lf 8121131113) (lf 8121131113)))) (node (node (node (lf 10000343173) (lf 3473693) (lf 8559928838321111941132) (lf 10000343173)) (node (lf 1400875) (lf 1008905283517022260) (lf 9076689904751377694788) (lf 1400875)) (node (lf 680003) (lf 7822230229749414133804) (lf 680003) (lf 680003)) (node (lf 1990887) (lf 1130534358420930582) (lf 1990887) (lf 1990887))) (node (node (lf 10537246853) (lf 3457353) (lf 7231916388498450808846) (lf 10537246853)) (node (lf 8781505959783715651750) (lf 1117015865977405536) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 8560226109437932765320) (lf 7822284277342989189172) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7315742795) (lf 1071953478740197424) (lf 7315742795) (lf 7315742795))) (node (node (lf 30238650327059) (lf 3342711) (lf 1098960780235833366) (lf 30238650327059)) (node (lf 1499191) (lf 963880277192015888) (lf 1499191) (lf 1499191)) (node (lf 64327135043605) (lf 9372062999808240975958) (lf 64327135043605) (lf 64327135043605)) (node (lf 136905641074869) (lf 130852286480472) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 1581215) (lf 1008892084880957468) (lf 7305739406784581795878) (lf 1581215)) (node (lf 2056381) (lf 9150548916650155622428) (lf 2056381) (lf 2056381)) (node (lf 2056415) (lf 792718756098211854) (lf 2056415) (lf 2056415)) (node (lf 1121531563521933496) (lf 6494001586253917896712) (lf 1121531563521933496) (lf 1121531563521933496)))) (node (node (node (lf 2617368583) (lf 3424553) (lf 9002803818478277361676) (lf 2617368583)) (node (lf 90671650296583557193433100) (lf 1116992774085738550) (lf 8781695123058330501190) (lf 90671650296583557193433100)) (node (lf 15369674949) (lf 9150449846254446313516) (lf 15369674949) (lf 15369674949)) (node (lf 7852564549) (lf 1130512369127571492) (lf 7852564549) (lf 7852564549))) (node (node (lf 86871016292486) (lf 3424599) (lf 7674737325460087685134) (lf 86871016292486)) (node (lf 11215908654132681342992) (lf 783713199668314128) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14832672909) (lf 7822284278442500816950) (lf 14832672909) (lf 14832672909)) (node (lf 1957999) (lf 1062950677531951160) (lf 1957999) (lf 1957999))) (node (node (lf 14429905047) (lf 89620666875920) (lf 7674638258362913259556) (lf 14429905047)) (node (lf 101717107859607) (lf 7084261378811794538524) (lf 101717107859607) (lf 101717107859607)) (node (lf 65426915254343) (lf 828747552714588168) (lf 65426915254343) (lf 65426915254343)) (node (lf 113039213253971785714155574) (lf 1130537662727225452) (lf 113039213253971785714155574) (lf 113039213253971785714155574))) (node (node (lf 6778363941) (lf 900806791725080606) (lf 9076861025044543668262) (lf 6778363941)) (node (lf 532541) (lf 6715398556030482104350) (lf 532541) (lf 532541)) (node (lf 1843421) (lf 1071941932995690510) (lf 1843421) (lf 1843421)) (node (lf 1148555360443547838) (lf 8560081958509419560968) (lf 1148555360443547838) (lf 1148555360443547838))))) (node (node (node (node (lf 548883) (lf 3449251) (lf 7674737322161552801800) (lf 548883)) (node (lf 1035927981531652258) (lf 1008900885470511148) (lf 9002902917461288992816) (lf 1035927981531652258)) (node (lf 4228309023) (lf 7896071241543333707806) (lf 4228309023) (lf 4228309023)) (node (lf 17114587295) (lf 1044920335634071572) (lf 17114587295) (lf 17114587295))) (node (node (lf 4899086345) (lf 3424567) (lf 7305586271203111387150) (lf 4899086345)) (node (lf 8707709974640019669132) (lf 1144019866924638272) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 44535120453641) (lf 9371756733043346669614) (lf 44535120453641) (lf 44535120453641)) (node (lf 7449927751) (lf 1130512369261789222) (lf 7449927751) (lf 7449927751))) (node (node (lf 1204243) (lf 3539297) (lf 6494001592850987663380) (lf 1204243)) (node (lf 31339638579237) (lf 819750793317302288) (lf 31339638579237) (lf 31339638579237)) (node (lf 12322920488879407054862) (lf 9371846814931498893376) (lf 12322920488879407054862) (lf 12322920488879407054862)) (node (lf 15906709681) (lf 1107993270875504708) (lf 15906709681) (lf 15906709681))) (node (node (lf 253979) (lf 117653516083216) (lf 891802892078989348) (lf 253979)) (node (lf 8120639543) (lf 7084360458003596869660) (lf 8120639543) (lf 8120639543)) (node (lf 48934106603593) (lf 698136016963354636) (lf 48934106603593) (lf 48934106603593)) (node (lf 9372063017957162926262) (lf 6124958618387998687240) (lf 9372063017957162926262) (lf 9372063017957162926262)))) (node (node (node (lf 7158066364012550996100) (lf 3490065) (lf 8707908112678497615880) (lf 7158066364012550996100)) (node (lf 7046832165) (lf 1008913530592428078) (lf 936849883469054008) (lf 7046832165)) (node (lf 1581121) (lf 9371954882630858309662) (lf 1581121) (lf 1581121)) (node (lf 827427) (lf 882790749182656534) (lf 827427) (lf 827427))) (node (node (lf 1155085) (lf 3547567) (lf 9076536752677232869390) (lf 1155085)) (node (lf 105015240155303) (lf 1117009266760155220) (lf 105015240155303) (lf 105015240155303)) (node (lf 114912455614661) (lf 8265096203806836424750) (lf 114912455614661) (lf 114912455614661)) (node (lf 1908841) (lf 882802294390292528) (lf 1908841) (lf 1908841))) (node (node (lf 117110136283283) (lf 3309935) (lf 7231916392896497319958) (lf 117110136283283)) (node (lf 101716973625493) (lf 900819985864507408) (lf 101716973625493) (lf 101716973625493)) (node (lf 16309199059) (lf 9150548940839411433544) (lf 16309199059) (lf 16309199059)) (node (lf 9224480056519836713138) (lf 1044949473161969744) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10551816850382935736334) (lf 810737553593761820) (lf 9076843009546522525732) (lf 10551816850382935736334)) (node (lf 1116998273120780468) (lf 8265006121918684200988) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 761931) (lf 1071941932861472780) (lf 761931) (lf 761931)) (node (lf 66528306077753) (lf 675614716802023432) (lf 66528306077753) (lf 66528306077753)))) (node (node (node (lf 11074117765) (lf 3408159) (lf 6493992581253686394892) (lf 11074117765)) (node (lf 15772000427) (lf 1144013272338382900) (lf 1044942872669519940) (lf 15772000427)) (node (lf 1728707) (lf 9371756731943835041836) (lf 1728707) (lf 1728707)) (node (lf 1925283) (lf 1130538756467507222) (lf 1925283) (lf 1925283))) (node (node (lf 1171471) (lf 3440975) (lf 8560081961807954444302) (lf 1171471)) (node (lf 8781505959233624260750) (lf 1144037463741677664) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1663051) (lf 9371810779537410097204) (lf 1663051) (lf 1663051)) (node (lf 16040943787) (lf 1107982275759226928) (lf 16040943787) (lf 16040943787))) (node (node (lf 10256632915856606773254) (lf 3219847) (lf 6789149506826970382372) (lf 10256632915856606773254)) (node (lf 65424767508519) (lf 1117009263874179088) (lf 65424767508519) (lf 65424767508519)) (node (lf 134704470319301) (lf 698136016694919176) (lf 134704470319301) (lf 134704470319301)) (node (lf 9150688575524852891828) (lf 138005219033176) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 1843393) (lf 1144003926019784732) (lf 8707691956389057855526) (lf 1843393)) (node (lf 2056383) (lf 9372062967922403770396) (lf 2056383) (lf 2056383)) (node (lf 1728667) (lf 882790748645785614) (lf 1728667) (lf 1728667)) (node (lf 136905574121656) (lf 7674593206973476683784) (lf 136905574121656) (lf 136905574121656)))) (node (node (node (lf 4765048839) (lf 3391789) (lf 7674728317161321299980) (lf 4765048839)) (node (lf 90673421238059478307602444) (lf 1144021519950659638) (lf 1044949469739286608) (lf 90673421238059478307602444)) (node (lf 1630279) (lf 8265042159511796252716) (lf 1630279) (lf 1630279)) (node (lf 16443580645) (lf 1044925283906158628) (lf 16443580645) (lf 16443580645))) (node (node (lf 783713206178758790) (lf 3211609) (lf 936826793724870670) (lf 783713206178758790)) (node (lf 12953460909) (lf 900806791724777488) (lf 12953460909) (lf 12953460909)) (node (lf 1062963874826322060) (lf 9371810780636921724982) (lf 1062963874826322060) (lf 1062963874826322060)) (node (lf 13503584176538450182190) (lf 1130537659237564472) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 118208171532423) (lf 94568939094032) (lf 8781442902787499622436) (lf 118208171532423)) (node (lf 135801968418983) (lf 9150296715071022415900) (lf 135801968418983) (lf 135801968418983)) (node (lf 103367511432038939215151174) (lf 891797947497889800) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 136905775538359) (lf 1130537662861443182) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 810742502000967812) (lf 963877533244899358) (lf 828759094365454384) (lf 810742502000967812)) (node (lf 4094009373) (lf 7895990176750040891422) (lf 4094009373) (lf 4094009373)) (node (lf 1826911) (lf 698140415546802196) (lf 1826911) (lf 1826911)) (node (lf 1040481) (lf 9076590792574226530312) (lf 1040481) (lf 1040481))))) (node (node (node (node (lf 1204357) (lf 3178761) (lf 8781541966586139164680) (lf 1204357)) (node (lf 3288653861) (lf 1144008874291871788) (lf 9002947953457562779696) (lf 3288653861)) (node (lf 8523341855) (lf 7822320294045380313118) (lf 8523341855) (lf 8523341855)) (node (lf 6510338137) (lf 1071941933398343700) (lf 6510338137) (lf 6510338137))) (node (node (lf 109960357789828) (lf 3359035) (lf 9076473702282449567758) (lf 109960357789828)) (node (lf 26941189316623) (lf 963880284506996808) (lf 26941189316623) (lf 26941189316623)) (node (lf 48933703852101) (lf 8264961095818015064110) (lf 48933703852101) (lf 48933703852101)) (node (lf 6912794663) (lf 137999850078246) (lf 6912794663) (lf 6912794663))) (node (node (lf 1220629) (lf 3309923) (lf 9002947938064399990804) (lf 1220629)) (node (lf 31339638464533) (lf 963865983540641808) (lf 31339638464533) (lf 31339638464533)) (node (lf 6510223433) (lf 9371900858127027437632) (lf 6510223433) (lf 6510223433)) (node (lf 130857723297968) (lf 108862053744710) (lf 130857723297968) (lf 130857723297968))) (node (node (lf 1269907) (lf 123158389325840) (lf 9076689887159191650340) (lf 1269907)) (node (lf 8120705081) (lf 8264952078723155656732) (lf 8120705081) (lf 8120705081)) (node (lf 66526426882121) (lf 747682759690207244) (lf 66526426882121) (lf 66526426882121)) (node (lf 66528440393833) (lf 7305550239107557474312) (lf 66528440393833) (lf 66528440393833)))) (node (node (node (lf 2483101701) (lf 3277077) (lf 6051171644292049518604) (lf 2483101701)) (node (lf 3825606665) (lf 1144009973803499566) (lf 1107986671322464312) (lf 3825606665)) (node (lf 12953575601) (lf 7084333445201925619756) (lf 12953575601) (lf 12953575601)) (node (lf 942147) (lf 936833944711200790) (lf 942147) (lf 942147))) (node (node (lf 24740152582149) (lf 3260741) (lf 7305658328797149446158) (lf 24740152582149)) (node (lf 131403519221903) (lf 1008923970718318659) (lf 131403519221903) (lf 131403519221903)) (node (lf 114912455614601) (lf 9371909855430677545006) (lf 114912455614601) (lf 114912455614601)) (node (lf 16712016103) (lf 936845489918836784) (lf 16712016103) (lf 16712016103))) (node (node (lf 12147925125) (lf 3277173) (lf 7305739397988488773654) (lf 12147925125)) (node (lf 134702859460757) (lf 1116992771199516688) (lf 134702859460757) (lf 134702859460757)) (node (lf 16309182611) (lf 9372062992111659581512) (lf 16309182611) (lf 16309182611)) (node (lf 8121131061) (lf 1130534362313244752) (lf 8121131061) (lf 8121131061))) (node (node (lf 86441664369572064459407374) (lf 900809546141335580) (lf 7231916401692590342182) (lf 86441664369572064459407374)) (node (lf 516147) (lf 7896107269240841109532) (lf 516147) (lf 516147)) (node (lf 12765570287955020955674) (lf 698139315632504846) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 8120901689) (lf 6493992579054663139336) (lf 8120901689) (lf 8120901689)))) (node (node (node (lf 13221798021) (lf 3522847) (lf 738667310608580620) (lf 13221798021)) (node (lf 1417261) (lf 900819985864613942) (lf 8560226107782356140102) (lf 1417261)) (node (lf 11953940559313576148996) (lf 7896026213243641315372) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1876069) (lf 792723704772952100) (lf 1876069) (lf 1876069))) (node (node (lf 3154255887) (lf 3244369) (lf 7305739393590442262542) (lf 3154255887)) (node (lf 26941189365777) (lf 711654505045000208) (lf 26941189365777) (lf 26941189365777)) (node (lf 14027415693) (lf 8265096207105371308084) (lf 14027415693) (lf 14027415693)) (node (lf 7315693613) (lf 891813891691561016) (lf 7315693613) (lf 7315693613))) (node (node (lf 10671546515) (lf 3473789) (lf 747687704002871332) (lf 10671546515)) (node (lf 93694038668630720082395158) (lf 1144031961552699408) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1098999269653364932) (lf 698140414741495816) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 69827109511255) (lf 1130534363923857512) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 352291) (lf 878296495940796446) (lf 7305793449980110340134) (lf 352291)) (node (lf 1400987) (lf 7084324430306089467934) (lf 1400987) (lf 1400987)) (node (lf 1810525) (lf 1130512367651176462) (lf 1810525) (lf 1810525)) (node (lf 958573) (lf 8781397851398063046664) (lf 958573) (lf 958573)))) (node (node (node (lf 13355786375) (lf 3408175) (lf 936825694213242892) (lf 13355786375)) (node (lf 103915728511141) (lf 954868679756505152) (lf 8781695128555888640080) (lf 103915728511141)) (node (lf 1035945575462789314) (lf 8265096202707324796972) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 15906676933) (lf 1071946881670430756) (lf 15906676933) (lf 15906676933))) (node (node (lf 26939175854089) (lf 3359067) (lf 1044913185855569934) (lf 26939175854089)) (node (lf 3557187603) (lf 1116979577059786768) (lf 3557187603) (lf 3557187603)) (node (lf 5436432455) (lf 9371846809433940754486) (lf 5436432455) (lf 5436432455)) (node (lf 16040911023) (lf 936856485035114564) (lf 16040911023) (lf 16040911023))) (node (node (lf 10134659209) (lf 98966985670672) (lf 7305739405685070168100) (lf 10134659209)) (node (lf 7010591510958326464662) (lf 7895981168451274506268) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 103367511432038389123694614) (lf 85221278679048) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 136905775440087) (lf 5239505895649074839560) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 8412526040113556504708) (lf 1116982328389730334) (lf 9076626843361478115376) (lf 8412526040113556504708)) (node (lf 12953559213) (lf 7084360459103108497438) (lf 12953559213) (lf 12953559213)) (node (lf 6510338079) (lf 1130494775867523092) (lf 6510338079) (lf 6510338079)) (node (lf 991297) (lf 828737104132898824) (lf 991297) (lf 991297))))) (node (node (node (node (lf 1204359) (lf 3326217) (lf 8560226073697495678984) (lf 1204359)) (node (lf 3825606695) (lf 864786796906020910) (lf 1107982273275953200) (lf 3825606695)) (node (lf 17114341567) (lf 7896161313535881281566) (lf 17114341567) (lf 17114341567)) (node (lf 12986944728738600517712) (lf 1107970730417373204) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 5033287691) (lf 3506491) (lf 7231862345302922264590) (lf 5033287691)) (node (lf 61026049810471) (lf 1144024264971190339) (lf 61026049810471) (lf 61026049810471)) (node (lf 48933166948361) (lf 7822284274044454305838) (lf 48933166948361) (lf 48933166948361)) (node (lf 15638257831) (lf 1130533259983028262) (lf 15638257831) (lf 15638257831))) (node (node (lf 46732801187861) (lf 3309929) (lf 6789140491931134230550) (lf 46732801187861)) (node (lf 93089501971846011145191444) (lf 819754091852234768) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1513262256791027728) (lf 9150593972437638709312) (lf 1513262256791027728) (lf 1513262256791027728)) (node (lf 129757943038128) (lf 1062958374113345606) (lf 129757943038128) (lf 129757943038128))) (node (node (lf 10478020865789331144716) (lf 139648916504592) (lf 8781587017975575740452) (lf 10478020865789331144716)) (node (lf 136901614297269) (lf 7379517370382741323804) (lf 136901614297269) (lf 136901614297269)) (node (lf 66526963769417) (lf 828747552983023628) (lf 66526963769417) (lf 66526963769417)) (node (lf 8121147449) (lf 8707502788712033533960) (lf 8121147449) (lf 8121147449)))) (node (node (node (lf 4630618117) (lf 3326231) (lf 7231763265011608305676) (lf 4630618117)) (node (lf 10920724719606016802824) (lf 864790095440904244) (lf 7674737355146901635140) (lf 10920724719606016802824)) (node (lf 869299194305118384) (lf 9150368781461153497132) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1990885) (lf 1130531059885998102) (lf 1990885) (lf 1990885))) (node (node (lf 95118293049483) (lf 3211591) (lf 8707610878401625505806) (lf 95118293049483)) (node (lf 131404458746023) (lf 1117010368419266646) (lf 131404458746023) (lf 131404458746023)) (node (lf 128106595131529) (lf 7084369478396991160372) (lf 128106595131529) (lf 128106595131529)) (node (lf 16712016073) (lf 1044931880975925296) (lf 16712016073) (lf 16712016073))) (node (node (lf 117108525670533) (lf 3228023) (lf 7674737329858134196246) (lf 117108525670533)) (node (lf 9002857885867424759956) (lf 963875879145439248) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 64327403610181) (lf 9371954912317672259668) (lf 64327403610181) (lf 64327403610181)) (node (lf 136905641320661) (lf 127553751547992) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 8191210140077751713934) (lf 963856087935901724) (lf 8560081975002093977638) (lf 8191210140077751713934)) (node (lf 1564861) (lf 8265096193911231774748) (lf 1564861) (lf 1564861)) (node (lf 2056413) (lf 1130493675953225742) (lf 2056413) (lf 2056413)) (node (lf 136905775554745) (lf 738665111585325064) (lf 136905775554745) (lf 136905775554745)))) (node (node (node (lf 1543577607) (lf 3211559) (lf 7305703363693911605260) (lf 1543577607)) (node (lf 26941055082509) (lf 963877534855512118) (lf 1044943972181147718) (lf 26941055082509)) (node (lf 15369576645) (lf 7379562415175108132908) (lf 15369576645) (lf 15369576645)) (node (lf 7047258149) (lf 1130504672546062372) (lf 7047258149) (lf 7047258149))) (node (node (lf 81604190059559036492267526) (lf 3490133) (lf 8707691943194918322190) (lf 81604190059559036492267526)) (node (lf 4362477613) (lf 1008892084880637968) (lf 4362477613) (lf 4362477613)) (node (lf 14027366541) (lf 9150593965840568942644) (lf 14027366541) (lf 14027366541)) (node (lf 15906726061) (lf 101165472350264) (lf 15906726061) (lf 15906726061))) (node (node (lf 12282224791) (lf 3383707) (lf 9076545771971115532324) (lf 12282224791)) (node (lf 93696104730989123407757334) (lf 6346391615862070296604) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 9003002017000365523092) (lf 747682759421771784) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 113039213253971786519593046) (lf 1130538761970434152) (lf 113039213253971786519593046) (lf 113039213253971786519593046))) (node (node (lf 1400995) (lf 819741998096760862) (lf 8560226090190170095654) (lf 1400995)) (node (lf 1548349) (lf 8264916051025648255006) (lf 1548349) (lf 1548349)) (node (lf 761941) (lf 137998239465486) (lf 761941) (lf 761941)) (node (lf 14093884494345342271550) (lf 7231916385199915925512) (lf 14093884494345342271550) (lf 14093884494345342271550)))) (node (node (node (lf 11208417415) (lf 3244337) (lf 6051198666989325418510) (lf 11208417415)) (node (lf 130304007577741) (lf 1008911876090232867) (lf 1108015258624950360) (lf 130304007577741)) (node (lf 1035945575395639430) (lf 9150548925446248644652) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15369543845) (lf 1130538757407031332) (lf 15369543845) (lf 15369543845))) (node (node (lf 44531361882121) (lf 3490139) (lf 9076842997451894620174) (lf 44531361882121)) (node (lf 92487031301390908245950482) (lf 819749693805658128) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 5436399631) (lf 9150548930943806783542) (lf 5436399631) (lf 5436399631)) (node (lf 1144045712696983726) (lf 1044942876092203076) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 12416376969) (lf 105557411520528) (lf 8707691955289546227748) (lf 12416376969)) (node (lf 9076653869361651826838) (lf 6641611578635998052380) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 135804116066455) (lf 1062934733338279944) (lf 135804116066455) (lf 135804116066455)) (node (lf 140204310421687) (lf 7231754255613330292744) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 6912598055) (lf 783720904101576748) (lf 8560172052492199690288) (lf 6912598055)) (node (lf 12684992669) (lf 9371756724247253647390) (lf 12684992669) (lf 12684992669)) (node (lf 1040479) (lf 1130504671472320532) (lf 1040479) (lf 1040479)) (node (lf 3187075) (lf 7305793433487435923464) (lf 3187075) (lf 3187075)))))) (node (node (node (node (node (lf 155653) (lf 3293443) (lf 8781532959386884407304) (lf 155653)) (node (lf 127005338427527) (lf 900814494413422636) (lf 8560181059691454447664) (lf 127005338427527)) (node (lf 4362592287) (lf 9371765731446508404766) (lf 4362592287) (lf 4362592287)) (node (lf 15101321375) (lf 1130517865612050452) (lf 15101321375) (lf 15101321375))) (node (node (lf 1140924423) (lf 3522869) (lf 6124994650483552600078) (lf 1140924423)) (node (lf 8707709976289488486564) (lf 1116998268757762112) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 40136939708425) (lf 7084360467899201519662) (lf 40136939708425) (lf 40136939708425)) (node (lf 7047274567) (lf 882796796832153638) (lf 7047274567) (lf 7047274567))) (node (node (lf 10035389090457605750796) (lf 3473761) (lf 7305649324896429572116) (lf 10035389090457605750796)) (node (lf 16308953267) (lf 1116987273641295888) (lf 16308953267) (lf 16308953267)) (node (lf 7449665551) (lf 7896107289032050409536) (lf 7449665551) (lf 7449665551)) (node (lf 16040927409) (lf 1130534361507938372) (lf 16040927409) (lf 16040927409))) (node (node (lf 101165137297544) (lf 116559171977232) (lf 882795692824231972) (lf 101165137297544)) (node (lf 66524279136309) (lf 8264925057125391384604) (lf 66524279136309) (lf 66524279136309)) (node (lf 1108007568553853078) (lf 1130537656016338952) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 9372063017957968363702) (lf 5460875831733246869512) (lf 9372063017957968363702) (lf 9372063017957968363702)))) (node (node (node (lf 1597579) (lf 3375377) (lf 1071931485487562760) (lf 1597579)) (node (lf 7046750217) (lf 963865983540813870) (lf 891813887195267128) (lf 7046750217)) (node (lf 17114325167) (lf 9150548917749667250206) (lf 17114325167) (lf 17114325167)) (node (lf 876645) (lf 1130500273559961622) (lf 876645) (lf 876645))) (node (node (lf 11476787339) (lf 3473729) (lf 8707601871202370748430) (lf 11476787339)) (node (lf 91277957943850287122169870) (lf 963886881576763476) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 57730333745161) (lf 7896107279136445759534) (lf 57730333745161) (lf 57730333745161)) (node (lf 16577781927) (lf 1130538757541249062) (lf 16577781927) (lf 16577781927))) (node (node (lf 12147925139) (lf 3211631) (lf 6789149499130388987926) (lf 12147925139)) (node (lf 101716973740197) (lf 1116991671687872528) (lf 101716973740197) (lf 101716973740197)) (node (lf 1728595) (lf 9150539933640156676168) (lf 1728595) (lf 1728595)) (node (lf 16443662515) (lf 1130538759688732742) (lf 16443662515) (lf 16443662515))) (node (node (lf 8117414155484147122316) (lf 783715955829489692) (lf 1098968476817227812) (lf 8117414155484147122316)) (node (lf 136902151184565) (lf 7379562406379015110684) (lf 136902151184565) (lf 136902151184565)) (node (lf 12691900407449987498056) (lf 85221547114508) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 8121131097) (lf 7231799291609604079624) (lf 8121131097) (lf 8121131097)))) (node (node (node (lf 11074084997) (lf 3490077) (lf 6493929530858903093260) (lf 11074084997)) (node (lf 3154485291) (lf 1008905279020490804) (lf 936856480538820676) (lf 3154485291)) (node (lf 1614019) (lf 7896017206044386557996) (lf 1614019) (lf 1614019)) (node (lf 1892547) (lf 1098963531296833558) (lf 1892547) (lf 1892547))) (node (node (lf 11610988677) (lf 3490121) (lf 7305703364793423233038) (lf 11610988677)) (node (lf 8781442908838841073806) (lf 1144037459110920227) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1044945627757707400) (lf 7896071253637961613364) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16040960235) (lf 1130534360165761072) (lf 16040960235) (lf 16040960235))) (node (node (lf 47830836371475) (lf 3449251) (lf 9076861016248450646038) (lf 47830836371475)) (node (lf 31339772796967) (lf 1008916274136809488) (lf 31339772796967) (lf 31339772796967)) (node (lf 102762974726248130400632900) (lf 9372063005305799114848) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1117027414004498644) (lf 138004682096728) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 1843359) (lf 1008913529384468508) (lf 7674674288259443916838) (lf 1843359)) (node (lf 1564851) (lf 9371909845535072895004) (lf 1564851) (lf 1564851)) (node (lf 1826971) (lf 1130500273023090702) (lf 1826971) (lf 1826971)) (node (lf 136905708437688) (lf 6789149491433807593480) (lf 136905708437688) (lf 136905708437688)))) (node (node (node (lf 4764852231) (lf 3457321) (lf 7674674273965792755724) (lf 4764852231)) (node (lf 90673421238059478307651620) (lf 1116992771199623222) (lf 9076843028238220197958) (lf 90673421238059478307651620)) (node (lf 14295801989) (lf 9371810775139363586092) (lf 14295801989) (lf 14295801989)) (node (lf 7852564517) (lf 936838892849070116) (lf 7852564517) (lf 7852564517))) (node (node (lf 95667109314694) (lf 3473751) (lf 891790797451083790) (lf 95667109314694)) (node (lf 106114751783085) (lf 810734797835190288) (lf 106114751783085) (lf 106114751783085)) (node (lf 15906414733) (lf 7896071254737473241142) (lf 15906414733) (lf 15906414733)) (node (lf 7449960495) (lf 1130533261190987832) (lf 7449960495) (lf 7449960495))) (node (node (lf 118208171532435) (lf 85766403489808) (lf 792723700276658212) (lf 118208171532435)) (node (lf 135802102669479) (lf 7822131141761518780444) (lf 135802102669479) (lf 135802102669479)) (node (lf 48934106488855) (lf 1130504670667014152) (lf 48934106488855) (lf 48934106488855)) (node (lf 113039213249465437307715638) (lf 1108015261108060268) (lf 113039213249465437307715638) (lf 113039213249465437307715638))) (node (node (lf 88255274414894044026257412) (lf 900827138461597726) (lf 9076897053841562697766) (lf 88255274414894044026257412)) (node (lf 4094074925) (lf 7084333437505344225310) (lf 4094074925) (lf 4094074925)) (node (lf 1810645) (lf 1130534357884059662) (lf 1810645) (lf 1810645)) (node (lf 1148555359906676926) (lf 8707655911099364409352) (lf 1148555359906676926) (lf 1148555359906676926))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3482023) (lf 891787498916200456) (lf 77978150488493595035746308)) (node (lf 1035923583015338118) (lf 1008900880973979692) (lf 9076689893756261417008) (lf 1035923583015338118)) (node (lf 8523341879) (lf 8265006123018195828766) (lf 8523341879) (lf 8523341879)) (node (lf 1144037465621446814) (lf 1130531059751780372) (lf 1144037465621446814) (lf 1144037465621446814))) (node (node (lf 9740205138888510980100) (lf 3473719) (lf 7674521152677973508110) (lf 9740205138888510980100)) (node (lf 8707709976289488437388) (lf 1144021520621748288) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 57730333745223) (lf 7084369475098456277038) (lf 57730333745223) (lf 57730333745223)) (node (lf 7449927719) (lf 936839992360697894) (lf 7449927719) (lf 7449927719))) (node (node (lf 1543675923) (lf 3162467) (lf 6789194534027151147028) (lf 1543675923)) (node (lf 31339638579221) (lf 864786790262095888) (lf 31339638579221) (lf 31339638579221)) (node (lf 12322920488879407022094) (lf 7896161332227578953792) (lf 12322920488879407022094) (lf 12322920488879407022094)) (node (lf 15906513073) (lf 1130538759554515012) (lf 15906513073) (lf 15906513073))) (node (node (lf 221195) (lf 117660831105040) (lf 8560181053094384680996) (lf 221195)) (node (lf 4362543157) (lf 7379508363183486566428) (lf 4362543157) (lf 4362543157)) (node (lf 66526426882133) (lf 698139315498287116) (lf 66526426882133) (lf 66526426882133)) (node (lf 9372058511608756486326) (lf 6493893499862860808200) (lf 9372058511608756486326) (lf 9372058511608756486326)))) (node (node (node (lf 1089541) (lf 3522833) (lf 9003056017858387312648) (lf 1089541)) (node (lf 3825508361) (lf 1116988376039227438) (lf 8560226100085774745656) (lf 3825508361)) (node (lf 4362543153) (lf 9372062969021915398174) (lf 4362543153) (lf 4362543153)) (node (lf 942183) (lf 1130511268676403222) (lf 942183) (lf 942183))) (node (node (lf 15944059559947) (lf 3178821) (lf 6494001589552452780046) (lf 15944059559947)) (node (lf 97318524477583) (lf 1117009263874179139) (lf 97318524477583) (lf 97318524477583)) (node (lf 128106595147973) (lf 9371900848231422787630) (lf 128106595147973) (lf 128106595147973)) (node (lf 7047258185) (lf 1130511270421233712) (lf 7047258185) (lf 7047258185))) (node (node (lf 10537312389) (lf 3342703) (lf 7305703369191469744150) (lf 10537312389)) (node (lf 134702591025317) (lf 954863182198259728) (lf 134702591025317) (lf 134702591025317)) (node (lf 14295916691) (lf 9371909869724328706120) (lf 14295916691) (lf 14295916691)) (node (lf 2007157) (lf 1130531063778312272) (lf 2007157) (lf 2007157))) (node (node (lf 10551960965571011592206) (lf 819740898585133084) (lf 9076861023945032040484) (lf 10551960965571011592206)) (node (lf 516157) (lf 9150449837458353291292) (lf 516157) (lf 516157)) (node (lf 778323) (lf 1098963530625744908) (lf 778323) (lf 778323)) (node (lf 66528305946681) (lf 8559964864919107715080) (lf 66528305946681) (lf 66528305946681)))) (node (node (node (lf 13221601413) (lf 3440927) (lf 6789140486433576091660) (lf 13221601413)) (node (lf 11745452171) (lf 1144021519816441908) (lf 1098986069003272260) (lf 11745452171)) (node (lf 1613893) (lf 7084369473998944649260) (lf 1613893) (lf 1613893)) (node (lf 1990851) (lf 747687700647411739) (lf 1990851) (lf 1990851))) (node (node (lf 17043571204107) (lf 3457359) (lf 8707655914397899292686) (lf 17043571204107)) (node (lf 1450033) (lf 1144050655733727352) (lf 1450033) (lf 1450033)) (node (lf 1925323) (lf 7822320306140008218676) (lf 1925323) (lf 1925323)) (node (lf 9224444023324234301610) (lf 1130538758212337712) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 10256777031044682629126) (lf 3375485) (lf 7231871364596804927524) (lf 10256777031044682629126)) (node (lf 65424767508503) (lf 1144030862041055248) (lf 65424767508503) (lf 65424767508503)) (node (lf 117112149942421) (lf 1130481580922486792) (lf 117112149942421) (lf 117112149942421)) (node (lf 1103514964915290292) (lf 1062977065811017832) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 123158188507292) (lf 1144000075715338268) (lf 8781478932684030279718) (lf 123158188507292)) (node (lf 1466539) (lf 6420241643651337650206) (lf 1466539) (lf 1466539)) (node (lf 2056395) (lf 1130511268139532302) (lf 2056395) (lf 2056395)) (node (lf 2089211) (lf 747672310840082440) (lf 2089211) (lf 2089211)))) (node (node (node (lf 9597689991) (lf 3457325) (lf 7674737324360576057356) (lf 9597689991)) (node (lf 97318390292645) (lf 900825489529700416) (lf 1071971067906162768) (lf 97318390292645)) (node (lf 5839069255) (lf 9150485875051465343020) (lf 5839069255) (lf 5839069255)) (node (lf 15638241477) (lf 1130531060825522212) (lf 15638241477) (lf 15638241477))) (node (node (lf 9346855575561) (lf 3277145) (lf 8560226076996030562318) (lf 9346855575561)) (node (lf 105564995961004) (lf 954849988058529808) (lf 105564995961004) (lf 105564995961004)) (node (lf 1062970472298791052) (lf 7896107283534492270646) (lf 1062970472298791052) (lf 1062970472298791052)) (node (lf 17114718443) (lf 1130538758749208632) (lf 17114718443) (lf 17114718443))) (node (node (lf 118209782210711) (lf 95668450738192) (lf 9002803831672416895012) (lf 118209782210711)) (node (lf 105015642742935) (lf 9371657643955939688476) (lf 105015642742935) (lf 105015642742935)) (node (lf 103366625961301253300994070) (lf 1130512367248523272) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 140204444672231) (lf 1108016360619688046) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 1026919682631049378) (lf 1008895937332641822) (lf 8560118009296671146032) (lf 1026919682631049378)) (node (lf 499757) (lf 8264925058224903012382) (lf 499757) (lf 499757)) (node (lf 6510338135) (lf 1130485979774369812) (lf 6510338135) (lf 6510338135)) (node (lf 1040449) (lf 7231952413996934955016) (lf 1040449) (lf 1040449))))) (node (node (node (node (lf 1335429) (lf 3211529) (lf 9002902895471056437256) (lf 1335429)) (node (lf 3825524773) (lf 1144008871808360492) (lf 1044931877553242160) (lf 3825524773)) (node (lf 12953575607) (lf 8265042151815214858270) (lf 12953575607) (lf 12953575607)) (node (lf 53332555800657) (lf 1130534358286712852) (lf 53332555800657) (lf 53332555800657))) (node (node (lf 1006739467) (lf 3391803) (lf 6125057700878335901710) (lf 1006739467)) (node (lf 61026184060967) (lf 1008916274136809539) (lf 61026184060967) (lf 61026184060967)) (node (lf 57729796874309) (lf 9150404811357684154414) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040927463) (lf 1044926383417786406) (lf 16040927463) (lf 16040927463))) (node (node (lf 29139004465171) (lf 3342691) (lf 9076861015148939018260) (lf 29139004465171)) (node (lf 64325255864357) (lf 1008901980485435408) (lf 64325255864357) (lf 64325255864357)) (node (lf 5436416017) (lf 8265105220901695832128) (lf 5436416017) (lf 5436416017)) (node (lf 1071986469257216176) (lf 138001997561926) (lf 1071986469257216176) (lf 1071986469257216176))) (node (node (lf 1269899) (lf 136350381572112) (lf 936838888352776228) (lf 1269899)) (node (lf 11511308769138242404404) (lf 9150395794262824747036) (lf 11511308769138242404404) (lf 11511308769138242404404)) (node (lf 53332287332425) (lf 1130494775330652172) (lf 53332287332425) (lf 53332287332425)) (node (lf 66528440393817) (lf 7674485120582419595272) (lf 66528440393817) (lf 66528440393817)))) (node (node (node (lf 4630585349) (lf 3293461) (lf 6124958620587021942796) (lf 4630585349)) (node (lf 7046897713) (lf 1144009971319988270) (lf 8707908139066776682552) (lf 7046897713)) (node (lf 12953559225) (lf 7822203208151649861676) (lf 12953559225) (lf 12953559225)) (node (lf 106994141370981130044981282) (lf 85222218203158) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 24740957921293) (lf 3293509) (lf 7674593210272011567118) (lf 24740957921293)) (node (lf 96218744414351) (lf 1008923977362178134) (lf 96218744414351) (lf 96218744414351)) (node (lf 128106595147913) (lf 9150593962542034059310) (lf 128106595147913) (lf 128106595147913)) (node (lf 15638257865) (lf 1130517867491098672) (lf 15638257865) (lf 15638257865))) (node (node (lf 14295408773) (lf 3309941) (lf 828744800714293270) (lf 14295408773)) (node (lf 134702322458773) (lf 1144014369366392848) (lf 134702322458773) (lf 134702322458773)) (node (lf 1744981) (lf 8265105231896812109908) (lf 1744981) (lf 1744981)) (node (lf 66528305913909) (lf 1130537660848177232) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 10671546511) (lf 900805692213452828) (lf 7305703377987562766374) (lf 10671546511)) (node (lf 516139) (lf 8265042150715703230492) (lf 516139) (lf 516139)) (node (lf 1827037) (lf 1130485979371716622) (lf 1827037) (lf 1827037)) (node (lf 66527500640313) (lf 6789140484234552836104) (lf 66527500640313) (lf 66527500640313)))) (node (node (node (lf 7231862348606289805445) (lf 3227941) (lf 9002749775282748817420) (lf 7231862348606289805445)) (node (lf 59926672416811) (lf 954863182198366262) (lf 8781587036667273412678) (lf 59926672416811)) (node (lf 97926681115941660810297348) (lf 8264961094718503436332) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7315726437) (lf 1130500274499485732) (lf 7315726437) (lf 7315726437))) (node (node (lf 25840603750411) (lf 3375445) (lf 7674674275065304383502) (lf 25840603750411)) (node (lf 4362477615) (lf 783712100156669968) (lf 4362477615) (lf 4362477615)) (node (lf 15906463941) (lf 9150539922645040398388) (lf 15906463941) (lf 15906463941)) (node (lf 1639370194860933164) (lf 1130512370469748792) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 12282159251) (lf 3506557) (lf 8560036937906308562980) (lf 12282159251)) (node (lf 93696104730989123407855654) (lf 1117015860944044048) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 990909030104334484) (lf 1130485978969063432) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 69827109511223) (lf 1099005862830047336) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 417827) (lf 783715955963707422) (lf 882796792335859750) (lf 417827)) (node (lf 2056363) (lf 7379472335485979164702) (lf 2056363) (lf 2056363)) (node (lf 6510321749) (lf 936833944174329870) (lf 6510321749) (lf 6510321749)) (node (lf 1711431637323710524) (lf 9002758780282980319240) (lf 1711431637323710524) (lf 1711431637323710524)))) (node (node (node (lf 10134610055) (lf 3440943) (lf 8560226075896518934540) (lf 10134610055)) (node (lf 97318390243469) (lf 963875884313002048) (lf 9003056057440805912656) (lf 97318390243469)) (node (lf 963880284776317062) (lf 9150539918246993887276) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 15906676901) (lf 1130534359360454692) (lf 15906676901) (lf 15906676901))) (node (node (lf 44531361898505) (lf 3391835) (lf 1071934784022446094) (lf 44531361898505)) (node (lf 7717953587) (lf 1144001175226662928) (lf 7717953587) (lf 7717953587)) (node (lf 7449747531) (lf 8265096208204882935862) (lf 7449747531) (lf 7449747531)) (node (lf 17114718383) (lf 1130517868833275972) (lf 17114718383) (lf 17114718383))) (node (node (lf 12416376981) (lf 100059182293008) (lf 7674674287159932289060) (lf 12416376981)) (node (lf 9076653869361651925158) (lf 8264916049926136627228) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 135804116164807) (lf 137997836812296) (lf 135804116164807) (lf 135804116164807)) (node (lf 136905775440055) (lf 6051162634893771505672) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 1368103) (lf 1116979577060089886) (lf 7305793455477668479024) (lf 1368103)) (node (lf 12953559197) (lf 7379508364282998194206) (lf 12953559197) (lf 12953559197)) (node (lf 778327) (lf 792718756500865044) (lf 778327) (lf 778327)) (node (lf 794689) (lf 8560117987306438590472) (lf 794689) (lf 794689))))) (node (node (node (node (lf 1335431) (lf 3358987) (lf 9002947931467330224136) (lf 1335431)) (node (lf 3288653833) (lf 864786790463569966) (lf 9003056039848619868208) (lf 3288653833)) (node (lf 12819292335) (lf 8265096195010743402526) (lf 12819292335) (lf 12819292335)) (node (lf 15101321425) (lf 738675561106538518) (lf 15101321425) (lf 15101321425))) (node (node (lf 80396297311661228071944203) (lf 3350935) (lf 7305649321597894688782) (lf 80396297311661228071944203)) (node (lf 61026049777679) (lf 1144024269602144328) (lf 61026049777679) (lf 61026049777679)) (node (lf 57729259970569) (lf 7896071250339426730030) (lf 57729259970569) (lf 57729259970569)) (node (lf 16577847527) (lf 1071947981182058534) (lf 16577847527) (lf 16577847527))) (node (node (lf 10182836931262867980292) (lf 3195245) (lf 7305649325995941199894) (lf 10182836931262867980292)) (node (lf 93091568025198314593337380) (lf 864790088797028368) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 15101206729) (lf 9371954901322555981888) (lf 15101206729) (lf 15101206729)) (node (lf 1990771) (lf 1130533262130511942) (lf 1990771) (lf 1990771))) (node (node (lf 10478164998020038606868) (lf 139646432993296) (lf 9002947946860493013028) (lf 10478164998020038606868)) (node (lf 12953526455) (lf 7896026204447548293148) (lf 12953526455) (lf 12953526455)) (node (lf 103972048137830297584173128) (lf 882790748511567884) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (node (lf 66528440295513) (lf 9002650693891923230728) (lf 66528440295513) (lf 66528440295513)))) (node (node (node (lf 4630683653) (lf 3375389) (lf 7305550241306580729868) (lf 4630683653)) (node (lf 10920940892388130586632) (lf 864790088998453300) (lf 891820484265033796) (lf 10920940892388130586632)) (node (lf 565315) (lf 9371729710346070769708) (lf 565315) (lf 565315)) (node (lf 1876163) (lf 1062934734277804054) (lf 1876163) (lf 1876163))) (node (node (lf 10537246859) (lf 3260743) (lf 9002758783581515202574) (lf 10537246859)) (node (lf 131403384938639) (lf 1144031966183538774) (lf 131403384938639) (lf 131403384938639)) (node (lf 128107132035209) (lf 8264961099116549947444) (lf 128107132035209) (lf 128107132035209)) (node (lf 1117020816129425608) (lf 1130531061630828592) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 117110136348821) (lf 3252619) (lf 9002902903167637831702) (lf 117110136348821)) (node (lf 9002839869819446395028) (lf 1008911876090232848) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 48933972254741) (lf 9372062998708729348180) (lf 48933972254741) (lf 48933972254741)) (node (lf 136905641320629) (lf 138004279394392) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 1302685) (lf 963856087936163868) (lf 8707655927592038826022) (lf 1302685)) (node (lf 1548467) (lf 9150539909450900865052) (lf 1548467) (lf 1548467)) (node (lf 1810587) (lf 747682759824424974) (lf 1810587) (lf 1810587)) (node (lf 136905775456441) (lf 8560027915313891016712) (lf 136905775456441) (lf 136905775456441)))) (node (node (node (lf 2617319431) (lf 3260711) (lf 7674638245168773726220) (lf 2617319431)) (node (lf 59926672416805) (lf 1008906383028650038) (lf 1071965570348023878) (lf 59926672416805)) (node (lf 125908377215173) (lf 7822284272944942678060) (lf 125908377215173) (lf 125908377215173)) (node (lf 7852630117) (lf 882795697320525860) (lf 7852630117) (lf 7852630117))) (node (node (lf 96217938911371) (lf 3539285) (lf 9002839848374808018958) (lf 96217938911371)) (node (lf 3288702993) (lf 1116978477548142608) (lf 3288702993) (lf 3288702993)) (node (lf 14832771213) (lf 9371954894725486215220) (lf 14832771213) (lf 14832771213)) (node (lf 1941733) (lf 138001058037816) (lf 1941733) (lf 1941733))) (node (node (lf 14429708439) (lf 3473791) (lf 6789194542823244169252) (lf 14429708439)) (node (lf 93696104730988573316399126) (lf 6420178592157042720796) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1098999269653250196) (lf 1130494775062216712) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 113039213253971786519593014) (lf 1071986464089030764) (lf 113039213253971786519593014) (lf 113039213253971786519593014))) (node (node (lf 1466531) (lf 878301993499017246) (lf 1044926379995103270) (lf 1466531)) (node (lf 4362575925) (lf 9150359766565317345310) (lf 4362575925) (lf 4362575925)) (node (lf 6241820701) (lf 1044920335231418382) (lf 6241820701) (lf 6241820701)) (node (lf 140204310388927) (lf 7305703361494888349704) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 13355901063) (lf 3162419) (lf 6124985643284297842702) (lf 13355901063)) (node (lf 103915460010125) (lf 1008911880586788928) (lf 1108019656671527000) (lf 103915460010125)) (node (lf 1646665) (lf 9371909854331165917228) (lf 1646665) (lf 1646665)) (node (lf 9003074085041038983332) (lf 792724804284579878) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 44533509398541) (lf 3539291) (lf 9076861011850404134926) (lf 44533509398541)) (node (lf 12282405043) (lf 864785690750451728) (lf 12282405043) (lf 12282405043)) (node (lf 6376005647) (lf 9150593966940080570422) (lf 6376005647) (lf 6376005647)) (node (lf 16040960233) (lf 1130531062973005892) (lf 16040960233) (lf 16040960233))) (node (node (lf 1220745) (lf 105564055535632) (lf 9002839860469435924516) (lf 1220745)) (node (lf 9076653868811560468630) (lf 6715398554930970476572) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1108007568553951430) (lf 1130533257969762312) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 140204310323415) (lf 7305541231908302716936) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 30239724199943) (lf 878297596391964716) (lf 9002893910262034235440) (lf 30239724199943)) (node (lf 864795044384964764) (lf 7084369466302363254814) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 778271) (lf 882790749048438804) (lf 778271) (lf 778271)) (node (lf 3195139) (lf 7674728314962298044424) (lf 3195139) (lf 3195139)))))) (node (node (node (node (node (lf 155655) (lf 3318163) (lf 9002893888271801679880) (lf 155655)) (node (lf 127005875298439) (lf 900827139401121836) (lf 8707755012281399296048) (lf 127005875298439)) (node (lf 8523358271) (lf 7379562407478526738462) (lf 8523358271) (lf 8523358271)) (node (lf 17114587351) (lf 85222083985428) (lf 17114587351) (lf 17114587351))) (node (node (lf 1140924421) (lf 3359031) (lf 6493929531958414721038) (lf 1140924421)) (node (lf 8707655931444491223180) (lf 1116999922857476160) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 48933703852103) (lf 8264952088618760306734) (lf 48933703852103) (lf 48933703852103)) (node (lf 7047274535) (lf 1130511269750145062) (lf 7047274535) (lf 7047274535))) (node (node (lf 10035389090457605750792) (lf 3490145) (lf 7674584206371291693076) (lf 10035389090457605750792)) (node (lf 8929043885775664726162) (lf 1144008871808172048) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 12322920488879407054918) (lf 8265042170506912530496) (lf 12322920488879407054918) (lf 12322920488879407054918)) (node (lf 16040730801) (lf 1098986071620747332) (lf 16040730801) (lf 16040730801))) (node (node (lf 1269787) (lf 116561319460880) (lf 8560172045895129923620) (lf 1269787)) (node (lf 4362543159) (lf 9150368772665060474908) (lf 4362543159) (lf 4362543159)) (node (lf 9076798001593970114710) (lf 1107970729612066824) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9372063017957968232630) (lf 5534662808028219293704) (lf 9372063017957968232630) (lf 9372063017957968232630)))) (node (node (node (lf 1335443) (lf 3408145) (lf 1098953083654438920) (lf 1335443)) (node (lf 3825606693) (lf 1008901984982138926) (lf 8560181064089500958776) (lf 3825606693)) (node (lf 17114325151) (lf 9371909846634584522782) (lf 17114325151) (lf 17114325151)) (node (lf 942181) (lf 828747553654112278) (lf 942181) (lf 942181))) (node (node (lf 13624270987) (lf 3506497) (lf 8781388847497343172622) (lf 13624270987)) (node (lf 91277957943850287122137102) (lf 1008922871206674499) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 99135164195684672269221896) (lf 8265042160611307880494) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 15503777959) (lf 828759098861748272) (lf 15503777959) (lf 15503777959))) (node (node (lf 14295408787) (lf 3244399) (lf 9076545764274534137878) (lf 14295408787)) (node (lf 134702322573477) (lf 1144013269854748688) (lf 134702322573477) (lf 134702322573477)) (node (lf 5839167571) (lf 9371900862525073948744) (lf 5839167571) (lf 5839167571)) (node (lf 16577880275) (lf 114359611883600) (lf 16577880275) (lf 16577880275))) (node (node (lf 1302559) (lf 783712101566103580) (lf 8707908128071660404772) (lf 1302559)) (node (lf 16711622837) (lf 7822284264148849655836) (lf 16711622837) (lf 16711622837)) (node (lf 12691900407449987481672) (lf 1044920335097200652) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 8121131065) (lf 7305586267904576503816) (lf 8121131065) (lf 8121131065)))) (node (node (node (lf 13221568645) (lf 3522845) (lf 7674521151578461880332) (lf 13221568645)) (node (lf 11745468587) (lf 1008913530995081268) (lf 8560226106682844512324) (lf 11745468587)) (node (lf 1630403) (lf 8264952087519248678956) (lf 1630403) (lf 1630403)) (node (lf 1892515) (lf 1130537656955863062) (lf 1892515) (lf 1892515))) (node (node (lf 11611119757) (lf 3359055) (lf 7674638246268285353998) (lf 11611119757)) (node (lf 8781505959783715651726) (lf 1144037461594194016) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1044949476249747592) (lf 8265006135112823734324) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 15906726059) (lf 1098975076504469552) (lf 15906726059) (lf 15906726059))) (node (node (lf 47830836371463) (lf 3506553) (lf 9076897045045469675542) (lf 47830836371463)) (node (lf 34638441930775) (lf 1144024264971190288) (lf 34638441930775) (lf 34638441930775)) (node (lf 102762974726248130400632852) (lf 698134917183275016) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1117027414004498612) (lf 134150821412952) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 1581213) (lf 1116982328255512604) (lf 828753596807315494) (lf 1581213)) (node (lf 1564843) (lf 9150593952646429409308) (lf 1564843) (lf 1564843)) (node (lf 1728715) (lf 828747553117241358) (lf 1728715) (lf 1728715)) (node (lf 1121531563521933496) (lf 7231871349203642138632) (lf 1121531563521933496) (lf 1121531563521933496)))) (node (node (node (lf 2617434119) (lf 3506473) (lf 8707691942095406694412) (lf 2617434119)) (node (lf 90673421184014633310388236) (lf 1116999922186387510) (lf 9076861042636729712710) (lf 90673421184014633310388236)) (node (lf 15369543813) (lf 7822320301741961707564) (lf 15369543813) (lf 15369543813)) (node (lf 6778560549) (lf 1130517866685792292) (lf 6778560549) (lf 6778560549))) (node (node (lf 95668115988618) (lf 3539287) (lf 8560181040999756775438) (lf 95668115988618)) (node (lf 11879702701) (lf 819741997224149008) (lf 11879702701) (lf 11879702701)) (node (lf 1062970472298791108) (lf 8265006136212335362102) (lf 1062970472298791108) (lf 1062970472298791108)) (node (lf 7449927727) (lf 1071957876786708536) (lf 7449927727) (lf 7449927727))) (node (node (lf 118209782145171) (lf 89620801110032) (lf 8560081973902582349860) (lf 118209782145171)) (node (lf 135802102669463) (lf 7895918118056491204636) (lf 135802102669463) (lf 135802102669463)) (node (lf 65426915254295) (lf 882790748243132424) (lf 65426915254295) (lf 65426915254295)) (node (lf 140204444672243) (lf 1130538762238869612) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 99517413499013) (lf 963857187447529502) (lf 7305739412282139934768) (lf 99517413499013)) (node (lf 4094074909) (lf 7379481342685233922078) (lf 4094074909) (lf 4094074909)) (node (lf 14832803997) (lf 1098963530759962638) (lf 14832803997) (lf 14832803997)) (node (lf 9408965512754617893054) (lf 8781442887394336833544) (lf 9408965512754617893054) (lf 9408965512754617893054))))) (node (node (node (node (lf 1106053) (lf 3514795) (lf 8560181037701221892104) (lf 1106053)) (node (lf 1035927981061849222) (lf 1008913530458210348) (lf 936845485422542896) (lf 1035927981061849222)) (node (lf 4228243487) (lf 9150449838557864919070) (lf 4228243487) (lf 4228243487)) (node (lf 1843297) (lf 1062934734143586324) (lf 1843297) (lf 1843297))) (node (node (lf 13490004103) (lf 3211577) (lf 675618015336906766) (lf 13490004103)) (node (lf 1433647) (lf 954873077803057187) (lf 1433647) (lf 1433647)) (node (lf 48933166964745) (lf 7822239238048180518958) (lf 48933166964745) (lf 48933166964745)) (node (lf 7986798663) (lf 1130517866820010022) (lf 7986798663) (lf 7986798663))) (node (node (lf 10134659219) (lf 3195235) (lf 9002803822876323872788) (lf 10134659219)) (node (lf 29140480991253) (lf 900815587817930768) (lf 29140480991253) (lf 29140480991253)) (node (lf 12322920488879004368910) (lf 8265096213702441074752) (lf 12322920488879004368910) (lf 12322920488879004368910)) (node (lf 15638077617) (lf 936857584546742342) (lf 15638077617) (lf 15638077617))) (node (node (lf 1286299) (lf 123156241842192) (lf 8707755005684329529380) (lf 1286299)) (node (lf 66524816023605) (lf 7822230220953321111580) (lf 66524816023605) (lf 66524816023605)) (node (lf 53332287348809) (lf 1130484879725854732) (lf 53332287348809) (lf 53332287348809)) (node (lf 2039929) (lf 6789041405042750504968) (lf 2039929) (lf 2039929)))) (node (node (node (lf 872488965) (lf 3178773) (lf 9076842994153359736840) (lf 872488965)) (node (lf 7046897701) (lf 1116988373153112110) (lf 9002947957855609290808) (lf 7046897701)) (node (lf 11806208975238779568176) (lf 6641611587432091074604) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 843811) (lf 891797948437413910) (lf 843811) (lf 843811))) (node (node (lf 24740152582155) (lf 3195205) (lf 6789149494732342476814) (lf 24740152582155)) (node (lf 131403519221927) (lf 1117009268907638868) (lf 131403519221927) (lf 131403519221927)) (node (lf 110514274869385) (lf 8265105211006091182126) (lf 110514274869385) (lf 110514274869385)) (node (lf 8121032777) (lf 891809493645049904) (lf 8121032777) (lf 8121032777))) (node (node (lf 12147990677) (lf 3482023) (lf 792716003695263766) (lf 12147990677)) (node (lf 134702591025301) (lf 963870381587218448) (lf 134702591025301) (lf 134702591025301)) (node (lf 16309215443) (lf 9150593976835685220424) (lf 16309215443) (lf 16309215443)) (node (lf 8121131123) (lf 1062963871671484496) (lf 8121131123) (lf 8121131123))) (node (node (lf 10551960982613777399830) (lf 864780749122306076) (lf 9076897052742051069988) (lf 10551960982613777399830)) (node (lf 499763) (lf 9371810766343270563868) (lf 499763) (lf 499763)) (node (lf 680011) (lf 1130537656284774412) (lf 680011) (lf 680011)) (node (lf 8121032793) (lf 9076473698983914684424) (lf 8121032793) (lf 8121032793)))) (node (node (node (lf 11074183301) (lf 3473695) (lf 7305649320498383061004) (lf 11074183301)) (node (lf 15772016811) (lf 864791194952532022) (lf 9076861041537218084932) (lf 15772016811)) (node (lf 11953940565910847266882) (lf 7379517379178834346028) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 1990819) (lf 747687708499165220) (lf 1990819) (lf 1990819))) (node (node (lf 25840603766799) (lf 3490127) (lf 9002803819577788989454) (lf 25840603766799)) (node (lf 3288719405) (lf 1144050653250650179) (lf 3288719405) (lf 3288719405)) (node (lf 1663115) (lf 8265042163909842763828) (lf 1663115) (lf 1663115)) (node (lf 1941613) (lf 882806692436803640) (lf 1941613) (lf 1941613))) (node (node (lf 10256777044238822162438) (lf 3391869) (lf 7305658340891777351716) (lf 10256777044238822162438)) (node (lf 30239992635415) (lf 1008923970718318608) (lf 30239992635415) (lf 30239992635415)) (node (lf 134705007206597) (lf 698139315229851656) (lf 134705007206597) (lf 134705007206597)) (node (lf 1117027413064843444) (lf 1130533264412213352) (lf 1117027413064843444) (lf 1117027413064843444))) (node (node (lf 303139) (lf 774708756708950046) (lf 9002839861568947552294) (lf 303139)) (node (lf 1466523) (lf 6641602572536254922782) (lf 1466523) (lf 1466523)) (node (lf 1663131) (lf 891790796242771982) (lf 1663131) (lf 1663131)) (node (lf 2056435) (lf 8560036922513145774088) (lf 2056435) (lf 2056435)))) (node (node (node (lf 10134560903) (lf 3506477) (lf 891789697939456012) (lf 10134560903)) (node (lf 97318390292621) (lf 900825483422752832) (lf 1098992666073038928) (lf 97318390292621)) (node (lf 98531217821732469624815622) (lf 9371846803936382615596) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15638241445) (lf 1062939682415673380) (lf 15638241445) (lf 15638241445))) (node (node (lf 26939175854093) (lf 3293529) (lf 9002947934765865107470) (lf 26939175854093)) (node (lf 1466419) (lf 963857187447488528) (lf 1466419) (lf 1466419)) (node (lf 1062970471896088716) (lf 8265042165009354391606) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 16040943791) (lf 891820488761327684) (lf 16040943791) (lf 16040943791))) (node (node (lf 7896026205551422750854) (lf 95662008287248) (lf 9076590807967389319204) (lf 7896026205551422750854)) (node (lf 135802505322663) (lf 6420241642551826022428) (lf 135802505322663) (lf 135802505322663)) (node (lf 103367511432038939215151126) (lf 936833943771676680) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 140204444672215) (lf 1130538762373087342) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 1026915284114751620) (lf 1008893184392585246) (lf 8707691961886615994416) (lf 1026915284114751620)) (node (lf 499741) (lf 9150368773764572102686) (lf 499741) (lf 499741)) (node (lf 794719) (lf 738675560972320788) (lf 794719) (lf 794719)) (node (lf 8523620417) (lf 7305739390291907379208) (lf 8523620417) (lf 8523620417))))) (node (node (node (node (lf 1597573) (lf 3227913) (lf 9076689871766028861448) (lf 1597573)) (node (lf 2617548809) (lf 810743601377476654) (lf 1062946276331159600) (lf 2617548809)) (node (lf 12953575599) (lf 9150485867354883948574) (lf 12953575599) (lf 12953575599)) (node (lf 6510321753) (lf 1098963531162615828) (lf 6510321753) (lf 6510321753))) (node (node (lf 2885787659) (lf 3440955) (lf 6493992582353198022670) (lf 2885787659)) (node (lf 61026184060943) (lf 1008916280780783688) (lf 61026184060943) (lf 61026184060943)) (node (lf 44535120437257) (lf 9371765740242601426990) (lf 44535120437257) (lf 44535120437257)) (node (lf 16577798375) (lf 1130531060959739942) (lf 16577798375) (lf 16577798375))) (node (node (lf 29139004465157) (lf 3178857) (lf 6125057705276382412822) (lf 29139004465157)) (node (lf 64325255864341) (lf 1116988373152940048) (lf 64325255864341) (lf 64325255864341)) (node (lf 6510223377) (lf 9150548936441364922432) (lf 6510223377) (lf 6510223377)) (node (lf 130857723101360) (lf 1044943975603830854) (lf 130857723101360) (lf 130857723101360))) (node (node (lf 1286173) (lf 136347495456784) (lf 8560226089090658467876) (lf 1286173)) (node (lf 106115288719541) (lf 9371756723147742019612) (lf 106115288719541) (lf 106115288719541)) (node (lf 66526963769429) (lf 792718755963994124) (lf 66526963769429) (lf 66526963769429)) (node (lf 8121147497) (lf 639585919782993928) (lf 8121147497) (lf 8121147497)))) (node (node (node (lf 1409392645) (lf 3162391) (lf 6493893502061884063756) (lf 1409392645)) (node (lf 7046832137) (lf 1144021519413788718) (lf 9003056044246666379320) (lf 7046832137)) (node (lf 12953559217) (lf 7895990184446622285868) (lf 12953559217) (lf 12953559217)) (node (lf 1892581) (lf 137998776336406) (lf 1892581) (lf 1892581))) (node (node (lf 9887652990688889487364) (lf 3342661) (lf 747675609374965774) (lf 9887652990688889487364)) (node (lf 131403384971431) (lf 1117010366271782998) (lf 131403384971431) (lf 131403384971431)) (node (lf 128107132035269) (lf 9371954891426951331886) (lf 128107132035269) (lf 128107132035269)) (node (lf 16712016101) (lf 96767425839152) (lf 16712016101) (lf 16712016101))) (node (node (lf 14295670933) (lf 3162487) (lf 8560117995003019984918) (lf 14295670933)) (node (lf 6936804533563976614036) (lf 900825483422728208) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 48933972369429) (lf 9150548947436481200212) (lf 48933972369429) (lf 48933972369429)) (node (lf 7852433461) (lf 1107999867945271376) (lf 7852433461) (lf 7852433461))) (node (node (lf 12819095703) (lf 900827138327379996) (lf 7674638259462424887334) (lf 12819095703)) (node (lf 417835) (lf 9150485866255372320796) (lf 417835) (lf 417835)) (node (lf 1810643) (lf 738668406630473742) (lf 1810643) (lf 1810643)) (node (lf 113643491687329514818043960) (lf 7305649318299359805448) (lf 113643491687329514818043960) (lf 113643491687329514818043960)))) (node (node (node (lf 1105927) (lf 3309861) (lf 6494001588452941152268) (lf 1105927)) (node (lf 59926403964965) (lf 963870386754863158) (lf 9002947965552190685254) (lf 59926403964965)) (node (lf 11953940565910645915652) (lf 9150404810258172526636) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7852597349) (lf 828752495148040219) (lf 7852597349) (lf 7852597349))) (node (node (lf 2080497675) (lf 3391829) (lf 828740402667782158) (lf 2080497675)) (node (lf 3288719377) (lf 819740897712504848) (lf 3288719377) (lf 3288719377)) (node (lf 13624713357) (lf 8265105214304626065460) (lf 13624713357) (lf 13624713357)) (node (lf 1941739) (lf 936849887965347896) (lf 1941739) (lf 1941739))) (node (node (lf 14429642899) (lf 3539325) (lf 8707610890496253411364) (lf 14429642899)) (node (lf 93696104730989123407855638) (lf 1144037459110920208) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1098999269653364884) (lf 738675560167014408) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 66528440148023) (lf 1130537662458789992) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 1351843) (lf 878297595452440606) (lf 891803991590617126) (lf 1351843)) (node (lf 2056347) (lf 7822194193255813709854) (lf 2056347) (lf 2056347)) (node (lf 794717) (lf 1130517865209397262) (lf 794717) (lf 794717)) (node (lf 2089087) (lf 9076545756577952743432) (lf 2089087) (lf 2089087)))) (node (node (node (lf 11208351879) (lf 3457327) (lf 1062926485121859596) (lf 11208351879)) (node (lf 130304007577765) (lf 963875879145463872) (lf 9076861048134287851600) (lf 130304007577765)) (node (lf 1035937878814244998) (lf 9371900847131911159852) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16443547845) (lf 1098968479434702884) (lf 16443547845) (lf 16443547845))) (node (node (lf 44533509398543) (lf 3440987) (lf 1098956382189322254) (lf 44533509398543)) (node (lf 3691405331) (lf 783720896249823248) (lf 3691405331) (lf 3691405331)) (node (lf 5436432399) (lf 9150539923744552026166) (lf 5436432399) (lf 5436432399)) (node (lf 140203773485231) (lf 107762542116932) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1237129) (lf 100066497314832) (lf 828752497295687716) (lf 1237129)) (node (lf 9076653869361651925142) (lf 9150359765465805717532) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 135804653068487) (lf 1044920334828765192) (lf 135804653068487) (lf 135804653068487)) (node (lf 136905775308983) (lf 6124949611188743929864) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 3691372583) (lf 1144003926154002462) (lf 7674728336952530599984) (lf 3691372583)) (node (lf 12685058221) (lf 8264952079822667284510) (lf 12685058221) (lf 12685058221)) (node (lf 8523604055) (lf 1130500273425743892) (lf 8523604055) (lf 8523604055)) (node (lf 1729451534196670528) (lf 8707691939896383438856) (lf 1729451534196670528) (lf 1729451534196670528))))) (node (node (node (node (lf 1597575) (lf 3195149) (lf 9076734907762302648328) (lf 1597575)) (node (lf 7046832167) (lf 900827139535339566) (lf 9076861030542101807152) (lf 7046832167)) (node (lf 12819292319) (lf 9150539910550412492830) (lf 12819292319) (lf 12819292319)) (node (lf 15101305041) (lf 747682760361295894) (lf 15101305041) (lf 15101305041))) (node (node (lf 9597722763) (lf 3375425) (lf 7674584203072756809742) (lf 9597722763)) (node (lf 91276186993368266130636814) (lf 963886874261880867) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 57730333810761) (lf 8265006131814288850990) (lf 57730333810761) (lf 57730333810761)) (node (lf 16040911047) (lf 1130534359494672422) (lf 16040911047) (lf 16040911047))) (node (node (lf 10182981046450943836164) (lf 3244397) (lf 7674584207470803320854) (lf 10182981046450943836164)) (node (lf 93091568025198314593337364) (lf 900818886352863248) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1712329) (lf 9372062987713613070400) (lf 1712329) (lf 1712329)) (node (lf 7986913395) (lf 1130534361642156102) (lf 7986913395) (lf 7986913395))) (node (node (lf 10478164998020038606860) (lf 734173611149213724) (lf 9076734923155465437220) (lf 10478164998020038606860)) (node (lf 136902151184567) (lf 8264961085922410414108) (lf 136902151184567) (lf 136902151184567)) (node (lf 12691792317210438565960) (lf 891797947766325260) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 66528440295481) (lf 6493920521460625080328) (lf 66528440295481) (lf 66528440295481)))) (node (node (node (lf 4630814725) (lf 3391773) (lf 7674485122781442850828) (lf 4630814725)) (node (lf 10920940896786848202760) (lf 954862087988478004) (lf 8560181070686570725444) (lf 10920940896786848202760)) (node (lf 581699) (lf 7084360466799689891884) (lf 581699) (lf 581699)) (node (lf 1876131) (lf 1130533258909286422) (lf 1876131) (lf 1876131))) (node (node (lf 11610988683) (lf 3293511) (lf 9076545759876487626766) (lf 11610988683)) (node (lf 131404458745999) (lf 1117015863829921888) (lf 131404458745999) (lf 131404458745999)) (node (lf 1044949476249747652) (lf 9150404814656219037748) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 1925227) (lf 1062946279485440048) (lf 1925227) (lf 1925227))) (node (node (lf 7822230220957683957892) (lf 3277175) (lf 936831191771381782) (lf 7822230220957683957892)) (node (lf 9002857884217955877012) (lf 1116998268757737488) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 64327403610133) (lf 9150593984532266614870) (lf 64327403610133) (lf 64327403610133)) (node (lf 136905641205973) (lf 129752774836312) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 12953313437) (lf 1008892084880695324) (lf 9002803832771928522790) (lf 12953313437)) (node (lf 1548459) (lf 9371900838335818137628) (lf 1548459) (lf 1548459)) (node (lf 1827027) (lf 1130494775464869902) (lf 1827027) (lf 1827027)) (node (lf 136905641238713) (lf 8707601867903835865096) (lf 136905641238713) (lf 136905641238713)))) (node (node (node (lf 4764803079) (lf 3309863) (lf 792710506137124876) (lf 4764803079)) (node (lf 59926672416781) (lf 1008906378532118582) (lf 1098987168514900038) (lf 59926672416781)) (node (lf 117111478853765) (lf 7896071249239915102252) (lf 117111478853765) (lf 117111478853765)) (node (lf 7315693637) (lf 891802890870751259) (lf 7315693637) (lf 7315693637))) (node (node (lf 96217938911367) (lf 3359063) (lf 9076626824669780443150) (lf 96217938911367)) (node (lf 35737416605713) (lf 1144000075715018768) (lf 35737416605713) (lf 35737416605713)) (node (lf 15906513037) (lf 9372062981116543303732) (lf 15906513037) (lf 15906513037)) (node (lf 15906676909) (lf 1044936279022436408) (lf 15906676909) (lf 15906676909))) (node (node (lf 12282159239) (lf 3506559) (lf 7231916400593078714404) (lf 12282159239)) (node (lf 101717107957927) (lf 6641539521041959993372) (lf 101717107957927) (lf 101717107957927)) (node (lf 1761367) (lf 792718755695558664) (lf 1761367) (lf 1761367)) (node (lf 113039213253971786519461942) (lf 1130534364192292972) (lf 113039213253971786519461942) (lf 113039213253971786519461942))) (node (node (lf 1351717) (lf 864780749256523806) (lf 8707908129171172032550) (lf 1351717)) (node (lf 4362575917) (lf 9371720695450234617886) (lf 4362575917) (lf 4362575917)) (node (lf 761885) (lf 1130531059349127182) (lf 761885) (lf 761885)) (node (lf 1148555360443678942) (lf 7674638242969750470664) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 13356032135) (lf 3375413) (lf 6493920524759159963662) (lf 13356032135)) (node (lf 130303739076749) (lf 1008911876090257472) (lf 9076861061328427384936) (lf 130303739076749)) (node (lf 44535120453701) (lf 9150593961442522431532) (lf 44535120453701) (lf 44535120453701)) (node (lf 1892455) (lf 1130500274633703462) (lf 1892455) (lf 1892455))) (node (node (lf 44533509398537) (lf 3318163) (lf 6125057704176870785044) (lf 44533509398537)) (node (lf 12148170899) (lf 954857684640038928) (lf 12148170899) (lf 12148170899)) (node (lf 7449747471) (lf 9371954895824997842998) (lf 7449747471) (lf 7449747471)) (node (lf 16040960209) (lf 1062957274601717828) (lf 16040960209) (lf 16040960209))) (node (node (lf 1515669) (lf 105557613084688) (lf 9076626836764408348708) (lf 1515669)) (node (lf 1515577) (lf 7084333436405832597532) (lf 1515577) (lf 1515577)) (node (lf 999917328870719638) (lf 1071941932593037320) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 140204310323383) (lf 7674476113383164837896) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 88859811120685952352403462) (lf 810742501865848876) (lf 9076680886557006659632) (lf 88859811120685952352403462)) (node (lf 1564735) (lf 7896026205547059920926) (lf 1564735) (lf 1564735)) (node (lf 8523603999) (lf 1130511268542185492) (lf 8523603999) (lf 8523603999)) (node (lf 3219847) (lf 882780299661443080) (lf 3219847) (lf 3219847)))))) (node (node (node (node (node (lf 286739) (lf 3326211) (lf 9076680864566774104072) (lf 286739)) (node (lf 819750800901554310) (lf 963864884028997667) (lf 8781541988576371720240) (lf 819750800901554310)) (node (lf 4228309039) (lf 7822284265248361283614) (lf 4228309039) (lf 4228309039)) (node (lf 14967038111) (lf 137998642118676) (lf 14967038111) (lf 14967038111))) (node (node (lf 40133315338245) (lf 3408183) (lf 6789077437138304417806) (lf 40133315338245)) (node (lf 8707709976289488486540) (lf 1144019869408149568) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 57729796874311) (lf 9150395804158429397038) (lf 57729796874311) (lf 57729796874311)) (node (lf 7986864231) (lf 891803996086911014) (lf 7986864231) (lf 7986864231))) (node (node (lf 10035389090457605734408) (lf 3514795) (lf 8560027921910960783380) (lf 10035389090457605734408)) (node (lf 1482805) (lf 810743593928343568) (lf 1482805) (lf 1482805)) (node (lf 12322848423588385046542) (lf 9150485886046581620800) (lf 12322848423588385046542) (lf 12322848423588385046542)) (node (lf 15906709713) (lf 1130537660042870852) (lf 15906709713) (lf 15906709713))) (node (node (lf 237595) (lf 117658683621392) (lf 7674737337554715590692) (lf 237595)) (node (lf 66524816023607) (lf 9371729701549977747484) (lf 66524816023607) (lf 66524816023607)) (node (lf 53332287348821) (lf 1130538755527983112) (lf 53332287348821) (lf 53332287348821)) (node (lf 9150697582724241866934) (lf 6051171642093026263048) (lf 9150697582724241866934) (lf 9150697582724241866934)))) (node (node (node (lf 1597587) (lf 3457297) (lf 1107960283043397640) (lf 1597587)) (node (lf 3288637449) (lf 1008901980485607470) (lf 9076689898154307928120) (lf 3288637449)) (node (lf 9371810785588483047582) (lf 9150593953745941037086) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 827459) (lf 1130504671606538262) (lf 827459) (lf 827459))) (node (node (lf 7453250302387237781643) (lf 3522881) (lf 9002749776382260445198) (lf 7453250302387237781643)) (node (lf 97318524510375) (lf 1008922877850550356) (lf 97318524510375) (lf 97318524510375)) (node (lf 99135754527527676485877768) (lf 9371846805035894243374) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 9076870068535266164902) (lf 1130504673351368752) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 117108525670547) (lf 3285391) (lf 6789194535126662774806) (lf 117108525670547)) (node (lf 103916265447589) (lf 864791188308672528) (lf 103916265447589) (lf 103916265447589)) (node (lf 14430150867) (lf 8265105225299742343240) (lf 14430150867) (lf 14430150867)) (node (lf 16577880243) (lf 138002668650576) (lf 16577880243) (lf 16577880243))) (node (node (lf 34636696838159) (lf 878297595318222876) (lf 9003056033251550101540) (lf 34636696838159)) (node (lf 16711688377) (lf 7896071240443822080028) (lf 16711688377) (lf 16711688377)) (node (lf 761939) (lf 1062934733606715404) (lf 761939) (lf 761939)) (node (lf 66528306077785) (lf 7674521149379438624776) (lf 66528306077785) (lf 66528306077785)))) (node (node (node (lf 10000375941) (lf 3359007) (lf 6125057699778824273932) (lf 10000375941)) (node (lf 11611234443) (lf 1116991674574110772) (lf 9002947964452679057476) (lf 11611234443)) (node (lf 1663171) (lf 9150395803058917769260) (lf 1663171) (lf 1663171)) (node (lf 1990891) (lf 1107970730551590934) (lf 1990891) (lf 1990891))) (node (node (lf 774704907278172292) (lf 3408207) (lf 792711605648752654) (lf 774704907278172292)) (node (lf 8781505959783715618958) (lf 1144037459110920259) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1044949476249731208) (lf 9150449850652492824628) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 16040943819) (lf 1130537658700693552) (lf 16040943819) (lf 16040943819))) (node (node (lf 47832447049751) (lf 3187075) (lf 6494001601647080685604) (lf 47832447049751)) (node (lf 31339772698647) (lf 1008922871206674448) (lf 31339772698647) (lf 31339772698647)) (node (lf 102762974726246480931749908) (lf 1130480481410842632) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1117027414004367540) (lf 138005084799064) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 1843357) (lf 1116978477548462108) (lf 8560118003799113007142) (lf 1843357)) (node (lf 1564827) (lf 9371954881531346681884) (lf 1564827) (lf 1564827)) (node (lf 2056403) (lf 1130504671069667342) (lf 2056403) (lf 2056403)) (node (lf 136905708339384) (lf 7305658325498614562824) (lf 136905708339384) (lf 136905708339384)))) (node (node (node (lf 4764917767) (lf 3375405) (lf 9002839847275296391180) (lf 4764917767)) (node (lf 90673421238059478307651596) (lf 1144014371850010678) (lf 9076897071433748742214) (lf 90673421238059478307651596)) (node (lf 8412670170696942895236) (lf 7896107278036934131756) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15906709733) (lf 90170356072484) (lf 15906709733) (lf 15906709733))) (node (node (lf 95668115988614) (lf 3178841) (lf 9076689875064563744782) (lf 95668115988614)) (node (lf 12953460911) (lf 864777994168942608) (lf 12953460911) (lf 12953460911)) (node (lf 990906280788394124) (lf 9150449851752004452406) (lf 990906280788394124) (lf 990906280788394124)) (node (lf 8523735087) (lf 1130534360702631992) (lf 8523735087) (lf 8523735087))) (node (node (lf 100615985488007) (lf 86865915133968) (lf 8707655926492527198244) (lf 100615985488007)) (node (lf 100617327796375) (lf 8264852999531353325596) (lf 100617327796375) (lf 100617327796375)) (node (lf 65426780905495) (lf 1130511267736879112) (lf 65426780905495) (lf 65426780905495)) (node (lf 136905775538391) (lf 1099009161364930670) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 125906229502117) (lf 963857187447791646) (lf 7674674293757002055728) (lf 125906229502117)) (node (lf 499765) (lf 7822203200455068467230) (lf 499765) (lf 499765)) (node (lf 1810589) (lf 1130537656418992142) (lf 1810589) (lf 1810589)) (node (lf 1040505) (lf 9002803816279254106120) (lf 1040505) (lf 1040505))))) (node (node (node (node (lf 1138821) (lf 3547567) (lf 8707754990291166740488) (lf 1138821)) (node (lf 8486322024707295297670) (lf 1116987276527599660) (lf 8560226095687728234544) (lf 8486322024707295297670)) (node (lf 8523341871) (lf 9371810767442782191646) (lf 8523341871) (lf 8523341871)) (node (lf 53332690018385) (lf 1130533258775068692) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 13490004101) (lf 3277113) (lf 8559964868217642598414) (lf 13490004101)) (node (lf 26941189349415) (lf 963880277192015907) (lf 26941189349415) (lf 26941189349415)) (node (lf 57729259986953) (lf 7896026214343152943150) (lf 57729259986953) (lf 57729259986953)) (node (lf 7986798631) (lf 91269867700262) (lf 7986798631) (lf 7986798631))) (node (node (lf 7748434236364146507923) (lf 3228003) (lf 7674728321559367811092) (lf 7748434236364146507923)) (node (lf 64324987412517) (lf 954858784151683088) (lf 64324987412517) (lf 64324987412517)) (node (lf 1712209) (lf 9150539929242110165056) (lf 1712209) (lf 1712209)) (node (lf 130857723298000) (lf 1130517868967493702) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 1302683) (lf 123151745310736) (lf 8781541981979301953572) (lf 1302683)) (node (lf 8120639541) (lf 7896017197248293535772) (lf 8120639541) (lf 8120639541)) (node (lf 66526963769431) (lf 738675560435449868) (lf 66526963769431) (lf 66526963769431)) (node (lf 8121147509) (lf 7231763262812585050120) (lf 8121147509) (lf 8121147509)))) (node (node (node (lf 1409359877) (lf 3195157) (lf 9076861008551869251592) (lf 1409359877)) (node (lf 7046733833) (lf 1116999921649516590) (lf 1044936275599753272) (lf 7046733833)) (node (lf 12953575609) (lf 6715398563727063498796) (lf 12953575609) (lf 12953575609)) (node (lf 942187) (lf 1130512368188047382) (lf 942187) (lf 942187))) (node (node (lf 24740957888523) (lf 3227973) (lf 7231871352502177021966) (lf 24740957888523)) (node (lf 131404458762415) (lf 1144030862041055299) (lf 131404458762415) (lf 131404458762415)) (node (lf 128107132035271) (lf 9150548926545760272430) (lf 128107132035271) (lf 128107132035271)) (node (lf 13282196222757368004680) (lf 1130512369932877872) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 14295474325) (lf 3195253) (lf 9076590800270807924758) (lf 14295474325)) (node (lf 134702859460773) (lf 1008906378532012048) (lf 134702859460773) (lf 134702859460773)) (node (lf 14430134419) (lf 9371954905720602493000) (lf 14430134419) (lf 14430134419)) (node (lf 8121131093) (lf 1071971070926241872) (lf 8121131093) (lf 8121131093))) (node (node (lf 10551960982613777399822) (lf 864776894858919964) (lf 6789194543922755797030) (lf 10551960982613777399822)) (node (lf 499755) (lf 7822320292945868685340) (lf 499755) (lf 499755)) (node (lf 614427) (lf 1107970729880502284) (lf 614427) (lf 614427)) (node (lf 8121032761) (lf 6125057697579801018376) (lf 8121032761) (lf 8121032761)))) (node (node (node (lf 13221666949) (lf 3490079) (lf 7674584201973245181964) (lf 13221666949)) (node (lf 8633859947400709554314) (lf 864791188510081078) (lf 936857580050448454) (lf 8633859947400709554314)) (node (lf 11953868501719538221060) (lf 7822239236948668891180) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 8929278100447367282850) (lf 1130494776941264932) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 2080514063) (lf 3539279) (lf 7231952417295469838350) (lf 2080514063)) (node (lf 35737416622125) (lf 1144050657881211000) (lf 35737416622125) (lf 35737416622125)) (node (lf 14027415749) (lf 9371846808334429126708) (lf 14027415749) (lf 14027415749)) (node (lf 7315742765) (lf 1130511270958104632) (lf 7315742765) (lf 7315742765))) (node (node (lf 10256777044239291965446) (lf 3416479) (lf 7674593222366639472676) (lf 10256777044239291965446)) (node (lf 65424633159703) (lf 1117010363385823248) (lf 65424633159703) (lf 65424633159703)) (node (lf 134704470204565) (lf 1130484879457419272) (lf 134704470204565) (lf 134704470204565)) (node (lf 2023543) (lf 1071984265065775208) (lf 2023543) (lf 2023543))) (node (node (lf 319523) (lf 774706001822973982) (lf 9076626837863919976486) (lf 319523)) (node (lf 2056371) (lf 6715389548831227346974) (lf 2056371) (lf 2056371)) (node (lf 9224371956932425629850) (lf 891797947900542990) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 2056427) (lf 8707610875103090622472) (lf 2056427) (lf 2056427)))) (node (node (node (lf 11208302727) (lf 3359023) (lf 8707754992490189996044) (lf 11208302727)) (node (lf 95119232770189) (lf 900827140743299136) (lf 1107999865461997648) (lf 95119232770189)) (node (lf 118210990497927) (lf 7896161321232462676012) (lf 118210990497927) (lf 118210990497927)) (node (lf 16443613413) (lf 1130533259848810532) (lf 16443613413) (lf 16443613413))) (node (node (lf 44531361898509) (lf 3342681) (lf 9076734911060837531662) (lf 44531361898509)) (node (lf 3691421747) (lf 1008893184392282128) (lf 3691421747) (lf 3691421747)) (node (lf 1062970472298741900) (lf 9150485880549023481910) (lf 1062970472298741900) (lf 1062970472298741900)) (node (lf 17114718439) (lf 1130512371275055172) (lf 17114718439) (lf 17114718439))) (node (node (lf 1237141) (lf 107214061027344) (lf 7231952429390097743908) (lf 1237141)) (node (lf 135801968320663) (lf 7084324429206577840156) (lf 135801968320663) (lf 135801968320663)) (node (lf 103367511432038939215052822) (lf 1130517864806744072) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 140204444672183) (lf 1130538762775740532) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 1026919682161262724) (lf 1008913529518686238) (lf 9002839867066505691184) (lf 1026919682161262724)) (node (lf 12953559221) (lf 9371729702649489375262) (lf 12953559221) (lf 12953559221)) (node (lf 8523620447) (lf 747682760227078164) (lf 8523620447) (lf 8523620447)) (node (lf 991329) (lf 7674674271766769500168) (lf 991329) (lf 991329))))) (node (node (node (node (lf 1138823) (lf 3260681) (lf 936823495189987336) (lf 1138823)) (node (lf 7046750245) (lf 819750800632234030) (lf 1098975073886994480) (lf 7046750245)) (node (lf 12953575583) (lf 9371846796239801221150) (lf 12953575583) (lf 12953575583)) (node (lf 6510288977) (lf 1130537656821645332) (lf 6510288977) (lf 6510288977))) (node (node (lf 5033271307) (lf 3473723) (lf 6789140487533087719438) (lf 5033271307)) (node (lf 25841409253391) (lf 1117002666804314179) (lf 25841409253391) (lf 25841409253391)) (node (lf 57730333745221) (lf 7379562416274619760686) (lf 57730333745221) (lf 57730333745221)) (node (lf 15638257863) (lf 1062940781927301158) (lf 15638257863) (lf 15638257863))) (node (node (lf 46731190509573) (lf 3211625) (lf 6493992586751244533782) (lf 46731190509573)) (node (lf 64324987297813) (lf 1144009971319816208) (lf 64324987297813) (lf 64324987297813)) (node (lf 53331750363153) (lf 9371909865326282195008) (lf 53331750363153) (lf 53331750363153)) (node (lf 130857454665904) (lf 1130531063107223622) (lf 130857454665904) (lf 130857454665904))) (node (node (lf 33537050976269) (lf 136352529055760) (lf 8707800041680603316260) (lf 33537050976269)) (node (lf 12416639157) (lf 7084369465202851627036) (lf 12416639157) (lf 12416639157)) (node (lf 66526426865737) (lf 1130500272888872972) (lf 66526426865737) (lf 66526426865737)) (node (lf 8121147481) (lf 8559928836122088685576) (lf 8121147481) (lf 8121147481)))) (node (node (node (lf 2483134469) (lf 3277079) (lf 6789041407241773760524) (lf 2483134469)) (node (lf 7046897673) (lf 819754099167117364) (lf 9076861034940148318264) (lf 7046897673)) (node (lf 12953526449) (lf 8264925065921484406828) (lf 12953526449) (lf 12953526449)) (node (lf 1925349) (lf 1044920335768289302) (lf 1925349) (lf 1925349))) (node (node (lf 9887652997286160605188) (lf 3162439) (lf 8560036925811680657422) (lf 9887652997286160605188)) (node (lf 105015105872015) (lf 1117010363385823299) (lf 105015105872015) (lf 105015105872015)) (node (lf 114912455598217) (lf 9372062977818008420398) (lf 114912455598217) (lf 114912455598217)) (node (lf 15638241481) (lf 138000521166896) (lf 15638241481) (lf 15638241481))) (node (node (lf 99516339626117) (lf 3211639) (lf 9076626829067826954262) (lf 99516339626117)) (node (lf 9002857885867424759972) (lf 954868679756480528) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 46734814781461) (lf 9150593983432754987092) (lf 46734814781461) (lf 46734814781461)) (node (lf 112434528969722038816768052) (lf 1130538760359821392) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 12819095695) (lf 954848888547205148) (lf 792724799788285990) (lf 12819095695)) (node (lf 11584834534455200006170) (lf 9371846795140289593372) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 1810635) (lf 738675560569667598) (lf 1810635) (lf 1810635)) (node (lf 136905775554793) (lf 7674584199774221926408) (lf 136905775554793) (lf 136905775554793)))) (node (node (node (lf 1006706695) (lf 3162407) (lf 6789194529629104635916) (lf 1006706695)) (node (lf 59926403964941) (lf 963870381587324982) (lf 9076734941847163109446) (lf 59926403964941)) (node (lf 14295834821) (lf 9371765739143089799212) (lf 14295834821) (lf 14295834821)) (node (lf 7047258181) (lf 828752501791981604) (lf 7047258181) (lf 7047258181))) (node (node (lf 3154370575) (lf 3424597) (lf 8560117990604973473806) (lf 3154370575)) (node (lf 35737416622097) (lf 864776894657298448) (lf 35737416622097) (lf 35737416622097)) (node (lf 15906513093) (lf 9150548929844295155764) (lf 15906513093) (lf 15906513093)) (node (lf 15906726061) (lf 1130517868027969592) (lf 15906726061) (lf 15906726061))) (node (node (lf 10671546503) (lf 3359103) (lf 9002758795676143108132) (lf 10671546503)) (node (lf 93696104703966975552176150) (lf 1144050653250650128) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1098995421161226388) (lf 1130493675550572552) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 69826975031351) (lf 1108013062084804712) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1368227) (lf 810737553727979550) (lf 936839987864404006) (lf 1368227)) (node (lf 9224227824150015983770) (lf 7895981169550786134046) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 6510321693) (lf 85221681332238) (lf 6510321693) (lf 6510321693)) (node (lf 8523800687) (lf 6789194527430081380360) (lf 8523800687) (lf 8523800687)))) (node (node (node (lf 13355835527) (lf 3506479) (lf 9076861010750892507148) (lf 13355835527)) (node (lf 103915728511117) (lf 963877535526600768) (lf 1071984262045827160) (lf 103915728511117)) (node (lf 8486466154191170060422) (lf 8265105209906579554348) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16443547813) (lf 1107975678689460260) (lf 16443547813) (lf 16443547813))) (node (node (lf 26939175837705) (lf 3473755) (lf 1107963581578280974) (lf 26939175837705)) (node (lf 7717969971) (lf 810742494416699408) (lf 7717969971) (lf 7717969971)) (node (lf 7449747527) (lf 8265105215404137693238) (lf 7449747527) (lf 7449747527)) (node (lf 140203773452463) (lf 138001863344196) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1515671) (lf 100060054863888) (lf 8560118002699601379364) (lf 1515671)) (node (lf 9076626847213796245654) (lf 9371720694350722990108) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 135804653068439) (lf 1130531058946473992) (lf 135804653068439) (lf 135804653068439)) (node (lf 140204310421719) (lf 6493884492663606050824) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 3154436103) (lf 1144001175226966046) (lf 882802289893998640) (lf 3154436103)) (node (lf 12685058205) (lf 9150395795362336374814) (lf 12685058205) (lf 12685058205)) (node (lf 6376054815) (lf 828747553519894548) (lf 6376054815) (lf 6376054815)) (node (lf 3162371) (lf 9002839845076273135624) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 1204363) (lf 3244301) (lf 1044909887320686600) (lf 1204363)) (node (lf 3825524745) (lf 954858784151855150) (lf 7674728341350577111096) (lf 3825524745)) (node (lf 17114325175) (lf 9371900839435329765406) (lf 17114325175) (lf 17114325175)) (node (lf 123709958095056) (lf 1130494776001740822) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 11476770955) (lf 3408193) (lf 738668410120208398) (lf 11476770955)) (node (lf 91277957943850287122169894) (lf 963886879429279828) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 48933703852041) (lf 9150449847353957941294) (lf 48933703852041) (lf 48933703852041)) (node (lf 16040911015) (lf 1098969578946330662) (lf 16040911015) (lf 16040911015))) (node (node (lf 10182981059645083369476) (lf 3260781) (lf 8560027923010472411158) (lf 10182981059645083369476)) (node (lf 93091568025196665124454420) (lf 954862082686615568) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1843409) (lf 7896161336625625464904) (lf 1843409) (lf 1843409)) (node (lf 16577896691) (lf 1098987171132375110) (lf 16577896691) (lf 16577896691))) (node (node (lf 85837127663780156267462668) (lf 711654507528044572) (lf 1044925280483475492) (lf 85837127663780156267462668)) (node (lf 16711622839) (lf 9150404801462079504412) (lf 16711622839) (lf 16711622839)) (node (lf 12691900407449987498068) (lf 1130512367516958732) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 66528440164409) (lf 7674512142180183867400) (lf 66528440164409) (lf 66528440164409)))) (node (node (node (lf 9463472261) (lf 3440925) (lf 639588118806249484) (lf 9463472261)) (node (lf 10920940896786848186376) (lf 954870335466537012) (lf 9002902928456405270596) (lf 10920940896786848186376)) (node (lf 614467) (lf 7379508371979579588652) (lf 614467) (lf 614467)) (node (lf 1925351) (lf 1071941933532561430) (lf 1925351) (lf 1925351))) (node (node (lf 95118293049477) (lf 3342663) (lf 6789194530728616263694) (lf 95118293049477)) (node (lf 7010555477762724118670) (lf 1117015860944044099) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 936859236700815496) (lf 7379562419573154644020) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 7449976939) (lf 1130533260654116912) (lf 7449976939) (lf 7449976939))) (node (node (lf 1237015) (lf 3309943) (lf 9076734915458884042774) (lf 1237015)) (node (lf 9002857885867424645268) (lf 1144019866924613648) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 51132995510293) (lf 9371954913417183887446) (lf 51132995510293) (lf 51132995510293)) (node (lf 136905641205941) (lf 138004547862616) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 15100797085) (lf 1008895937198424092) (lf 9076590809066900946982) (lf 15100797085)) (node (lf 1548443) (lf 8265105201110486532124) (lf 1548443) (lf 1548443)) (node (lf 1827019) (lf 792711602964226062) (lf 1827019) (lf 1827019)) (node (lf 136905708437736) (lf 9002749773083725561864) (lf 136905708437736) (lf 136905708437736)))) (node (node (node (lf 1543626759) (lf 3326247) (lf 8781442889593360089100) (lf 1543626759)) (node (lf 59926403915789) (lf 1008913531129298998) (lf 1107994367903858758) (lf 59926403915789)) (node (lf 125907571875973) (lf 8265006130714777223212) (lf 125907571875973) (lf 125907571875973)) (node (lf 7315693605) (lf 891802896575283236) (lf 7315693605) (lf 7315693605))) (node (node (lf 783713206178758790) (lf 3408215) (lf 7674728318260832927758) (lf 783713206178758790)) (node (lf 4362477585) (lf 774706000279355408) (lf 4362477585) (lf 4362477585)) (node (lf 15906611397) (lf 7379562420672666271798) (lf 15906611397) (lf 15906611397)) (node (lf 1941677) (lf 1130531062167699512) (lf 1941677) (lf 1941677))) (node (node (lf 14429642887) (lf 3211649) (lf 7305703376888051138596) (lf 14429642887)) (node (lf 105015777091751) (lf 6715326497336932417564) (lf 105015777091751) (lf 105015777091751)) (node (lf 48934106587159) (lf 1130500272620437512) (lf 48934106587159) (lf 48934106587159)) (node (lf 113038991888536552793096246) (lf 1099008061853302892) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 3557138469) (lf 864777994370547742) (lf 9003056034351061729318) (lf 3557138469)) (node (lf 4362575901) (lf 6641611579735509680158) (lf 4362575901) (lf 4362575901)) (node (lf 15101305045) (lf 1062934733740933134) (lf 15101305045) (lf 15101305045)) (node (lf 1148555360443678910) (lf 792708307113869320) (lf 1148555360443678910) (lf 1148555360443678910)))) (node (node (node (lf 7305658333200028598407) (lf 3391797) (lf 6789068429939049660430) (lf 7305658333200028598407)) (node (lf 130304812884109) (lf 1008913531800387648) (lf 9076870070726705397868) (lf 130304812884109)) (node (lf 48933166964805) (lf 9371954890327439704108) (lf 48933166964805) (lf 48933166964805)) (node (lf 7449944167) (lf 828753601303609382) (lf 7449944167) (lf 7449944167))) (node (node (lf 10035244958226898321416) (lf 3375457) (lf 6493992585651732906004) (lf 10035244958226898321416)) (node (lf 16308936883) (lf 963864884028997648) (lf 16308936883) (lf 16308936883)) (node (lf 7449698375) (lf 9372062982216054931510) (lf 7449698375) (lf 7449698375)) (node (lf 16040960177) (lf 1130533261996294212) (lf 16040960177) (lf 16040960177))) (node (node (lf 12416360585) (lf 109962102112272) (lf 7305793448880598712356) (lf 12416360585)) (node (lf 35737953558581) (lf 7822203199355556839452) (lf 35737953558581) (lf 35737953558581)) (node (lf 1108007568553951382) (lf 1130534357481406472) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 140204310192311) (lf 630578720528236552) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 100617059360903) (lf 819749701120606252) (lf 7674737344151785357360) (lf 100617059360903)) (node (lf 4362592311) (lf 8264961087021922041886) (lf 4362592311) (lf 4362592311)) (node (lf 15101321431) (lf 891797948303196180) (lf 15101321431) (lf 15101321431)) (node (lf 3260675) (lf 8560172030501967134728) (lf 3260675) (lf 3260675)))))))
set_option maxRecDepth 524288 in
private def p42234 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4d662228477262e14cc9ac53ed86c608329f4c56327d14fae1cf820ca7d305cc88e4789887600cc22993b50a761e248cd832d22094f9e0a6810b27cb05f488253598a7214f48c0935922094f8e41e8848a7c309341eb5363a30212ac23a4761a6c622b23aec7610c561d729efc03327691e260198453276a14cc8cd86690f114f769e793db85564664281909ca7b31a6499753d78b6223cc4a789010c314f562ae8786a7a71afc8cc53d1887a1a342b0846ca79f0ab499353cd809e060a9e3d3cd1f6e01bc9e3914ea79b088c044914f00fa461c341843d00f2447402a91930ac611b445e88fd12321eb435753cb89961b2a9e4c17d22e509de13b826d07ad4f1e110818122e54eee45e93bb0d5d4f162df84e4a787138c8c0803308a14f0632991970cae138c8c053bf8d361e2c9dec6470df14eee47e8918a7734d5448a53b78a0646629dac43b0cc24ece29c8452a7631e0c37a864ea6bb4dbc84e4583888a12b49ae45818b0216f42c153af80fa4bd29d6c5270afd4eae38f86750c9d4ea60bd9104a74f14ec22953a5a7364e8e9ce814c9217110c48553a1806200b4827539f887a11b40a5939da71e22ea9cdc68d0ace11b21bcc6a100e211da1bbc37707860de29ccc6690f7a1aea9cbc05f0126002a9cac74305fe1d1a9c9c7e10df14e4638f87b90f0d11c62228470a71f249c41b433f80ee11d219dc33f07760cea96ac07d25a94e360ad86070afd4e2e09785e50aa91d663198759121a252449b538987c20fac61e53878b7216cc20f87e0a70b1dbc419474d83aa01240f447478e9a18e43a353838a361784277486b925a21aa9c0c24305454dfe33c81f0a6fb0274063537b8e3e1d129bcc71f0cea1d12939c41b06e11ea63d4937924e649a29bcc7a9245549ce3d59272a45b1ebc87847a9a45a49b43d49228a45b1ecc3d3922c8f131c7c3a447858f0a19043c4420f8d46083a9a1c41526854dde0718247013a0a22444c94311114dd63c1878106de15f29b9c5290e514dc645c892f929224ba9b7c09d01c14db60ec824700514dae00d864ea6d310f4034846c9263249c498536785f60f5a9b2c1d70d3e193a9b1c949102521e649d8878a6c322dc4a38810a6470064991535f848a0afa46bc94311ad4d760228466a6b7193c3e687250b9d4d660278466a6af10ec2285355928e22da9a9c5bb0b9a139a390c7cd0e414d4621d865709261142390c7210b9d4d3e0ad860703711f8e30484250fc54d362f1845709cd4d2e3e586050efe1f829a4c7df06c60b1a9a3c189081a035c0d753458d72147438c5343848a0b8c16253418f964cfe20c87e28adb15b499ec80910954cee1738710a67307540218677065607ba3fec00b0ffa1fea99ac07b26694cde3e587650fc216f43945335888a15e43508478a667108c3f25331a61a205a997c1d706c20832996c39f0f8d20ce20f87de900b2014419454d8fae1ba22a4c5490a9a173a995c60d03954ca634c820ca64f075c34c820aa64b028c15980dea647007c070532186ca1e1a98fc30307ad43e62f184ea91d70bec1b94801900223ac2d050dda63e43e487b87b321b94c7e98f90f10f3a435298fc79f0f36435a3f2c7cb0fc9223e493888ea63b110c0ea805100514c6e29385ce865f0c9419783d6910712ac9874001800a00044414de3929220ba499c805126537866f18de10b9d4c6647e88b29107047c44185a0a62f15742d0531583660392989c71f0f0d4c46257930f8d2e4c22053c193014d0aa615482a707ad4b7e96f8452a61b249c47540a5814a0382239c44508e54c2e9839309888a11d2983c69d0d4a0b02981c1d726054bd622292f4a60b0b9c9775303841a1a6435284c2a6031fbc64052ef882a10e2423d2ef108d4bfe28392fd9016213297dc60525f31f2c3f152f78f96083c34f86a30fc94bd63528474a5e71a8c10652f183ae083a462c8c525df256447f41398272049c0144133824a04cc01452ed848a0b12975c5e30aa54ba62228478a5cf11143528478a5cb075c352820ea5a31b7c96852e3915e207e49d881ea5c3256446252df823e4b7645892db924e20c248ec93b12394b6638f8742a58f17842734883a58e20ba407c80f11054b5e4a488aca5ab1a9410652d3923a24ec45748dd92b22372968c51d09d1232e41e89009017202c4654869929e21a2404c80911c14b3e9618c0f038a2daa966c3f125654b2e2d092c9915a4b1e4a488e8a587070496152c59102250c41f52c383762eb23efc7cb0fbd4b064568949122d4afe0c7819301c14af612282c0a57718d43c152b9a516254a95bc69b0f054ad60ec81db07ad4ace1228286a5630ef416052af80d6024400780e0a52b0ffc94a52ad9016209c08152ab913e20f64a7883c90532294081880d901a20a2954c89f10ff253c43f52a7888e11242e7497f930225fc01452a58b1614942a252a387d6177494452a18a4a15b294fc32325314a7603d8474a5370bec94cc24507ea0f5a94bc1870bba066a94ac2ef06a9242e33a846690af251c42b40e581ca005c07348a7901e229a3fcc7f9121618ca4adc95b10eb24b443a486f92b221ba086c10d00514a4e2938554929b253c4a65291913a4a3e4ac8846909f241c427495792b2255a946c3f505054a2e4068842a513061c059819d250f040c942c83d129e2092941c4cb09c9) (q (ReplayFast.packedGroup 6 0xa9e0428083054e453c10f821b22e6458473288312326453c8ce868f2812460421d81cf086e4b7c1a093c3213a4f4c14681fd10b2252445684530a764f929e9d19d0e0620cc8cc87d7053632dc3cb9192a5bf10ec1d4830702fa05dc8c99105223a042c29d92dea787453c8ce868f2812460421d81cf06824fe4494c28d03fa500c42c48319cca50248c0843b0d2e0a9c8a7821b22c2087c8b980850106398c8cb91930f1222cc45888fd124e244442e892910624f0c84e93cb839e1c0c8cc868b05361afc9e981fd0dd20d043ea8782a787464ca049181039e10dc9fc828d0562466434581fd06820ea4183817d02ee441488e810b0a76047a732c2a70106461c8a78691087a086c8b0821f22e6073c0be81772326441488e810b0ac611b445c88bb1292249c48688ad106e05341a0834f278646748cb869527fd0cc6085814c854f02140eb869904160a341989161279e46642a684452812460421d82a7233a1a1c384919708a21afc3eb88b327aa1ba2153d3cf0d32075c10582a71cca398c8cb87d1233619a438f93cb0c9d153634c81d704164f748c343318d32075c1068341010608c40789173213a4cbc1b1809d223a46749d09187088a464c19885651156251c41a814d0212042c2a68028a7431a640eb820d06824e842b388bb124e20dc0a781a526dd4fd60d980e0a7e703dc0759161213a4d8e155932686631a5c222833126c54ece321864500514e8621e939b223a06cc9b745738ae6173a495c541233515360239104866300cc9ab4173a32a0cc40b9854d12564e848cb492b8a9a05cc32d919b0f7a45cc10f914f0d3224ac9d991868a9b05cc3db940d2336196c8cb41738a9a453c10d916102e64cfea0491810e1219748cb4173a67e15348a7821f22e6461c8ce805b0c4a18848c993d10ac222f445b88fd128e24fc40893f3233a016c1a7817322394fce8c987970ebd4cfe2a6914f0436458410f917300b6194431386211cca1a5473186bb232e1c0c32d865d2336460438f84ab2326461c9fd93910f061574302933f08da0ea445b832d128e4414408802f0115153632886210c46075c34c820b041a1aec146834127ea4674a009173265e447402c93f32302197401991970df615348cc53f38956464c9f99186a8031a64a009192a7eb1a640eb820d1cc60d8c8cb91730cba4fc4a0491808c5f1d94327436d80ba4f421b4c36906da0f5a198d195066218bca0693a1a80a45cc9d087bd2336464c8ce81d70d3208349978341223a4fcc8c3844526c601649fa53f38d1a4fcaa06c7bb22e6501611887628c5f0cc4731919d0c5e1a5ca0491810df61c24019919922c2464c3eb87970462086c8b9914f265e075c106911d068201642b2808b0eba20649f4c89b128118be19891870c5e1a649d0d14f04361d8e38491608c5f398c8ce868d00ba10f437d8709233245843eb8231043645cc8a7932f03ae0834105911d06820a349cd8567117a23f4494893f0dd218bc3b14e638d2a1c248b08231043645cc8a7836308f3075c1064331a32e0cc423c914f043e4fa2499c933116511e69d0833108f21a5c2229197125645cc997911d280a4d8a495c69703ae082c146919d046245849e782ab2332427402b892b11064602495c6870d7e00cc2a6c08b1032226c495854c88f31a5c22287bb22e6087c8a781d7041a1dd423c4331a742464ca049181066250348a7821b22c2398c10d9161233a1a3c02d8033232e1c0c8cc87970fae1afc0458819113624ac37481f51661398e8ce91930e0620cc8cc87971cc550369d08331281246048c98697280245cc997940522390cc6a0491810066464c198914f00b6087c8b987610f11502e409808a86631a5c0eb820d0662082aa04c6970956501e33586baa80b016421d80330116204ca01c949115a1142a00d19d03ae0834118879f22c24f3c8cc919d1066398e3eb8b568663464c7328e6306c60dbc1b49173223a08c402c916105520cc433586692302466c9fac033276a1d863b0808a866345cc1189161223a01648c9869701021aec17384ab23021ec40198b3d0116060c1c588131646252419888ad276a466a9d0d197230e10f49d0878d27ea19f434c86930d2a453c8cc919d039e087c35f91730f7a464c8cd85610fae1c743ac53f5a7664fa68b987bd0fa2466a9d9c21f0462453c8b081d727654f5647e8928a743461c8cb93f122e64fd48a793a10c8218d4349869523321afc8ce8691039e017421e919327a222e445b8949128e2434408863301161c74019802f23364604882854f065a1d229d0d19723264fd48a7821b22c21a4402e93a1233a4f442b088bd11fa24a449f870323321e5c35f87d70eba07d437453a1a7ea453c34893fb039e017421e93d5011600bc9d0910527d211b445c8949121a4ffe9e9935d0f054ff63359180a6bb399438191990fc6140c9ae53d5887a204c40c89491136243445f93d327aa11b29fdc34100ba4fcc88e8365233a4f4445b8947102205ce045802f02e644129f9c05d087a158c9f9846ca7f3027407153f7808e068404f826d018d4f4e38d86330e064f4a9fac05d087a075c34c932f041a44741a08363233a4e6c2b393f3916e22ec4a38927102220dc045800302994fc68c3821f0462453c8b093ef83ae1a649d9d3dd04154d6634b93590956460421d80332765) (ReplayFast.packedGroup 6 0x1e348c985650ebe250444d8839029a002438187092332465c32d800688eb21648ca82a70d2e1114001847b043611d2459d195054e1a5c222800308f622cc23ac4751f6d248e183892a9167465415388b3000515ce2ba857291675024459490d888a243248dd29d223921668ca82a70d2e1114001847b10b2453a42dc5e30aa9156e15391950d2e000c23d84450ab611d603884748ab7216c2ad490d88f611d2459d1810932464a42dd195054e1a5c222800308f6216603e8474800f1a1c00342a791663edc0c088b31f6e45cc153916110b601bc42c42a7a30e216c4598fb700d6427415391949167461c001848d232522464a4891a90b7461c001919308fe460423d848d08a23eda42cc219229d1e2633085410e6d11460228090829f097432e8e648107256444883b6800f1afc3af89371282252444d890d107218cc003814c80074654041805508a201f403d807100ee453c88e8fb7213a073c49a87890f1a1eec3de9193233a466c1a7868f0aca1c743af893d1282249c44d885b102e20e40fe814d029e000c066808a8f1324d403b909d00e23edc03d911d00fa453c34b80552326086c8b09409230224e42378789233a0d3c2b2870323321e5c3eb8cf9106635023c4c43b0e12465c32e8789116622b44a488fd10b2248c48893ca92731aec9cc866723361f448cb493580e201f42add14f126a3eda228c083232a156c0c084509257042c41ac53b0076047a228d19508a2020a417c53d0b4120861fa833c8ff71c7c3c04451a30e1fec8a786911f6e156c410878d0f761ef48c9919d23360db42b0871d117a23f449f875f069e1142410c55b02ee1fec8a7855b00aa44747db91870d2210f48c9856308da22ec493883711722524417817d220a00bc085814d04360d041a79161233a10dc1d48307023e14cc29e882125b2466a410c66b0cd224ac8c047fb8ab6015403c8075213a3edc8c38821223a3edc84e91930ac64f943b1c02f02161fec045455ba30e156c037914f0d2245cc036911d068e10f402a87628ff720444a388351032226c45f881312921fec21e846d029618b406a800a926b087c8b9482181e20a9c8b046518ace0d2c9d2455b9f6e45cc10f914f00ea42748c38fb7054e08c48b042a78e064eda041d19501063edc49480831f6e46540c0817522e6461c153911d0ab6464c2b180670972460449a93a88ab70d041a3855a854f0a9c8b980670122004c022804123024414328878d1042464c8a785630d3208341a088308ca302440209105008a46040098067087a464c2b18651229e0d1c49ac7b11061194634c820d0d760d04328811a9253111434b84b308e924960eb92d4916f1dd41bb455ba29e075c99445578aae16d42ad485d92661cda418c10b0a7605342d08839113623ba410d173068e1a44033843d0ec7464c2b1846d1176249c41b814d02164ea23adc7750b0103663488069039e10f40498291272e201c40187fb113623f44a488bf10ba208423681fd028e0362233c44308cd1ba6939841b0c4f0f2c15f46238c9e093437682c48a9b00fc04842a782ea44720b9c4b9280d046e01d853b0216114c0a688ab010b251c41a4083a32a05cc041811b010a1ef48cd865b0cc2465c8c084e3209e03dc3b14085810a1a5c04186510c4a188431180810d7650248c091930cba465c73186fb0e1246748cc916104360b543cb87d7229e1ba49818925068224ec49c875a823745cc08d80850d2e24d208dc085010608c499f9160810b02143c6918700ba464c08d87bb0f7a467445b919a82374fc48b940858a9a453c10f9173230e01748c98085233a4f442b0817d02ee22ec882911d124e042c1a78837029902161539161086e021402e80830c52189c3108e63232e196c8cd871f02ee44742b1846d1176249c41b8831209e046c1a093e6906305dc88e869502fa4d74882878302160d040a6454da30e0a9c2a69160854f0174118821b01e203dc8b9914f213a413c0eb8699265e083488e836327424672041c2a70f1a021496991930f7a466c04192df230e1eec8ce8697106245849ac914f08a21a3c2b2834f12514d6634b81d7265e4f3c106911d23320d042b28687125120c610d8831229d4b7e3dd919d0f7a466c8c9878d116f4f442b088b7128e239c2d0853d27c94b4e1539173043e08c48a791610d324fbc8c38935888a1ae423a49298e3a1d7c49b89351292251c45688e712511d763eb875c92534d649da93fc9063075c9f5445182ee4472158c8ad0a76252447485a4854f020c04282a7209e03dc07593f322c242748a781cf043e45cc21b8831281246048c9843b25be0d04158919d0d1e24a421d8709232e114496993a28563087c8b981cf1cc61e248cb88b311fa248442e93a3051a0ac40fe868b23314e8e175870304a24664732c6bf0da520c6153904f01ee45849f9914f043e45cc21b81cf010a020c8c38691023620c48ce91870e06466441987d702ee464c2c0856110bf1e5c6a04831843e45cc731885f1061046e21e83a9060e05f40bb9193220a44742b1810b08da22e44a487fb105e002c055811a90bf0a34348843d039e0d041b281fd223a217c44d88bf08da158c8c948318d2a10dc175883107524b7c1fa817d23020a2422183cb03b209249d5833c90631a4421e834106ca44740be9193220a158c08593a308d9))) (q (ReplayFast.packedGroup 6 0x5ec0c09079212e042c01a83310f66052c3fe83450b42025c0d78535214f21442d84d298b4616743d38533214d33ae840807106f211dc8549093069e15943cd8ceb1a520e7c1bb5347800613e49ba866b26960114233817b03024bdc0ba8003223646248b8918f26fe45349a3834706ee46449cbc56519d54dfe0378450a6eb06049ac8045000613e48c59171044245349b9c06f01214d8e8ba919f044245429aec54f12154d66038847299df34a40a38ceea65f185c2d252f780064bdc997934b269f426c242909ea69701c4496532f88a201c400d804525ee19ac23385e308864cbc34981730df613ac2e286c70c9e1ce40bd8554a65f463c00152f5a65e4bd42429163043245429a4c60903714d1e2f193470aaa171437d84eaa68f1a4c38f87b70f0e1e04375841f11fa076c1b8533f8c02187a8c7c4f909fa463a997d171090a45d297bc00325ee01c449d5329899a029a992ce5f1cc2173a981d38f00154bde001847312754bd68a691710432457a979c0f501de412294ad29522e14b9624e849123094b7e84f849d21414a6e3e4871f0f8d4a568af82332315429e2338675214d4a2627c84f7214924ee49d9189090e467a8cec5bd0aa925664a791650432454a4a7c2210466451a4a4c2ad128f1a7c10549439286462423e918292871244242917e927b4b6c005493b893a12148c544778d4a11da496c69708ed036607680d8924f1a6c9d849138d464dd2073c07301cd2446033939e921f107c9a4490787d24a22482c1d725ed23f622193aa91f710f49cd419b830e066a0d4c189035106be0c481ae83c707340f1419d830e06720cfc187033d06660c38198889b10ec226444f8876113a22ac43b08a923de1bf9294836306240d841ad831206b20d5c189035507f60e781fc88db10f423648a9892e4672428c8a910a121164548844905722a441548d9920e2412466c90711b1230e48388cc9137241c46148079136201a40cc89b1031200e47e880291db23f447648bd91fa22f2460c92d1181218e4968862904f24b4413488192862202430c94310c1224e4a788928fff253c3ff489592b2225204dc959013522164ac888491eb249c49e48d19276234240ec94910390be64a382f88fef251c3fb4633922618ca479c9110c6523c648786328b6323ec2d8489991ea16c244bc8f70b61225647885b0912723cc2d843b791320eda43dc895076d206e44b83b68fff224c1db42f990f60be204dc81b0135002e3ff800a8fef1fdc00548039006002a403c8070015466e34e847086f311141bc436d891a0db219fc445067d46660ea937ea3271f349b95187831e4d3a8c0c5fb268d45ce03c932ea2c301d4992410f8322043a394c7cd0e51093e0ec824e8fbb1f2c3ee47e18f961f82105c1d7041508260eb8208834706340d141f183aa07c20f7c1d503dd07ae0ea81ea83db07540f6420783ae081a365c7cf0d9511de2228476860b076c18241e983aa07a20dcc18f03710dbe03c836ea23b01e49ec509d80ea4d8a49ac41f26951f8e3e587e2921b01f4972406380c601a4849483787960f141b9455b8a4e15ea001c55b02ea000a073c1d701ce0564103420d8e3e1e2a001c003106e45cc2ad8935223a083402f909d00ce461c3529161115b01bc0eb82ab04150a2e1a08924841b20dc2ad893500de083445686a512190a1614283bd051524e62569308926b20dc49c48f98b620edc49a88f8a29f125c8cd4939a29e000c1109172915b000c8b989390ab6083403886a526124a6c106855b22e612b48c080030cae075c10686a50ab601c410582ad233219fc8c987b30d5e245c4a488ad233a4ea296ac07126114a6e001917322c308cc8b0519d8076466a882c071209f1a749844fb780e24bd24a0c41b2535210e42183b7126b241c44c483980de0022106c55b02f6083441bc1810ab51d8e1a787628ca31814999420d800645cc49c9187000645cc8c9848b220a1a0c21e855b03ae01bc41c911d0216158c328846d233a22ec3518927106e0cc41a0820c907305d42ad4763829a1d7c9f4883886df075c1b792f28ca310f4328475d8ffa22e22adc0031f6e08dc8b9875d00ba156c8c3475da09e3edc001823722e6088c8a7876300fa00248ce91930f3611d488e8565126a45840eb86a504160ab48cc92d506820cc441c889b12821d723b1c0031f6e08dc8b981770ec54b4e0eb83630d4608223b1d11d0ec6413e88280031f6e08dc9e4493f83ae0834105835d05511d8e0018fb7230e088c8a781d7046e45cc49a916125a601d484e8763233a0d8c3518209055a4eda3b1c0031f6e088c8a78075213a123c2b3876301d624fc82752d39f6e042c0019187091e10f4111914f03ae08dc8b9893522c200248ce939b0ace22ec4938837029a0d0410682070d3e4f6a004c1d700114a7648088d5929e23528cdc43b0cae4e9a8cbc1a503954656955842c923710f448d4e638a82114e21d8452841f01e40eb836f041d24fe00193c1278d24e6110914e926b000c11a8fb688eb075c23a491b8ac611b22adc05b0ab6075c8a748e183ae0d8c96a48b38ad221662d888e1128623d22adc05b00b2453c88e847586c24b52153c07725d1002635193ec800f01f49734003854e000c23d91950d2e111448d847522c2156c8ca88b30f76467442c834f0d1e01943de919b0e3a) (q (ReplayFast.packedGroup 6 0x5328b7c45123c22a3c93f894721f6447e27e9274a23709cc0f6445182ea246c93e914308a2499488cc071125111460bd911324f211444a390fb00c21a442af856311764e3c198834709dd44562af85631003200445d51038216024c01a875d887a1d742af5099808607a2228c47b24f2426493e848b092e4994926807108a1426684c90a98e1a49d2852c03b0876042c49e892aa13311ec93c849d090a49f4932908180e24c3a730c4b30121251e84f806b128e493483c927d008a0244256926524f2398423d81752286019c2b1855f11764e3c1988341030248dc11091e10556081a4a3c4ef00d63d947b190812356010c4a3927d0442478445682ab0c6a081c0f681ef05f609c413583d7083a03924a3d09908f6427425991e124f249943488947213f05ec889494791a2251c455509980d6024402191ab030248dc840c22d042649f484e91e0a0f3011425c80909cc319f434288ad23c139763d984ee928f4d542af81752285246e11084ef830248da274c4e90b6e13ba468c03b232120c636f87128c270aec34f92f082970aec4a3411d8a621c9c087406380c601bc08e814b25ce426a0a5c11d00c6052c23d909f0c26429434481752102019c2b1855f11764e3c037817b030241e484b833106820d2c23c86a32151184e84f843d00de11ec34f8479068205ec0ba90792102019c2b18331271e22ec2af86210d06046c85084b92131157e033891a89f71c749da875f11ea22c208ec06322de052c001811d01ea13e403784b325c6457a08ec00309f204721ecc563223104760ba818102f6052c031916f00de1a6423c820b097212cc354847b000644548bf910322e2446c02f84f509f6463c9e782b522be4cbc3d8810b1cc2397472f8341106223442af836907b200ec29d844f223e22c430992db0b620474422819ca65f026437d918ca627104c21c52f790d6206a8d4c2fb066945be8b791a8a5cb1a8c10552958f2a1aba8d4c18125ca46a494a52f5849a193a972c06300de000c971c949231f4b9c8c752df8aca1d7a8d4c06300de4b9a04fc6c9013e093a88ad1890966467a694c8a912234b0435740998cba024c01c825d016a4b8c9ab406380c602640c091148133052c04c84b300c6000c694800309f2052c25987b1030245c23fec691087a01840e7810b00761ff4065891081a71a54989409980c606049b181810f5a1ec48bb4063829611ec04c84b30972034c849909f21364264031869102ea42042b1846d11764c348d452898a7616828d4c17b0b4214ec83c511f8b4a4b2422740d3829602642598003223e45bc06951918a76113a8b7c4f90005034e0a58099096612e48bf918908f6034c001514d8c06187a8a5c5e10c3d034e0ba911b030205ec8b89103068e034a72ac41f07ad026604c8e55212543f698688ba92b34f442b090fc813302640018959223f13e48a6495983022562883c6550d5d256604c800312b213e48c551018ca61aba4acc099000608844ac50fd91764c342d140998132454c0a584ad22964544001847b220205ec87e51018c2e0ac204cc0991cab42841108181212d183e34e92e8813306040a584ad22de4d8c001847b02ea02640bd9177223e0d1c88380d3821600ec29d932f087601840e788e911ce4b5c3fe808510ae114c0a4862101a607f204cc003029611ec256936322de05d403081cf044205ec88c8e5508764404085803b115214ec45588b10fee4b6c9868099012624ac08e85a50b420f942eb819d0c1e157c8c2c89510750ac615888a8a2df4614110916ea2b314f42d25115a12e1ec484f50318f62456a675c5df0aa52ca601c93509287198422946e9a2c615948b645358d2a1eec35d414ba6b214d40a5803f02ea1ba4840909f2136158c033817b030241e49b9909721260d1c3488331273a11b2374c943000605d429a93590296060401f937309f21ba2546c03b27691ba600186e90e06463a374d171223645341a3915f01ea0a4459486e91619250e4a1806f0a9a052a4a1c18126b2250c84b90a10442424a4a1c0031286256627c9170928713e48c58221229914d60018535269e01c449692de8a6b052c01f935926e614d249dc5bd0c3d14d600181810a691fee34a87b70ff514d649d918f0e064bd21a2c95922ee452410e915a8297052c0ba8003068a14d484c9081213e250c84d856302f641e429d90311a3d250e038892d19d6428229ac00302960d140ba8535269605ec4a18d2900be000c27c917f209a440c21d80390126042c29d844f11561fdc54690318bc636d62a9862d8b8a139a29ac00302960d140ba8535128618b4694c4f9231118b602f818102f613e48bf918b209a440c8b8843b00724d4432b87b30126042c45592d70fee245c31686ae951f01bc4a4494389f2446a468c5630aca4642457c8d1115d14d6001814b068a05d4038837908ee05ec0c083770a6a4d8c02f8a8f128603bc8258221208d2a3e8d49153069e4e5a4a1c94322de44048be91490876195c1a78a8e9287250c8a590fd22b210ec32b834b151f159408d4943868e2ca229ad11f2232088488a4345928601c449692e52306124c8cf414b82ea4d1c81892f70006427c0a590a12696426c0c0909725121c0c84a937f0432424a0a5d0811b6a0114675909b087a019c2b18683151e11b445c88bb271e4c34694860f0c26) (ReplayFast.packedGroup 6 0x49d491b8f63044e46aa7b1cf651ec64bc49a3804909d148de03e84f924c90d7e06c8235205d0d76154869f01b240bc7b28f63055a082c1048017001a1c0c93e8237045e48dc8d5835f06ba4d441eb826b0d92093a9b1c32b03dd4d860288466a5834b049ab535d85564fe29a7c07327e94d1e02892f0a503013c9ae527f829a49e62ae92e8a49b19b48acc32903dd450e03e8882a23f01ec98751138d2e447a854c66526ad41de09a83389cc7132c365493f85f60dd2468c1b300e64dba228c077261d0aa693f80d9205e0aa4015845124fa24fc468907700960124023924d2356444c10a82270cca478490e909d21f6015c386927501e6022c40992d7023649e249fc93f268e487249fc0d9205e089c8d58051249a126493c48d188a249f401580d9205e24fc90e821b0462089c07b91e1246e46ac88e8051009a450c926911300b2234249fc45124fa00ac006800f01b240bc49f91e1042a087c8d5923700a201349269113215224fc8f0866d1cc6499434580d9205e016c93c8503011643ec409881125ae215c9da92810f7a0cac07181eb051a0b8c0fe8341075142a606c902f01f242a2731c0d9205e1a5c73180f901d649d487d911f895e0cfa731c0d9205e016c468c08b10264b5c4689278927f427487d850322b24992228c02b001a003c06c902f044608d411791e1243a46ac028804d00924934889907708a2499428190fb0556038a228c65701b240bc24d822f235608d490e8237246e088c8f08f651ec64d3c35290fb127e015c0758271064e022c0f588130cee4b5c7319280855349fc06c902f1eca3d8c154907708a2447c8d5936324fa088c11b8235091e478491b921d26c249929b1d11f235603648178f651ec619b40f781ed26ea48dc118821f243a4784978807d26c54dd623d80d9205e4d1c90e89470436478434c86bb073208229a3d34724f14d8e3869265091249d29a3c0d9205e127c854511f81b240bc23d822f042a49f48f0911f24ca01f4987511f81b240bc246927888a30364817802d1eca3d8c9a3926508a243ec02b80eb0116204c40e911f24fa088c11b8235045e478491b921d23564d8603e86a5127e4d46138832703d1447e06c902f01d6024c88f91ab042a478403e915989fa4c4493a511f81b240bc016866d03da094405a445181b240bc016934f24fa114488f921d24ea427407c91e1042a016c10f91ab011648dc3368813102e07bc96b930d06520cac889928126a21e3493c861722b14d46a04924d276a49e29a7c07701b240bc111823523c24874155934b8d4a082a9a3c0d9205e3d947b184f724ea140c87d911f24fa088c11b8235045e478491b921d235601d4155820704160d741af863503de07b4193930384d60f5a88fc4510e1a4872228c0d9205e3d947b1821b044e47848d5807525e10aa606c902f055246ac10a91e1044e4874117927d213a43ec93f870d223d0aa606c902f260648dc15491e10446086c228530381b240bc118823708a3487493e827309dd0aa693f80d9205e3d947b182a9243a08d493e92f100fa01d4932850321f50aa6228827303da1d3431a8637064624fc15480170412093c1af83d6a13f4d840454451864e11427dbc67703dd398617d841b06e92a362d9857e928f0fd4959491b82aa043a277c66d03d9046e29d845281b305d406c9077007e13bc93280710236398493e445184f607a208dc4ef24ca01c408d855d12364b9c8f0411b88a2487408d821d23c1046e27792652286251c87d805f24f22a3423d84ad249a10ec32b89250682046c84f4a8d89de3edc93244ef928e036483b803f24f22a34277937323c113be228921d043213ba546c47b2286158c87d805f151a49f4341846d11724b5c9819275096e4934454909ea60713e487d4a8da1f612ec27c9274928f036483b803f228649e4228921d00d6024423d930323c201949a392650ac61a4423688b9117a4b5c48c8219246e05fc8898211128e46ac93e933909724a04546924ca68f114490e84b3043a49f2981c06b01b241dc01f809d03ae4c0c93284450d4a2494014820b08360c040c08374a60701ac0a5927f01b241dc01f809108f6450c93c8f651ec6019c2b1868908da22e445e92d71232251c93e84b925e249348d58665007a4d5a883c563090a11b206cc0d921f6441c981532f80860a12981c06b08a24874048804323560894277510781b243ec0358451243a441c93284b3096249f4389821d02964782883d279228611ec0338563220e49f43418947277211b2883c0a9097212ec274494788a248741198229246e46ac99c92810f4e441a06cc947228605ec889810b006a13bc046808f08f6114490e8f651ec608948d5930324fa12cc978926501b24782981c45104664872978c6990cda4b8e23c820b03de25040f6516f8cf207ba72ec3c5050d251e0c08451243a48dc11291ab00860244037821923c1114622891e100de251c8b792e3249a49e424b92f0928f11448f08a8f24fe251c87d8e5d0a064992978c70d24f94b8e02284b70121464633c81ec9cbb11448f08a8f24fe01bc0bd9113232241dc01f8091095a12cc926927924fa19fc32b88a925ae245c72e86aea32311448f08925068201bc0bd9113128e43ec049803522de12c423b80910aba01140218161249a46ac8a1843b039a017c8c7c10b2606)))) (q (q (ReplayFast.packedGroup 6 0x5fc2aa4c6f83ae39ec034869103aa39440c8818f26aa157c9e8846d1c423b242ae816d06ca084c7524c4383aa39440eb82151cf5214e0c881932765117604c845d0e0e4d4a254c7070131117604c8d9508ba12d42558eb11d5a13dc37d8ec088bb01146ae87071d6a3ac407c849f1d623ad42e185bb0c2e187c5a1409987a20efc143944901323af46ca94651d5201146ae804f1be63ad40288e5104be06342e185c9045e08ac10a845d1d723a9473d8009223a1a64764857f1c4211e42b28b7118de04641cb8c4288bb01146ae80511ca2013c2dd85c908ba1554117822b042a3ae47528e7b0d324e6204cd4490b9a16ec04c84a909d9207e23f8f3c8c470c1c41a44a980a2011473682271af10266a2485cd0b76515404c9457289212a498c825d00565194a318d65009e35343118853103e519c95f8d48a8cf024c07680b4a8cb17342dd9466a633512404c94650b9a16ec98c9467889613b298cd4631aca12d41148d748c47197c0ee825d03c60894a288229062e358434f8d7527323602254c5cd0b7651546a240998132515c95f82351b4a1a4c6d29449002600541df83d1050e0f1c10d8227046236446c79319041619b432386228133515ca24946728ca12a404c8235257e376a04cc23501323be4028946b844e39a204cc0f709060262254c4a9046a3c52a34c49b26ad12a62e685bb0d3a4c2425484ec9e4b3c94786849f1e213c96244848d1e49519ea2b870128cb17342dd84eaa6330f342e48d8f1b4a3664336869900125192490c92126324d5aa32c64f288a1ca2a31d46300a201146aa54639aca010c72d545787a20f1ca2b945ba57e0b12a2bd45728b6518c6aa9451046a082c34c8e68a8c7516ca2b9451044e08a410586991ae9518602c8330a8b716ec2e6944928ab0114276544b81d23782a24c3bf07a20a1ca269448a88f5184a238da6a893516ca2583bf07a20a1c2e68191078e16ec0c984ed088600a40eb82c128ba517ca24946128aa369aa30c25904ba39b2a2fd45f052a0a4474d545f8b9a170c2dd85c91b760a4c6f0545d8326063c074545ba8960efc1e882870b9a06441e385bb0326063c75e8d951d82394412f84ed088600a40eb82c11cf6512414d80e91b81512e2e681910b76064ca2594571ca213ac27684430052075c73d82170e023ae2a2cc2151ab9515e2e681910b76064c98e84eca8ab36446c48d8f0522096ca24544d8322064ca2a544ba89a512c12e81930322096c6c7931d28a551560f681d50c7600a2a25d44b28a716ec2e684eca8a3514410882271ab15146726821b1aa9513ea278229043a3932a27ce6904223a4aa25c3bf07a20a1ca2585cd0b7613aca27822904221c04749544f8326064498e8e4d257e064c0c8844300524c741e394391b6e0a44a24544da89606440c98e97289a00a40ea944ea89b0efc1e8828728963a5ca26944f842239b2a26c63b03d9512e2e681910b76064c0eb8029088613b2a24c191032627ec4fc8028a88f096c6c748018ac220049e85445865607aaa21c6d50db6193aa20c449088a15f2a1fc6710cde1542a1ec6070eea05ac2bf48a191122282a1dc7cf0d8e173aa1cc1d903ae0afa0b1c16302d200a2a1bc5270aa550d626384bf0d2e4ba2a19c5d7285924264158908a8630b6c0448106a85f19d49408467075f03040d142698b8a16fc2bf426584d20ebc132542d87d202cc0ce542b825a0ceaa13c3dd059e509a8d2cfbd234a088c8aa542988460b1e3b686050fc10b0e16383c50585509e1218266a84b1bcca10540f8efe503aa11c12f0aa520de41b82c0a843108c97c541f8dce0a8aa0ed1ef26ea456aa0dc67703d950663518208a82f1cd418e54158a5e043aa09c5b50afd504603a8206a81f05841ba540d91020c6aa02c6052681500e0548260a80319cc0f653ff8106219c13153fda7ea0a8a9fdc67303d54fe63b787e0a7eb213c43b53f383ea0a729f8c2ef07060c6a9f7c86f05454fb63799384a4e707fc93953eb900623ca9f4c7790efa4f9e36e93e58dae193a9eec5bf09d54f6e3388466a7b3171427553d5826a15529e9c4090bee051c3aa81b106aa4f3e444884aa7971a7c10453c98de6108c160894580ea0b12466c8cd1289236e295810e901f08548dc432191b6203c19053c7908a236a9e1c5fb01ae06c29e0c281277319cc0f753b7825a0ce29d8c5270af94eae0fa8352a75301d401453a7854a21d444552fda5fa142240dc2ef03ea206c43a829ea74b1a8423853a3a7c6066a9d0c3cb05054e7e2938550a73b0f14141539b91ae150a9cbc41505894e3e1778082a6ff04640cf53758cee07aa9b0c04d03d14d464058506a68f19b40f552cb83d607a431a800d041549f603d8472a4eb209c42652658a761694986803b1162046a90ec53b00764b2c229410d80e60432309c0750c2547861518875103540be21286090fc1250e03b904e86bb1e9c417432f8a82250a051c00f01460cbc0f742a99016225a06cc35d0552052c06c91e0829701d40a540d98552036481782230436487493e524d805e126408d51ab809207b21aec0d9205e0d748f091ab044649f291bc67926c146ae15491ab243b1c0c90e51ab86ba478406c821b205d43ee026924c9ecb1c8c1824f63809a19dc19981ee86bf237c2b4435d81b240bc87d835d243a0aa41af927d0e02) (q (ReplayFast.packedGroup 6 0x334647409580aa00340c685c30b9201ac03b807500e635747568e7b1c4203e401681cf0d223ac404a8eb50afa12342b1821f17623a94055817d0eba042c6f940959d6a11ec348855f043e22e47528de3044608540be8eb91ca237cc33684b503de042c3118ea8806f026404b84d7095200dc29f80951026010c1498037046608a40c08e5690270a4c04a80370322064c01482330c5311142e185bb0b9205ec0ba81810aa637dc2be8e251d9a3b4476c853b0c4b158c5514293812a189417082928c4b12a401b853f83aa075ca274293852651d404b42938952025401b809905264afc1e883c7058a12a47a7945d2696376c2818f1485273d3c77c83d103220f1c2dd85c903263a4c1608293289e0864339804303de3b74014933906523d4c2ac8e090a822882254c4a9012d14de1148002812f025c2e685bb012a075c17084e68517010ca264149801231ba05bc39f02c21dd41ba4097a57e052401b8099051600dc05b83c707a20afc04b83bf02920a0404a85370c8a27e412c8e5f12724d4a29bc09526a60b860c881930886011401440b7829200dc6c882111b1d025e04b92bf016e4afc2e682e10292025c04a8037013216ec27383c707a20afc07d819103260114014828b12d50b862e685bb0886139a145d45f0df6513a0a4c5cd032216ec0c9946e816f13e46c440b583aa010c01440979b4200dc04b80ed257e374a04bd2bf1d16368404a803707a206441df83c703260afc6e9829112de25ac01480430502000c12c8af4812b0f441e38193031e516c04b80951e1a02dc79780b5058203a42818dd2816b516c04a8d6d012e3c340a48037263242a405a805d0322064c113823100063b5498e911d00123bc47188f35090624a20a4c191032651cc98e9478812b025404b8d69016e13dc6be40b7806e0264854945b0df602d204ad45b012e3c9401b945b013242a404b80b5012a367437d84f71b51025601b8227012e0a2c0a4803728b64c648548097016a02dc0c98191263a3bb40168185043608c47438ed10d32082c23c911d21f60a341a08e2d012a37fa05bd45b029200dc98c90a9016a026411882e1016e13dc27c86fb0b9a0f442e183c70b7617240c9818f0582512a17cc5c3078e1bec97c8f670ff63daa05bc19303224c7401681850d32082c23c911d051a0d0437d82f909ee02dc04a8e3e85f313dc78042e180ba00b410d8e7f28162074a338dc5029613dc7724149805a00dca2d80992152025c05a866704a209640a4881325ae0b8414586fb0326064498e944d009a0be427b8ed11dda37fca22832f1e3d0be678080b71dca0cbca228f66851717342e185bb0b920a2c99242e1846200da145c4f92891052601b945b2152025c05a814900ba016c02c8e871c5a44740cbc2311da1052601b802d28b64c6404540b79ce23b9487d8e10816b35d42e681910b76064c113946f1cd1025e8548037110635d404b819303224c74a354097806e42a4a2d88831e5235d498c819303221114a3d81d7005200ac3528ef9092a089c734804d1c12025c71b828b00b2042c0458811010a49fa04bc47528f9025602c810b0116204c408881525ae2074042887926ae113c05a80b7029a052417086250c5214fc29b8119012e02540cb85f708060be447c48838b9a516c2dd888309cd51eea2d80370b9a06442dd819328a251be98e84e6a8b7516c85484a91aea00dc2e185c9043608c4a378e931dba1a9423a8c6ea8b742a4254947507a20f1c78a945b28f551f61188edca8f742a425494751e9e064c0c7850301d2376aa3cc02d0066366a702c32f27be3812a3bc2270462395aa3ac6fd013151ce018802d1b1d51c600a864ea8df086c1188e9300123b72a36d46d09061264788546d9dda123477a5465a8ca126c2508ef0a8cb35b42498d64a15300dc11a90a9276a00daa2bcd69091635c2854d0a90322064c98e94571aca125c6b854578326064498e94558946126c77a5449a57e36da98cc0fd01ee3682854c037046a35c401b8191032642a498c8d65263a4ed61148d54a63308d401b50a9806e1eb411a82330cae35146b08039045208746aa8d59215222a49da8d4d1ec63602854c0091b0a1a04488445d866604f201bc0371d72117475290a9046e3572854c0371d72117475290a903aa4c62854c0371d723ad422e8ea5013242a4a2487b30322064c0148443088a3aa4756865702f605d46f98e210ac64872a24c043263308b4728509f88861114261445da63200dc75c80991d6a117485481771c4206440c98181213e00a422184451d5a130c9d9c5631521427e84f8eb8a63300dc75c845d02ee06442e18193288200a484fc1d503ae394410b8e7a88bb3ad401b8eb90b86172484f8e7b00123b2498c8e210afe117423d848b08ee3ab222ec5650f3611740c08d5c88bb11740c88193045e394498e804d1d5237cc92692c925114c660c885c30b92063c1b0c36102da11d42bd50a9892e127475484d71d61427e10b82231ca2010c6ae4c6f8afe4ba2621c22f1ca124a684f88fa88bb195c32c8ea900a2394201bc5cd032216ec0c9845d006e00a422184a909cd00de75a8c431aba00dc4948eac806f026401b84850e0e3ac201bcc431aba36540ea8e51006e075c73d845d0132199c63788ab04263a9498c90a91d514c6642985bb0b9205cc25c87bd08ce) (ReplayFast.packedGroup 6 0x18a401446258b9a06442e185bb0b92064c70d8ded1cae088472681d700de0b8401485531cb61114a208e670a761894992428b84fa0a2a429c0430ff9207e36f80c68ffb09d4a00445d8f3e200202ac8531e5a147402a40b58cee4d8a043c54f08b9015605a897f00aa377c03b806b140501564bf80b500aa38ec036807b140501563fe8efd10a63cb402a80871af200b45fe408780aa207c4bf87fd1dfa214c796808709b235e46d380351361207e05a807116823c6409f8e970b860f1c1e685c903023cf42be8ee106e2158c1a38b2c80ab02d440f8d7900e23c6421e8b411d2e073c3fe8efd00aa214c79684d91b4e024c0c0817b1e7a3b847068563068e463a5fec4d91b4d2d064bf80b500fa01bc501cf191b5235e24bfc7fd1dfa02d402a88531e5a207c6bc806b00de01c40368ddf1d2e3c6471d84d91e7a05ec0e786911b4e440c706481f92fe207c7a5497f8ffa3bf405a800d0b76172411782371cda3b8433c81ef26c63684233481f8ffa3bf405a800d10a63cb426c870d07a20efc75e8287044e13bc73647fd816a0154006881f0ffa3af44bf807500de377c6bc80f1046a089c1188f4b1cda3b843368e8b03dd25fe3fe897f1d7a3a5c10d8d7892ff3a5c3fe8ebd103e02d41e885c3078e1724035807100da377c15f8f191c763cf42be82910ac6328a3fec81f016a170c2e4897f1af201ac037807100da377c74b8f191c763cf42be86910ac6157c5a088b90ffa26c60bd8e0c92ff207c22580b50b8616ec2e4897f1d2e01f403c8f191c7626c4770817d1e7a15f470685530ac614ec68f49b190a63cb411b870d1e9525fe4298f2d03e61c345fe481f903e35e424c8f3c903f02d4038881f1e3102d605a9453016a369c6f08f4b07a206441df818d0326110c98e82891b2200a495f8f3d1c5a413c78c848b12fe26c40598a029c5b377c0eb8e9707a206341e38f5b05920a6c4b589a3934602cc4fc4d918326064498e8e6d1bc23d2c022822f1af102d66f08f4b1c5a37847a580b51e3211140c881931de200a474b81d51b2102d66f08f4b031a064c05a8e2d018e09cc736822f0a9a35e2716c03f009235e41178e6c816b37847a588531e5a136477e84811d7a11a46f08f4b07a20efc0c685c30b92064c11a8d79007e031c79e8175050638ec2be93b3016937864298f2d26223c6495f8ddf0a061c047ad4da9891a3cf2429ce3f1bbe36a47808de11b4e012c71684ad00e2214c9844e2d9d5238b46bc4ef18322064c0eb807d00513aa678c8e3f1d5138b67168ef11cd93c0628785bb0b9a1392778c215045e08ac74b8f4b02923b8271fce2d1cda4afc0358d7900ea085474b4e318b9a06342dd8193018e012c2724e2d8a1e17340c885bb032638b471f8f191c623aa627c8dde9c6337846d38049031a064c7188ebd04e6031a718c06b1af238c410d8e969c7f01c46bc8e311d2e37846d3850f1c7e09cc10d8ebc9c6338c403a807d1b52377a745c03321f60cac7068f5f0ec20cba71fc0490b9a16ec8c884e49c63064c28785bb0b9a0644716d31d09c9384603b84c49be70aac06f40e9855603a205ac191032602d26f0c50f0b9a16ec6e7c0a909d536a627c8f188293447434c85c30b9201f40a44da1865215526cec47b0115364610b8e6c98df17f40d74bfd9d2e088c7a54bb1a88e097c72848af915e4d5a074c193031e01d40744a1f858203924b7c5c3078e4be23aec75d031a063c28f81ca927b01f49a54939913e10b2494c5c30b9223e603e86a508ea0522441ce71045e3d3a43cc879110603ac0778d6c910735140798da090f335246c480f91ba5207657388158fd62bca409c5cd0b8616ec2e48dd31bc213dc6e7475d831a170c2dd818f0c3e072a311c6231cf608d474946238436088c75c453f874210e2254c2311cfd0a4e01b800d1aba0a4c6a4807509520efc1e88623095200dc1498d4900ee35a437d8d7d0e0e13dc6b644a9806e0a4c6a48d5d1aea01d410e8d588527357401b84a91ad201f46ac8293043a35d2149cd5d006e12a46b4807d00f60f1c06483d1057e35641488293039e35446a2809300aa00341df875d0cce14fc14081ef060e16ec2e490fb065635c46a685551b0214f40858035143e047e49e811e8ebb357401b84a91ad201f41e8800d077e188e143853f89de5142254cd71095213e46b644a9806e12a46ac80791aa2158c2e185c908d215f46a28d5d07a20efc0c7853f052a35f437e82871af2097406b8bd68a7f00dc2548d5900f235442e185c908d215f429f86230ac635146ae809507a20efc1438d7904ba2bfa311c3d101920f1c37e82c48a7f00dc03c8d510ac6170c2e484690afa025458844a98192357404a8037001a0f441e385bb0b9207cc14882bf28a2087410c8d751ac219b487d81ef1a9a0cac6c085550a7a2c3a055c76d0af5025604a80ab095203b40788d44895302ac04a8037095235146c4807504363642254c0ab012a03dc6a4809501ee02ac01b807501f635b40558d59012a00dc00683d1077e514410e8d7509de1c1c14342939ab208646b040ab812a00dc037806b030202ac0768dc5043236ea055cd990432364204ac03707a2170c1e385c91b2a02546e080eb1aba01b403780711c420afc7568eb50afa158c0c08096813303445f440979cf638841e383cd031e3a941b8834717fa))) (q (ReplayFast.packedGroup 6 0xc1c17c94450ffa014402685570056003402481dd0596025c2e185c9055a03a4004857f04f20a2c0458ddb1bae36c46f28dc928aa05060a093de851738dc7148de91c66391c721879b0cae493429d871d10b9069e49887368117015c0458f391dea368c7a2945501d61d84702408b811615947ab8f091c32195c0c2d24d02834b74495408b830a06340c7808b03a2074c50389b913ca0fa40d393fe8117050470c808b1b5d050602b8557031e0a2c7048e151bf6362ca2a86810f364f7c29c84fb0876024c45a8c190282201a145c08b1b4a36ac6cd94550f364f7c38e89328117015c0758093214a3be4782945506ba4cc404542798b8617242bf802b28c635c46a68d451aa235246c2843b125614ec085809300be15944168a9d0fed013e17c80970c4a013c6aa8d75039a196413c8097055a35440748d4900be35c414580971ae20ab46a885c3078e172400489490fca36142bf8d7d0aca1f5c5a84279812e09e40748d4884f3025c6b882ad1aa20d840048d850f3618a413c8047009613746a68d651ada519430b92648c530324385887886c3017c145c00d00fa09e46b494571a8a1a0c881817d1a99013e17c80970c4a0ab4314804f051601f478a807510aa140c37f888285170be404b8625055a18a40278e6900623ce402c85c30b9200247ab857f05160d84408808b08f6123423b8f1486c34d541b692e71e290a2e17c80970c4a0ab4314804f0516215407580f31b4a137479442ad8322170c2e4818f00f20dbc1b0404f845e025c31282f9009e00344a48883055a24a472f42ad8a060a2c6db404f80b208bc73380970c4a0be4156804f1bda00bc22184a303ae17340c885c30b7617240c98ef100524c9403a868310aa157c45f8819011603ac13c8d8e809f110c73384a303ae17340c885c30b7617240c9804f1de200a499280790d06386c2b1855f11764c3440993db09ae1312409c5330a9e16843d38e74855b08bc73386251cb60ab40be8dec855b08bc2e685c30b761724454853b115622c49aa930d102639dc00492d300fa01d4156932510aa140c441481389460db43cd8e5f0b4211d42b28e1a85f3025c42982e185f20b8440942f99ac20be46ba4853812e1ff43858331001a2524074885286630cc46ba8d5904423582429c853136225fc76a82371e5126c677282371e9d25fe27e8ddb046e3712429cd6d1a9213f46be480590a635546ac82131ac109e60c6819304f1189640286251ae924ce499878890ab376c1178db68c5338dc1178e1a86630cc4314485390a608ac10f8e4c90a739fc10a8e5690273b741178e5685c308dc1704805900a3a4c10a8e68900b088c1178e4c8c533b741118e7e8c4b356410b8d54866308dc10f8e9285f308b411b8d5485c335d41158e688517064c0c78df284f309e406341e38ce609f40f6409782ea05ec0f182e1030206442e185c903260cc404b84bb097212cc2be82f903ae01bc01488050c5201bc2e485bb0aa606046f48e331c5214ec3128e21006e08941458e1a8c4b0efc1e68624900b01bc2e485bb0aa606041df83cd1bfe3c44776853b100a18964298625066a0c4451f48058b9a170c2dd85c91d5a00dc112828b264918a60378629100a3ad401b82250516399a402ca8f213a3d042818dd68c53064c0c8806f03ae00a40c78563131627a43148a8f213a033c4094629831a064c40f80368c4b214c84e806285f3170c2e4857d03020f1c1e6837110aa0be410c8347042618a44028563011a1892402c5cd0b8616ec2e48ead10a64c92314ceb510a6399a312c1910326295452c802885f317242dd85530322064c6f78e8f1d0e1894741409783020b8419885c3078e0f342e4937301220dc403580710afa215404b8e8f1b763a1c2b182f90e06140c74d42f99b76199c1e883bf078e0f3415f8e7b044a39340f781ed067209f43958095165a2c441a5829505f1025e42a85c30b9215f40c083cd078e0dc41e88219068e084c4bf82bf100a18a46e08563012e2cb24bfc8530e06397c6db85031ce1215670e8219042638844298e1a900b3ad410c8e8e8c533a1c10c8eac866318a49b983311cfd18a676c8df71c4a06442e185bb0b92064c25c84b30aa63b342be8ed10c4b14ec2b18aa3153e023401443319c4a01940e78ed91bee170c2e4809100d601c46e2857d1da2158c348833109ae138c76a8d99090a440a198ced91bee16ec2e485531d9a14ec23f8d1e85c3003401f8709006d078e0c082e10086078c1988edd1cd2084c7494331866208b41108e4c8663395c10b8e7e83c700fc02180450056078c3128e251bee3b64006803f006e2a3c772867f008a3b34015914f092e22ac9aa80850abe3b449a5892525ce0aac1a0855d1b8a017c1984625801a010c040822d1c3637b4a3186571cce1ecc24b921d0aba158c9738e5e83c70efc1e683351c6e382476e8e691b4a042c1888ef90cca38240c685bb0b92154c79c88350a76201458f8b8d10aa02cc0f142e1830206441df85bb079a17240c986251c123b743148853066a39a410983111d26075c03782e100523be42a98f390a7628fa314c1811dba18a475c82191d2518960c086250c5225fc73d82211d4925fe119821d1cfd18a60c8819303ae01bc1708029006e111426e84bd012118960c081910326214c312822d042e39fc0eb806f05c2) (q (ReplayFast.packedGroup 6 0x1ae43e48d1b074a356435c83e10e821cfc39d8d3914b235542ec8cb508021b1c6a88c7e9aeb0a8c437889c8d8f346c65a86c70eea1dc467e8209070a07d48e246c79a3610043634d6183420cd26acc6b90f8d35565648ac514aa2ff268fc72b0e821f4c2ec8d3891db1ae468d8ac9158a23b420083ff196a33f41cc87c90f8e1cfc39d877314aa193c36a8bfc91db1ae468d83e1074a1f243e3872b0e821cfc39d8d390bb20b7c68f8cb511da1b343e9895112a62554435928b114e10b46518c7f0486099c42e80a9178e04b41fb81a299472b2456286d70c9e1dcc65148ed9a3e32d435c83a505be1f243a08d390bb21cec39f87c70f1a0f8423d8d5118fe1b1c2ae87710eea168c1048cfd11da0e140fa8919085a471c8e48a1f113a472c4378a9c9aa32ff412186e101a20a8c4388877107a213c42e8d508d8f34fc35c83a505be1b1c216889d251e35145fe4d51a3022f1c6a6c1bb185135161fa8ac9158a1a6c3c5864f05f61f3c1248d27230230a2363c3f50a4a0e9416f8ac9158a0e1467e82fb0ee6193c3e782491a4e30a40c486c7019a17dc0d786cb1092132444946c78dc21b1c06893450e0a4604426882710ea0a9410f84eb015203fa693c18f06d21e2268fc6b9074a0b7c3e487411a72176439d873f0e561f1c1f08ac9158a29545fe86cd0fa6252c4a8895312aa4a3c435928b114e10b4621cc431a7e1dd4651c38519f9310e3668c4318fe21745e3812d07ee068c05481bb04ca30a40ee85f7066a06b417d814719f9310e5628ac914aa0b9436b82450c9e1a8c16182c10be6032421081af18512ff628e870e9683034414e4a9f87ea0b940f3824505052a7637080d103ea0a9252ccac9158a0b2c16b8711196a295637686f10c9d028e0c980a290a7105442942f989460be251fc4bb26e50ac624b82b0902717ac4094a1f8cfe4402503c41f281d280e293942293cb0fdc9db418b80ce441a08dc03b0235026e0c5809a929f08b44a746bd87da1af24dcc07526b90ab603882ac936319dca22497f89324f7a197c03b065d252633681ee91f7019c47d41f18ce607c24a2c051232111de03e8476925301448cc48bf8ed21dcca2148b58c02107c3f048838bc2147c30f487987ba0b74216485f8bce50ba42ec5db285921563a085548adb1bcc3f1411f8ada06b2049c1af24ea041201ac093006a047a429c2e7256210e2409c587254120462d985bd0fef1d049ea478982b210741b8476185820b1404e93a88ebb0fd49d083368d7b17740ce46878dbe0a1a331c5612119196628781028c5f1db43e146298bca508a312c12f0345188e3f78d0689bf108c37987de89bb1dac31744d3884a18243f187e10dde18ba254c42526910d861da83ff068610b21aec3ff059e090c21683b706870d0c14e41f1809209f40f8435989a6137c2e7435786b20ec41ab42f98cae4f7c3d38910855b12c42a6429385260ab411a822321550ab6864821b216d0a4e7c48f8b043a3e5a145cf8904223e1a13cd095215608547c541498322064c0a44275831e039443c41eb80e605b20f1c07526dd065e00e936a82930754024802880ab1c7c327404f80aa013c0a481970c46078c0c2803700fa05240cb81e3030a00dc311807503d608d46ed8f150a0613e47a786fd1e5107ae0a481970c46078c0c2803700ea3ab46e0850309f23b0437e8eb083c7078c6218eb883c708d4a3541978292025c1498d5d1aea06149da41498df605240c280970526078c0cb8ec104623b920cbc0970292061414981e3006e07ac03e819700ea140c13a4197832e3ab213acdc5046237020f1c1e304ea199c0a48185006e00340f785c3078e172437d87bb0a6a1d7497c83950f0a11bc2be41e383c609d604b8149030a0a4c01b807902ee07aa0f1c149030a00dc04b83d1078e063c0f186970d321a4c50f807e83c705240c28037001a13bc33381ef003a07541e685c903c60cac39493e483d707ac2548e7a83d7086c10f8ea483c70f342e48149030a00dc00684ef0cce007404b81d50dae193c3948f630305061602481e28293025c2e183c703d605246ae8d55044a358488e82790df635f413a92f91b0a35442e185c90afe06146b84279812e08946b08d510b860f1c2dd85c90f7615fc6b88d850fc2159438386fb1ada187c6be86170fae34fa0a4c09703d6170c2e481491ca251dc88e8e1b04f21eec2bf8e671cee159473385c30b761c1c35c80030c3e127c30b8d2684f3447470d85c3078e172437d82751ce24be473b857f030a399a0a4c22b044e3a9437d814904eb0f441e392d3128a00220a4c3c70b861bec97c8ec1223a38840e6869903ae199c1e685c91d92052413a86870fae3ab42c28ec50e5210f42b3871d0cc61e3c3ac8abb0d7a193a13acec9223a38842e185c90f7a1bec7608eb50afe06162b2818483d7514473d94591ca1013e02a8709009d06163eb885e828304f40c140e9809a1ff2045c0510ff9013e02a80970322063c17c804f03ba19cc3fe8275009a5114006802b00a207ac183808b01d2518c6ba8d711a9a360432b8497023614ec3d388b125b64c34498892b0f12354438e8d8506ca4c5c0b640e9828203a40c281771c6d061611181771c39050679c82231d1d03a60748e091ea63be4330818481d3088ca2a8def1d3e0504741408b80aa013c339827503d6) (ReplayFast.packedGroup 6 0xef49c8889f107a3a4c09681a3030a0cf2756c51d1d531bcc38b4ea5826a3542651c77d19453a7e2f383f7025a06040d18e9b89c6131a74bc7e30395229640688a49d070b0470482c49c231b1c54e811d1c223a0c1754e939cfe35f4747c7f118f93a2e26584cd049d38c62dd85cd1c6213aa743c4230f961df43bc8e769d071bcc16583e106fa50843f184df0b6616fc30283a5072e395c216889f107a1474272870f09d6251435980a927221e1c35e82ff1cfe0fdc096833c9cff1fc45e24e77a56a4bd41eb4e75819e2ffa72bc40307fe2ffa708c6c7153a04747088e569cdb0b5c16e8c369cb701242774e57872e0f841be82df1c4210b444e886f074a05dc72b8e2d87c238b272bc609084a06e406487f10a6232cc1218c7c9c4310047364e118d8e2a7408e856d03960e941cb817d1c2136ae2018daa9c230fdc37987112842137c35b86b30b6618140d193910f0e0bfc8d5833c9c1301d423c4d1f8846243c1b187790582092c126819701c1047636f811d1a3e38243f18e109c130c8c64e80d105961b847048c0b081a46044268875054a07d41cb8ce49c131c1438183231c11347e08e8d1f1bc3147438a4d1f9bc2347c0e54de19cb61f2c212818f1bc2091c19180e300ea1bbc3758c9d14f629fc817851d0e321adc3278e210e3e339416a81f523761f448de411d823a395c37f82e50fc60b2c1f0837d074a38b271fc7f11c7e32ca738c6b90e2d39b61ff8c909caf1b341f0837d1cae1f8c6f983a51cbe0b7c7164e69832e193c733c02301c538863be8e209cbf108c9764df38f96039421182451be64f249b74e578df61bcc72b80e51c3a0e5c0c093cb0525395e72b8e5b82ee12a272bc3f50d9a013c3e58425256a40bc37786fd0df6060484f84c527ce01dc3bb92e89c9b0bfc1eb4e258886111425e411d874a389408e4e47819a06ba721c147035138fe0fa8cfa9c7732cc0668c269c6f18e431a87869c4b389416583231c670f841be87e31c5b1fc46598e1b08023852712c3230e061c147124e29913a4a3c3f88e1a9c4b3824708cd45039538261fa87cb031e18242128e0902ee38340dc411d874a384408e4de187ea3782710c3f50f960bec3bc83d7048e09240cb80e29c3b03440678bea9c3732cc8c08c268a6332cc67d840127e5047619183e107ea0df438887e30e2a1acc28780e5097612bc16f8397041205dc0e5817d00fe04741e183c507fa0a0c143842d03aa079405480b91146209c0818e190052043c298852f0b7a1e1c3ee4e1981a228a208ec18d0f964be43ef92b50b6618140d18787017202fc325811d005138461f083230dc21fc41fa837d0f9632cc16b840101a210b444e928f10de46041518c270482063c2128de086470fd43e584230de60b9412292bd27920a0c19180092532170c3f24e0da6ee38347084e15a52210b2706c06b26ed38261fa832326053816392864e9bff01ac2544dfb898e12f403892e89bef01bc1034df3848a0fd4027929f050137be1da829e9bdb115c2724de9819e37962fd81ae9bc30a0c6efc32307ad376e30484250fc9355609d81a29a3f0fd42f380c503460ca41424a9d8d8e331468f8a9d1b91328e3bc864e953b29045228a9d0d721b5436d84dd0f8d2a7666283e1198a328c35c8a9d1bb632143e3874f0eda1dbc66a8cbb03ea0e14216889d10de22141a98357076a051c6aa8bf49bb71ae43798bfc9baf09247314d1f998a1b1c68f8dc98fe233626e0c5f7035d36c620181ae9a8b179c6a24daf87f2031414346f58dea398a6a2c3f9018a05f40d14d1f86fa33141f08a41148a1ae46518d1f0eca1daca218cc506fa328c68f876f19761db466a8a9d1a8a10b4622889d251e21bc6d78c85048635546cc8bf49aab35543f14daf8de6108c2b692f917ea17a46d5c0cf035d347e26f8d1f190a4a3c16b889d085935166628ca306fa2a74216889d251e21bc4428d1f0e9e1db43b78cd51976351464281f506a60d5c1da8147053e2fd46d3c6e10fc535563708d9a9a8b1bcc17287109a3f137c8178c8523022fd2651c401080632142b68bf4953b0b2c16b87110de63212363ccdb0d8e346c3f88d430d720e9454e87c90b7216ec6518c7f0d9a0f8468f8953251635f42f38bc699471ae46d387c90dba1b3435c83e10e76347c4aa88a705be10b465187c6953b346c3f88d43074a1ae454e87c90d721cfc39d851d1aaa349e1758718953b346c3f88d43074a1ae43e48d1b07c21b1c2dc85bb1b4e0b7c3f88d43074a179c5e38a9d085a0fd435c8ac9158a1cfc1c28cfd05f61f1c52c82491a4e072a54ec6b90ba216dc44e889f251e21bc41e819d01524b4428e934508b21c3c1728cb50f921f1c39d8d45153a33f26a2cac9158a1dd452c8d451b5309243654da788020ffc65a894119f91b1e68d86c71b4b1fc46a14da38092446a6cdc0d1054536660a38d918bee06b26c7c3f50276362e06281a29b0b04d42ab4d81817601ec0144d7d8bba50b26bcca551cc5354622b85569887193c52c820106e525461e582888d8f346c1d289510d8d1b1636283d694b31da43b9864e92a31ae45648ac50f8e25441ff88bf19f925461f086cd0d721f2468f8955114e254c945895110d6252c94787411a721cec39f87c70dbe31fc16e887910ba2f1c1fb8c43196a509c05488ed825a068a363c8ed074a))))) (q (q (q (ReplayFast.packedGroup 6 0x177405989071afa20ec420886f0106209c435829d05460bd417b80ff04ce098434581fb0dc613cc368803101364faa309c11d153a1b1c3098ecd1e7138fe066840d1b8138363c481591e49373e20f87cb031e1e240ac83d70952091c3edc07501c5184e328811d153a1b1c53d8a7f0c261ae43e487c70e7e1cec3b584dd27ce09243758e628c2733943e58d190712184c60580cf0fb6108c37982e5048a3bf472f93c926664afc30292991a260bb49e947db99ca302c0678389193a03940fa90ad0396081c096808d00f2060a309c609084a184c3798efd2665184e212860919ca34641c48a7b193a0b540fa87e30dd61bbc30991af0e061bfc382902f238e38343d0871f2399194608e8a9d0d8e19446e78e3f0fb5379643588408fb738743ed8e6d1bca3a3c35c87c70ed6039417582091e953a3e70e83e11d1e1fc46598cfb184e386c0c48f67909a4a3c4278875113a0d726f2c0e505d642fa3edc7cb07ea37947ab86b90f8e1f243b587650e7e072c0c6812d1d3e3d9c37587db256a193a7b3c18d07ea1f2c7b392b525f24f9c32785bf1b513d9e1fa83c3078a0cd40ea93e70c9e1c4436582730b6e068a7afc51d1c5b1b7c3874de585be039470e8e2107c210b444e928f1cea38b435c87c70ed6082485681f51bca2faa733c0c9095138fe7338e3f03761fc43f18cb30dc203447824f5b9afa2e727abc391070a33ea7a9d3ab076a0a727a7c51d106138fe212818f0f960fd495a8e670fc640bc37586ef1c7e1c0c37f87051c1a0bfc38f83d704d60cda706c787230e0fd473481e71c1938fe3f181bb084a182430986ef0dd61b8481782df031e1f2c1fa92b51cce388471f8edd01a23d3c35b8e7f0f0e39a48c34e7f87c20bfc38f83d70672090408882a310e220f473f4f4f8a3a1b7c38c4f4ba15608848644e3f9c7e46ba733c42507c21ae475a87e30f921bac377872b0e7e399c1fa83f71d823d142ee8d7d108a25543e986cd05d64d127a2c7e30dd6270c4df84d29ccf40bc3b687e30dde109475a873f0dd6065c97486b90c12063c3e592b51cce23f40dc8f4182ea130a499c71d0f2224ca79ed1ed0fa247ba6b0c3f504de3582794c7f115813a4e1fa86dd03ce0a22733c7e30dde1bac26981971ccd373e7948f3903961bd420f82fb0f9606341fb812d07ae0cd412081dd0fe239b470e841f07c232cc6138e1b18fa378442486e110d24be441982610b6616fc3be87790a3a3a4c6e74f399e521bd479ac1cb1e5f0fd420f82fb0f96063409689e507ae0cd40f3826f034617943a186410ef20dcc1ba8f2d80f2082a794c2fb0f12107c0ac83750efa3c962548f1f80ea082a78cce1b18fa2f14758ceb110913c563a183389e23038c2544f059cda32cc63e8bc50802233612188cd1af91bd635c876f0f8d194637a86510d8e2a742b68f050ada3a3c16e8f109ceb2ffc2fd8e749e23395c37983e10fe2508467d8c270bd2033c0d78f0da51e2274784c385085939d65ff8e75035d3c16379842307ea0b941228e5f1dfa4f240e5933326de04b4780c5b303453bf617282451df34af477ac6a31d053bc694881a88deb194437a86c69ddb0fdc4f2812d03460cd4060941a9dcb115c2744ecd85f61bcc21187cb05ca091494c8e5f27924afa6d5cdab17b11bd63f8851d09be1de43be86f308461f2c55e8ac11d261c3c35b8e770dea328a328c6c7023a2a7477284df0ed61bcc2b6865108463ad435c87cb0f921cfc5fe870b1bf6110c73b86d52886065c7664ee58de61ae428e87169dc310042018bea9cff4a5c73f4905841e241403a84a88c27184c482807903713b761c28c909db302a435e4ed584820f5a768c4591bf539de1e583bd07a239da766c02103ae03841644ec981b600a2762c2ff0e5124ce499832e9d832824506864e9d7b1cfc3e44eb585fe1cec99b46518eda1942756c2fd00513a7e1c28a5e82af18240ab81b89a4f06340e547258c121c9268fc73f0f811ed61fa9299256a0bfc327472582de06e208eca9d0d8e047468f87b50e4a317c64e82d105d61f8c28e87170d66327460580cd01ca0e5c672820903ea42aa392cc9d18be090c16886e101a23784605818f0dde1bac28e87250db61adc6934de1a30210349fe472598be3274168824314f629fc3e58609084a40bc3928ca3175233946be8407119b4fbc41d434d853a0d340d447b598be29ec53f86f31bc21ed4385870928421f8c26f85e91816033c36a86db1d3e328c5d48ce51afa1024708883a8f6b0df428e86f32842137c38785b30b7e18143a786a90d7213946898d190896115c686872f0bb2162c29287b5119a150a6f0cc5f07d6378436686d50db61bcc28e8e711a3229ec53f94210fc6137c38b85e90c0a302c65186b3019e344c6729391028e3a940d58d0d10921cbc2ec8e33929a1f4a6f0c6f31bc1384694781ae9a3f1b1c54e811d1c22347c1758d1f1cda3ab475a8e711cda38ca75cc5e703453ad636d86d51cda1b3402783e106fa1f2c37783a51c5a1824212902f0e4a0e5c71087f1085a31f45e2889f1d6320f46be472587ee179c95a92a70c9e0bfc39283d71d16173a756c37d0dfa1f8c1d28e2c9a3f1bcc28e8d1f0e121f8c74f81ca9d272af456094429a3f147436d86f308460f841be8e711d5a1acca1087e309be0b7c68f8e830b66181472b842d0796) (q (ReplayFast.packedGroup 6 0xb5c1c281f5011210b444e88a310de209c43182a5020a08f4370850f0d5238b2392c06b01210d867928b8286bb031475c415796ce03345c1409f86ba1b840ab83610e4a0bec20f86eb0f96072c0c683f7025a27941eb92b5066a027c12786770346008c65193868e4b107c17d8159037612a41ba80c90ede1fc4782436182ae39b418387d50ca238843928e1d06c230dc6528beb0bf6144c0d78849109a20f44138d7d02062e0c466c0a91d0d0d861ae81570e4a3a3c3c680e51c3a388473686ef0dc20c1c3ea865103960fdc09688cd1ac20d842ae87c70f861bec38187010e82217c83e90c12196431c862865d092248721b0c0e51c3a39b41f084711e7210b488d83610692208c1528dcd10ee213c8c04d619c3a39b43a7876d1e72446a466cbff18a6090c6f0472582ae0d7437083070faa1944304842503761c9406481b9230e04fc0688c37194a2e0c65685131afa11ac2f9883b25c2237428285ad0ae21d3c81747258376055c73683070faa194479a835d084a06ec71081571cda1bbc37586e10fe23c1475a87251e8a2334760472583761fc48c88f0482af0fd40ab82fb1b9e107c17d83f50f96072c0c6812d1e5e0f5c3b78d61270e068a0abc3f506ba1bbc37583070faa19440ab81cb031a04b43928a2514523c0478c864f05fe362e39d83388e4b039470e8e2107ea1bbc37582d70e4a3c646c583c3066a0ce40ea873b2796193c52f8e9f1c3307d48564d8b9c3a0fd43e592b51d6a193c54a89ef0a2617ec04480928e4b0b5c77e415786ba1bbc37583070faa19443e58609084a06ec0ab8e69194a1c94780876d27251c965c185dd0a2628a421283f50f96063c95a86090dde1bac37083e1195a11ac2f9850b118e20f40cd81111e024e4c78c84dc82af10941fa87cb031e4ad41ae86090dde1bac0648e190372461c392815702a239fc17f8d8b1e32193a73fc3f507ae0cd40f2936c9cd30b5c21287cb031e06ec71086ef0dd61b841f08e7f230e39a4216902f0eda3d5a734c3f5256a227444f88a310de20f441382a304820f5c17f8e691d2602a435e81030a262eca73fc2d7084a0fd43e5818f256a06ec71086ef0dd61b841f0918f113a10b48178e7f1d6a3a7c8cc4e7f9cfe1e1a8c7c2d7084a0fd43e5818f256a182471086ef0dd61b8443782a304820f5c17f8d8b27261d3c8c791998c9e464639f86b50f91463e7788a5e9e33079c39f833a9b170bfc3778787205d0d761ae93851b16107c17d87e31e3204b41fb833503ba06343e583d704823c6473683e10fe24be463e8e1b0b6621240d1886928053ce644e88a3251e209c79c4f198fe23c6279acc37194a2e0c2ee8e758a26241a6c5c35d270a3cd41fa82fb1b9d0d763f18e1d060e1f543288d8b0fc639b471083e11d2e04b41ae8c9118a62ffc1218189231e212473a518f87ee21a43ff82ed229f0cd42f38e2983ba500c0d1435d825a0fdc3f18e6d1c4238a48a787df0fba0f0c2d985e9066a068c0ee80a906ba32945f581af1b57144c436d2ad10990d761f0886d109a213c41388751b9a040c0c4835d0a2631a2436c1af1b56304c121851304c2040c406886ca29f38a409687e31c422274947914f17d606bc2f487dca29f228c413889d251e0fdc7368f39a3023732714c7e31c421d3c7148e8f0eda453c6528beb195a051c2fb81a9109a212c40588091e71453e3b6876b0e9e04b41fb911b9cda0f84072847106c2208c6e6818923022134425884f10ea202c404835d18d231dc2fd81471e733b7423585ad0ae137368468c1286c30f84947886f23020d845ec911b048637340414e298fc6388444e928f1c521db479c8beb1c8632b279cce290eda22743a787e31cda388479c511b982611ac6104e298fc638a2883d4430e1d440e6be8c76a2032f646be8b66a15330dc6be8b829eb73d6c6294edd8a2611ac2834d8b9dba1f8c3ee85b31b16072a84fcced17fe42760448f4b8a26024a6c5c3f5025a362a76ec2df1db93c063f88cb29dbb1f8c70e8f010eda1d3c18387d50ca21f8c71083e11d2e04b476e83f51c423ce4411889d1e9633b4846c0891ed703fc7a9c0a91d713d2e1f08f089e734a3c7788bff1c7e33da778c88510de07d41c28f529dbb32445f58cad1dba051c778842c9e4b2d9c71f8bbe9e031f8c77ece2107c21fc470d928f113a3d5c2164eed8a4e4e2a764c0890d5a08fa14cc3b505320d4a74dc40d035d3a1e1fb812d1d712a760c882fd2531184e14e83b506b50ebe06e8ec8826f04dc1d742f5a17e50448d741fb8ca229fc08e8a9d0d8e184c0fd82f50de615b40e58da785f606341fb812d13ca0cd433b8e8703da4ccc0248f0085eb0bec5038d1318be327417a8c0b019a10342fb81af109220f46be8ba905ef179c77642f5993a090c16882fb0f1205640dd81f309522ea40648d7d107621bc6d382a083f71944309811d153a1b1c6728c5f03f63274379856d1816033c2fd8409035e2124426883d104e35f45d483f7025a179c28e81a301520bd416d8d1901fe1ae40408e9b0e1d0bd61fb812d0bce068c05d80c10152317c53d8a7f1dda0b6c1c482ed05fa03fc9e980290102344c0af818283f70fac53e8a7905a2090c203803117520fdc0dd812d0bce302c0d18189230202a404dc84910d21ffc13082ed03ba0cd2018c0d1080e090c16883eb030e) (ReplayFast.packedGroup 6 0x4ea464e823b129e339417d837114fe05d416a934b25da072c0ae8153031a39fa4a7d3a907ea253c6b081ca929f49949d48c9d03ea08ec16a91af0712346473d840714f629fc1fa93b30e9e253c7238ac309ba4c5a9d9d1bf205e0d2c68d91210eae056c689494fa4ca327416a8a7b14fe0bfc4a787b70d2a46f43e893e72375253e8d791b9129e0c943e453a984764e861fa8438a7273e2c81a80f921894e469c38d63046635da9aecf8b26ba42fa9c3cd5f1d4e08dc75d4f399bee01bc17d8f38a6d73e2c7bb80ef1fb94d8e7c582f526bb08dc86453539f8242ac0759054a6974d2c75340a38146037a9a5ce7d043e357a9a4d0ab1f16087c85f533781ca42aa999d0bf210a0d1c8554fd583ea0e248d7423ba4ca0b2c11d8fd5086e4cc61cb9325993a4b4c103941119ca01e41d28d192332344c3aa9325181603340a39090a64b3274672840703e6241498bc95b1a353f5611d8397047649941838437193a33940fa93171a3206047ea931d811234143f381fa9fab3f2c3d687970f461f9c7e68fd51fa64c660fd869527314c5e1d2823a9b1f17946c7423b85d208ea988cf871f1a08b47cb4f1f8d463c7a981c6bd250a03fa97ac74f0f854bb617d8788a31f3e6c3e88f989e73082c351817506e908ee11d8f199d1e072a706c1fb0112341211dd265193a0b2c11d82fb02b21e241ba81f30e9e1a8c7068d1b10c3103c4ad423ba4ca32741658ce503ea101c11d89052822346c8c38d130eae256a11dd265193a3394165823b24ca07d44308d1b24ca06ec4a8cba907da101c8c7895b10e21d5c41e8d13252e056c088818290e71f9c68c4861a4ca29ec53f83070faa07ec68280891f860e2479c8d188477499464e8ce505963c6468d87e71a3225440ee8081080e07d48c7895b10e61d3c43087c70d5208ea4a8d2651a36339420381f524ca06ec0bd8ba90dbe254405486bd107621bc8c7495b8dce17e48c7895b0fb13c669328c9d19ca07d453d8a7f060e1f540fd8d051e3234641c486ad238e4b9e38187e29e33134c0bd8f18a5bb0bec3b78372a5a31b8497c52bf85d210e2958c941153a064c04a80c3005139fe1fa83d71cfe04c49b652ada79650643ef52a1858a0afc34f929f80de11e294cca9f0dda1bc452a87cd0f690d6e9e7835aa4ff41747ef80eb218d4996214809ea49b1dbc8174a9f8dba2a7a8c7c6e7231d05ae3ba816b06e935562f28d54a3335064486820700f216028c7c0d10549446e17d8ac312821f3488d4efd9dfa10b28a7c86b1099446e17d894108361f3c62151038daa398a84fc6e10e1d42363a08135067541f634d878a9eaf1d3c37087d892a30fd44a883349e971ae42624f458dc24e1279cd19109a71f8c37584d29e6b033c4364f2f9dfa21e2792d0d70f5a4352778c8491c7d3b369f18de89c77044409a819b0332176c0598c7090bb314c42e8cf2920b109430493cb120a376a6f9d28f2301366e2b681ca914b0b7c2164651885a3bc444e45318dbe0a0a11cc2431b35027e3f5809f072e0e941be83e1060e19443f88d2d19f6350c04483ff05be10b4451882704722f141fb812d211a14c42b68e69114914c60dd8e3a84730f8416f8cfb07fe10b44518863113e20f444e886f1afa1af463e80a907ea39a436f8cb303ea08e40ee828904820a7c29886e10fc638ea191c2e50de60c8c7668e5f0d9a37ca766c42105ca091437993c91bb6002495e4ec1a51e369e2018de8813f1fac04f4b4182be11bc2c0409f9d822d0404f83070ca23b340dd812d07ee369c6978c7f1852144c20180cf1bd2213441385e7034602a416e81029b4f1bcc17d89e507ee04b419a86771b4e00540f64ecd813e2d0476083070ca206ec09683f707c2229672b82df1d9a34bc67e8c290a26033c4524ecd85be395c37994210b6617a40d180a91e0a3b3472b80cf1bd23c3484f4ecd9cae2ffc7668385104e228c2164f0598d22f6404480cf1e953bf644e8ef9a51e37a2766cc130a2650c2760cb41013e0c1c3f58651039615b46978bc71b9a31fc28980b31082209ca184eb98b6a17142764ead84c2077419d4e9fa2062efa5a0ce8f16813a4e0ed8eac9d1f0fd46b04e6985ca09147474b4185be027c3f587f116820fd417d8ecd158a2b246a18ac31cd2072a5a0c2e5048a2d04747c4230de63be426f4b4187c22f1c67e838516820ffc8ca4b4185ca1af405486df128d1b1e1c28a5a847b16cc9ee409f813e0f8411e82fb0d8e39b43f587f1196a31fc6a1840104862d0441d88671b9a0fdc096914e968332d4947886f1d1e30a43c481f3168138a671483348d8f0fd46b0809f0d8e1fac65a46c787ea08f417d809f07c20c1c16b84010fd61fc43638ac5159234bc5e38d43158639a461480cd1d1e2124426883d104e4a5c35e811101520cd419c86df03ca1d04233808909d2143c0824e8f819a38fc0d48d3f027e1dd4743c377127a1d6a734c18f083a05641ba8a591c8f1f3c12483d695870fd40f3873f066d08f604f83e1060e388411e8e6d0fd61b1c65a8cfd1a5e31fc1218ac307ee04b40dd8c29019a0d34411908c869b0624947886f069a020a561cc7f158e2b0c0188bc69c5b38746374dcf8bfa391a6e6cc7f1afa2f1a11ec09f060e1fac363823d1a5d3586096835c914b0e14044842d114a041211ec7eb196a33f471083e101a2))) (q (ReplayFast.packedGroup 6 0x1a64a0c80791bee18d40c18641026a40ce3e3874286c307d481b90ab215a424c8198f89071208b40ba90b721061c241a590b9217a097c3db8c7c8667070402a802b07de0ccc1b082fb066a04c4063801702de4c5c972837486c30ccc054802b00aa4d7470e907b255a039486c8e112206386c81b82c726060d82881c84d104e40dc07f4e1b9c3607d41c490aca2031bac88150d999222fac85490af88123b3283dc02b1c3a0154054935d06624edc203888d01fe42bc007800d01be41ea857c0a900aa4d7419893b7080e223407f937d018e005c83dc207206f07d4856822b2125373638486b10e06398c327488d904a20f4411928f2202373c6e64331992232d4205833086670154015935d07de0f0c1fe841908260cd4098937d018e005c1038e1d066201542098419276e10c40b79332866332d45f590a927c631ba015c1c100aa19dc19981ed001e0034021804926a60054192894503aa037c01583311c3a223481b820b0d3e1df43ef503786e61de465187430dd64d047adc5bd0b9316cc2a94331805619dc02a81ed001e003406f8333008601249a98325128a07749ae83ef01a64ecc44683310416190431f8743049e38b41eb85c90b76154a716c5c70b72154a198c055262e0dcc0b0871f0f021fec31f824f066238b46e383d69c5b0cc47ad8dbd07ad2236214888d04164c9c3b987c6911b1e341a0830706e61edc44690d720fe433c15890d4911b0e4c44692d71c5a3d6e110821f1f2d38b683d90af216e22a485a40d3996a2fac2088e2c805719dc02a81ed001e003406f804300924d4c0ee8207269200ac86c8e1d206e034c70893b521ae3e3411190ac9c233d6c5ff883b081a17ec70840d38e064d043ef860501a540de5c18c91186e32cc0598389206d43669a4935d26c64ecc9db81f5215a4e8438693b48057015433b81ed00860124007800d01be0ccc0089353005625140ee90d9058e05b40c150d9840e4d249ae90d90d9a1c2c9d493b3276e07d49d053a9970630dc85480b3108221ac13250d98f1a081c9ae936327664edc9d493b521b2435c7c690cf215a194c342849b25821aba9dbcf5b19fa2ffc41d840f251e373a9dac1f5216e08dc7c453b382ae03348808bd907da2104059824310d609829d4c20726921c3427453a1a06642cc07c8f88a6c7324465a840b1c594d4e2098417040e037c2189349a6ba4d4c9a48b83186e02cc82b821f1eed4d269ae935303ea2ffc06693489c5b32d45f58e2d21514d7616a82db186d4cde0688102a64b1a8c3e052858a4a047e2fb811e92b74a14083480f92b645944078fe092b7256c111822f228d4afe2048092a56301ac03782be82bb0574939529981d63f5a94bc2df05aa327278cd39d0871256e7d882171f81254620a82e3087105a630381690371047620c92be80ab015408e841508423c620dac231046a086c8e3411d80aa047420c84251e310476932811d036e04749328c9d05aa06d40f98d1b00aa4a6420e81bb19ca37dc4a8442f87da4a5a0dac11d24ca06d40dbd35d1a3506d621782cb24ca047468d8c9d00aa0ff494c841d036e06d467281f501a2256c856834b21054a6608e8f18885f499408e8055085e10740db8ce5193a3ce616a81f501a242aa217d265023a346c64e8a7b14fe01541fe83c507860fd46058427039603346e7839713ca04b44268335104e079c16a842f01ca4d22693c6b10f8d10be1cb83f5010205d407f837701521c7c1438d5527ce1dcc3a1411d80aa10bc02a84131a4e07cc08e83f5041250446fb86990826105c1fe83c5038a4ac470e82d526c5349e08e8055082e104c1fe83c507ea349c6488bff19fa373c424883d038a4a645ce4d2780aa105c08e93251a4e0ff41e283f5038a3ce4958ccb517d64ac4716c83b251e38b2998c52d0ece1cec7624f3985aa3ce2992c11d00aa105c1fe83c507ea07d45f581c51d9a4ac65c192998d7a1a1e05486869a4f015420b80e4864705d42c0411d8862015602a8d27064604749328d1b26ba349e998933724ca047453d8a7f00aa349c3e5929903fe4ac294cc0551a4e1bcc02a93372662349c1228ef50fbd349e998933724ca047453d8a7f00aa349c0ff8201153e4c92693c11d24ca4a6453d8a7f00aa349c99b80552662499408e8d1b048a4e8294cc11d24ca346c53d8a7f00aa063c94c911b10e54a660c7811d24ca346c998933714f629fc02a824525324e8674186a30d321f9c3e38d18a6bb0e944395337a4ca047402a9331266e4af453d8a7f1a4f349c94c5337a4ca047453f8a7b00aa4cc495e818f25314cc61728054a64b4ac43e687cf0c9d4c762e485c30af904761d0811ca62f0bec1b8411d80aa0b8c9d04055a4ca015408e83a1193a0b5499852ed993a0b54992423ba63a346208ed26525da327402a823b060e0e94439811d1a0a02240c083971ac233926ffc06d1bfd4bb61d080549e7338748554e7f83ea39ee06693369ac30b540fa8fc0929f1c0425f420592aa1f4a051cfe70fa23f8a02ac23b24ca4ea44a78c9d14f629fc1fa8f3905aa358417d8e7b1816072c066818d025a2794723833503ce028c03c820500aa0dd2051c20b0d324e1c051935c9cf70bec64e82d503e639ec03a807909520dd468d874f10c139ee17d820b0d4605641ba4d61993a0b5410494110d3203449ae494fa4ca) (q (ReplayFast.packedGroup 6 0x1a8c3c342538de6094c2f4942084ab416c04f8ce502ae06ec605840900aa317c97283cb25da00ac68d85fd04aa094c12b86e11daa213c4ae92f50fb1095e1608e830d624c92129c2fd05fe0f2c17681db064a094a12ad05b1b49094e395818907d629fc3a0873f1a1a29542ec82c5019206bc424894d0ffe1f4c12a825704a604dc3b09048a5cb4b940ab5333a6364bbc52a531b94f61fac56252ef94fe1fac56452ed82ae0f0c972c05505ed4b460ec81d705814a068f6915b04be415a932c3f71aaa04ec1995263a79e0d420f1c2c503c60b028d5c0e12871440e19a809b03d9420e035936e82af00ac82d81cb2086416c04f805518be2ea46be88410056072c0ab842105f605641ba8789040207fc4228955104e1774059818707d629ec53f908302d61da468992e90be635e486580c90372204468685250b62436627a8a0d28623412865c5dd01664c0c48380810112143c7a58d049af31cac85d873f0fa609343668d7882af416c01581cb02ae410e2b68da482af416c04f8ce500aa317c5d48d7d1076255c01581cb0842420c8659043230e344c0ab86e10ada346c82fc40b0bf23a963ab87d882af027c5d4805518be00ac0e58421031e3a9416283bd02ad410e02a809f18be177406489070a2628346824ea5813e33942ee805518be02cc53d8a7f005610841e582fd05820b1406481b3075e4c0c4838ea520be415c8218e83124a13dc1a582370d621a8c93150cba0b6015404f8c5f175235f442289551082209c2ee80b307d629ec53f802b0e561cfc39d87d30d9a29549a287151a0a143ca1850bb85f61cfc39d8c429b2f1f3c9f0415786720cdc02680b302ae0f4c6cb937d058942e629385e308ae1542854ce8b00f20afa841d05b00aa027c16d8c5ea0b700ac782c3ef25dd3b562048de89c9b1f347264ea5808e012419d4e8b858a0afc73ac69f08f139b62f1931a9c1b4dac9c980eb01e6416a396c72d0ff104de2f383f7026d36964398da4836f31fc3f58c5e805700ac0db87d500aa0c1c1d0809f072e06049768c9d19ca0bac7068d60836f00ac1d0809f036d36ae0f9837082d710740b54333813646ac19a402b8666027c01548ed883e4fe204dc3350cee0ce2015c333193a026c3ea802b060e07ec0688d050376179c02a826707ee23b46058c9d015236ac8c04da59b4a346a439c7eb10e538ee70d8dce84cf39b41338c9c81370ccc04d4e1d8fd631fa04dc02b07ee015404f812d193a317c68d83eb04ce090c20785e70376068c60580a90312026c6e74e1b909e0eda708c95d0fb1373674583d697fb432c12f9094911b1ae45fe4333838a00aa133c2d705a2317a0abced5066500c66f28266805700c4015908281d307cc1b9402b87de00c402a8b7307d62e0c12182d1005622345e387cb0832093c0e08b6702ae46046f08189081a212437087ff26820bb42d985bf0b860cdc19c83d7128a03a49fb84ec911b00c45c1840f00aa2dcc12182d103822d9c6e7884d10ea2232018d26500610cce1f4833706720774088833294f3090c13043338666066242ed28b10c9034e025937c8063061c0158055060e034c64e8c5f07d617746be80b305a2090c41d884110d609840ee833b10ba0cdc1dc80311a321f9c73a40319afa20ec437824305a229f453c816f006222346728d1b10cf1dbc1ba485d85da0bec041840719c9034e1f7802b00aa034c20c824f059607040728e1d1b9a42a442e82432502219c17d928f1c224ab470d485d9c3a015463e8bd90bf60fb420691811e0a212441e8e3b06723a9417d8c7110ba4ab439781f5217542a60158055186e42a486c8beb10760bec94792811d5b0ecc6f44dcd9c3a061c015805520f60bb417d90d91c22101c5068dcd07d2090c04188669b9b2f642fd8f04941b1ae43e440d387de034c50681c11b99219e05983e900aa20ec4338e3b1d59373601590b922060b44121928105da3732940c0b307d2015419b833903ba0ccc71d510380aa31f43f38c7e941b034c1f7802b00aa070483d90b903b60bb41e183cb05fe10e45068dcd84860fa40c38083107635f2506ca0d0f921ad46e640d380aa0704069507b866e0ce409884ef0f9100ae015907b2107027c5d4507b80560154183809f193a317c2ee8d7d05a220ec437907b1ceb07ec68280d11ce941ee62f8c9d05a240de121888c9be70bac38a488d881e0344a0f46c58d421e0a1b0c40d251e21bc0d782a30bd24b421a1cdf310750cce6f2826085c3212442687ff10ea0d0a13ac22d237108164228204849f106421c402b838200aa103c0b3260500ae01583ef040e0bec2098335049e09d40b782fb262e3c7c1ba424f80560fbc10382fb066a04d420980550f9605ec0b7931706ea1df43bc876f04161d0c00b86370cd2093c17083d684eb0154199820708260d8485c888d1c3a00ac1f782fb066a04d49ae817b02de4c5c1ba81d7127a1a8c38f820b003a42f483d827522064a0484190370e8629643db87cf0d8a1c3a881c4c50cd21ae43a1507b8a1e147483d50bd9f1642fc1159094a17310342078c2886c301540694207866600ac02a935d040e10649568e1d01ca43641b08e10840f039410350838dfe13a283dc103020a022463480b3176540de33786690e1d0cc67e18faf045a3f32103c333005601549ae8e1d06624edc1b08209040e) (ReplayFast.packedGroup 6 0xf2c0be833c9fc33f848d791b9046e3f027f0d48b1fc208847eb548b8446087c8f5547da8fa34542ca8d0aa9130bf4091810ea62f01cc03a9316a8572374a3c4c31a85630c2a3dc0f101ea405aa3bcbd117c60b445734c31a8ee30c416d8b0aa8570b7ca3d5395a72a50aaa43c07300d6060aa42c0890209520ea418bcb05ae2b7aa41c2cf05ba2b8282ed05d04be458aa40cbd105b62b9aa3fd47f1a1e164c683547f8b32165468053ab880e4eaaa3ec58f0b0e343a78ac3390e3e026e04d8f14a8f70b4c16c8af4a8f317ac2b447878c96190c3c3547785aa0b3457d5475a1964f8c6cc54738032003409e41a9881a06240d44d798e7235e2a38c405080630a2a37c94527f61d34274546b8232416c86542978e664f520d4d28f110a020c0d4829706a1503e395940ea8cf0bbca0d542f815213b29fec1df22f548b633b8744a2c31cc4a174a038bca280a1b4d16106d11e9691687a50f6243d2916d0d50f46436a792cf250f6248b206fd3fd01be193a847d0b7068e423a97bc00f25ed51960c0880ea54f003c00680e0860b07bc00c8639060938169538e050b9d4c461c5838f1a31037e0cb802301bd4bb6988823725d9518e84b90d7045e4c42a2fc0b50cee51c2a2ec6750e954436206809286270c4c188910ca8b7458c3d6916486ab10241c082ef06a951661cd8438a8af1c9c18254558ede03a41ba813f0361514e177945188120d529bfc3e50bb64dfa6f7c1f5071237bc9d5544f830e06245b3544d8cde1d2a403c74120ed0c2e0c388070616067a1aec3f906b9512e20a82e3279d51260c084c2a88f06043e35445842e4062a1cc0cd0125373e2078dcea863181c9d6409fa6ea4fec3a6892926c2027aa17c72f19a14f6e20993da863b0f6c18e54238ece508aa13c7670ee24f9aa11c77128850a3e1478350a6b71a849ad5421a8362122a0fc409082233f2a0dc24307c61ffa6d7c6df1b5d505e1f387d2a8230bbc70d540f82220c72187c8690ffe0c3c13140e9909221343ff887505da03a414e540d8ac64792a05c37f1c2946ae010801b2355500e0ba84a88cf71cf433d53d587ca4f52a00c0c9274d4f569ea90caa7fb008400d80de9b570ed41768dab0539007e00f801901c54fe63b693aca7ef4de42aa538f880e4e3a9f7c1110ab14b1637082a0a4e70f9486592c524e54f3e1d38438870f4f3c662838719754f3e9f78387279d4fbe68c838319c94fae181837286370bbc18d420d8f8e08343e453e58d9a1cac3e9504385de0dfc82153e18e9e16029efc7750f8d4f6e1ce8438a7ab0464752438786fe0e1c66c53cf871a33ea9dbc3ff080a33f29dad40d10f54ece0108013018d4ea61de81e2a74f056425453a18e3e1e0a9c9c6970c9d4bde00680e286170c4418592f704c1201e1f18806a6d70c341305291a52236629b1c6e10e2137266e48cc4a6bb0dfc67e535387fe21e2403c83b1082020c4358309876a0c24130411581020402089c113022a201a9a4c1ff057d4cce12292b3264b0a0c98cc04912914bd618191938e72464a152c04303dd0a8615283b305413a1e3ba81611d0d4bbe83182849dcb147477252ed84564282972c51d2553094c2e2934ca5331cac3e1467b88c219ea939c119282d441e34c8e08a1b31cf43e450cb87ca176c08c819a9b3310246cc507ba8324f2c3f2506380a245ba82dc83f11020c621aac1470bee0d549e781aca08710b4954831a86a70bbc9d383529ed7336c3f58cc49e233c4465d838b19c93c461c0838519893a96962831c9b03007c00c8f109af31cf432742058bba0fb410286bc98df0a1c14189e580923eda439c049008e0cd217bd0631fde03ac8694257a0ae4a6485f41fb8046005406341b78bfa10440d64167882231ba0abc2e70a7d027e2f184ed0b8a156202ad2ab10f100ae12b82f7005607ec20d82fb02ae0b2c02a9043073205ac9268167263606dc1f592ef10e60fdc04f81590f12344c68d8ba906ea080415585f5030e02cc6be85dd0ed24ba40dc8841108a432c408882712aa343429285b11af24362439c02b05f6063c20d8d97073200ac20d82fb00aa027c83d8a7f2175102e6c187d11af50bde01581fb08360bec12b81cb072e279404f818d07ee04b453f8a7b1b2e026c85d8a7b14fe369465184de84770ffc21641fb84ae027c17b81fb060e08ea17bc257013e07ec01582f714f629fc040856d0112341435c851d098a131c22c851d0d720e9450687c70e761a84999910685ef095c0fd81cb013e0e94040812d07ee29ec53f80550112341435c81830bce04dc28e82f70346131417e8d80864b19b4334833a83f7095c04f8ce502ae0b2c0158307064a1f540fd8d050ada1bcc60594210bd2144c06792be864b095c04f8ce502ae0b2c68d8055013e317c015832507ee06ec0968c0b1daa033c42688271ed50c962fc840b03962ea421080b31afa4c0c41d88410192255c4139187020e344c27e8ea484af055c173802a82af095c0ab8055060e027c1d2818118be0b6c68c823b1fbe1e8c3d6879710e63f9c7f093191fd1095e1d0815684ab149c129c45725d5055e0ab825300aa09520b3c16724e5095617d82f684a74b9417f83cb25da416c0ab802b013e06ec12a86f30582094c19286f304ad094e01583cb0de60b046728c0b0812015462f82ff04a60c96a1087df0c0a)))) (q (q (ReplayFast.packedGroup 6 0x740d387cf07a61f341e781d5126237447448e2f1b863c5c336870d0c9e0afc757869505220dec791834f1612033c5f04dc3923a069c0378e891b4308846d04931923a01bc498848b1b4208847484da1834e11ec2dc85c729e653d491b93391b4124c648e806b12621c343828ddd0a063d42498c91d079201ac2e0806d00de069c1e985c7057e24c473286950d2616140c082951d86140c6e1429587920f3c1bd82951c3e08647134295852a36f410c8dc6852b3bcc7408ea31d3a159c1a58295191d3bce28182191dcd399675d81811d2a086476f4931923a00743e787cd03aa53b4327866d1df6247e23f8f3a923b11ec8a946318c622474789847d1e4d2476248847f1e1d18c67778ef3090a3bda0d3c47b034e522c31846abaa22075433c94ab1d2a086c75d449b8b9616e404594d709d5069e0d3951109363bec0ea867929563a5423d923720c61aac48e8f548d570cac355491d8b8e1cac42d83290d57087c76f41a7893611ec25084a30d56247411b8223034e4ebc74241a7888a1f3c2e583d50b8216e40ea8051128a19e483194ed246e0944a55935b060e1a7429995051d023a8c74e80b51cca3a8448f871d034d247677b87950b8211140ea85b90f9e172c1ea867926b63d22478c70b1d5518c624d95111aee359c4a286310ca61b7c6bd4631aa2235dca8588f10c62126c6b381d50cf252ac6ad847b246e14cc83183072a2235dca80891f12621ab411087371ac60cac6c148f183aa126c6b386792956356c0e794ed0d3a35fc2e084450b721f3c2e583d526b6361c33e80512a2235dca848d6f09ae54046bd891d0d7e23c438e8d83016a08846b15501a9da1a746bf894504a2135c7328d7a8937540424d847b092e522c6b955139ab608746af5501aa2254046bb847b291554460ea866d272551a63829468aa1f1e9c76d54ab8f9e1f3422294aa8d8b1f343e586c4aa1b1204197522d8f9a48b2a85cd6f2a1312746b955079e421e44791522d865648b2a34c7cf07a60f243e5869d12860afc37c53938f9e1f342229392810f0144043402d805a194ca3455059d1a3a1426b8e98aa07122c6b9550189323ceaa7fc4a31e2553f63f58cf0a9f73cec2478d72a9f30d243e5879919ce1fac67f54f7a9ee35cc78984831ded53dea7b8d67091a3bbaa7bc47f093235aaa7acedb09163b4aa79d4f30902122c77b54f39e26125c77754f182ea38e2a77ce8d00d23c3a3cec79d0f363b6aa76c7cf0f9a075422186790c9d113632d8539089953ae34186851d1122be32b86551e0d146632e88af0a31414612d9050a9d301bc8a954e7a776157aa72c3a326091d7e2b0868d0ebd538e3db937a8c5b178c3168558a9c30ca43a641a988060f6c177842d03522272a6fc5fd081e46043738e11909e3842a6ec6df0e29536e20c87e0a9b300cc32e845293cb0cac4f243cd879a0f1c1b845758aea4e92363c6c714f5535e1398944a6d3158c2d0485990b215c2490c69126d1053e01c8921029d1fe634487f8a9ab11ac80554d3907a10baa68c2131f913fae7f5847f1fd93f167e3847f1f89533e0888556a307120c8c154cd8b8a16dc2a85155802e15327ded1551f7a3fd41098fcea2ab5334115821f22a953368bc82152391532e2f18550a74711dc3ba89249e330fc478c50258bba0fb49d15021a0421f4481254c9919618629e2c5e1278a187aa63c46b231153161d38a0ca98710bc9f181aca9830bec1cb9076a97f1d4493754bd88461f7aa5dc69708e14bf606b92fca97318348cb546387ca066a976d2ed28c54b761cc92dc9c87102472143d187a2013c36683bf050d206e203881a8ec34b443b044fb8f2613ea7f9cff324263f7c11191b6a923524442454b7a926523ca5acffd0926407aa59c3e903391d6e0b0875aa9630ee41ba508d874a4232551c58d0b262a8a48dc123123546d67ee8215236917be2f785f10bd63092a4ad49515c13a6e0668e9aa95f383407880ed01ea3df27b8c0fd01f63dc200bc017001a031aa55c6a50c9d529ea55920ca4ff49fca538f9501ee40faa56c22f042a4762a3dd47b295603f47ca54aba8f643a2a54d49329333ff4a4c901e9fe73fcc80f821d1f95529e07680f11efd529668485931a21528e16c82df1609528610882271f91526e0ea949aa93f25a4166896aa70f203c1938ebb1abe3f861118e7c85fb3f849c3412980220bf409491029aab0fdc6aa549d8936490a9c8c5d7120d3f869c88231046a3b7a0dac1b51fc1524ea49924909064962a4dc1d905055266240900aa927123c24d923aa903520416f9492923714bc48d51db9fba087c8da4ff3843608d48ed4fcd8cd6119a60ccfcd0b1e165460c4fcd983a161c61141b5836a3f3410e82331f853f360da8fcd04323fcaa4bcd030b323452677c58d0b1e33ba48dc2fd123552565848d991621524e56f82d92901524641e819ca91f493c934848f202d523620f877927d5522e0389153808602427ddc8470359377e0218724864f0c9c6ef4e558f960bec72a43319f7645dc8a98217045e0cc28bbcfbb046e088419851539f66088c8a44fbb9f76454c109822b0661454e8e382151fe53eee8bb9153043e3eeaa41c1b30305467e8cf9483042e08bc7e554839f72088c8a8519fa33e407c10a91daa8ef520ca3b51b987960ef419e475d87ea079c33482830eba) (q (ReplayFast.packedGroup 6 0x69c0a7855902363d8c33b829508561a0c3c686571a5110ae3c68efb1c1614ec0ba8e390ac64454310921c80031584000845c823715640a781a708563bec7aa811b29e23b7c3d586610ac648740bd8e0a823719840d3817f1c16046c45892db261a05e471c856325121cc4495442b8ab2069c34188af08563c1c247855f1c8a05e42158559034e1a0c4578f07091e157c7228ee9044208cc3d98ea11d8e0dbc3858a8f1ec21e447b4448f834e22e445e92d71232046c70b817f1dd2088411987b31d423b1c3858a8f1ec2287c7b4442b915e1a0c2ac81a70f4e539c21585590f4e22bc24781751c3e0884713448f8d0615640d3848f02f205fc6948dea891f05e4715442b8ab21e9c45786830b8e16e42a8814f034e1cb4215855f117623d424785390a7a3c2c6fe871d0ebe0d041a5929f1d9e18d4417448f8ac6170423485c70af61efc69a442b8b8211a42ac85c70b721544457872d0af61e9c0a7842b02f239242b087bf1a6a1cd429c853d19ae0ca46fe442b8ab2171c2dc8551115e1cb43d3814f0f8a18c4119848f085518c62e084690b8e15ec77586311d9d10ae2158eca891f053c2ac87c50b8211a42e3857b0f4e16e42a8870b151e123c3c88f6d1e0618c62b086308f2322bc02181a707820f3c50f85030d7e245c448879102e20ce40f482510da51e461e483cf06ea36cc1558df68e5b1a0c2ac81a710721a8c1b7872d0abe389c1198e23151e22b472085031b651cb62ac87a70d06069c9dd45859d9e3bfc11988f08ab31e443ca85851db63d2411b8221046635cc7488eb70d462a3c4568f430a0637622a0cefb0cc223ec74a80690d22073c21e85b90f96171c0888541065e1564455885726aa1e74490869b0aba3d443c2834103fa1b9c371872d1a7523ee3e687cb0d460d8c3c1479d8f9a1f2c3c087830aba0d8c4908e948f2b1e440a78f3b1e921a0c4988f471dee3cec0d387950f3a381c47d8d7292631ee491648fb86524d8411182351d223adc17292d28f3b3bdc0d393391e8e1e540bf8e068f2b195c19792d7122e1e8435747918d1a053c0d38f3b1dee195c3c88e3511f622f448c92948f233bdc0a78f3b0f3a1e446b980330cae069c11182351d223adc9ab91730e161c1496b86351e7e3d0c48b8795143d1e76346814f08d2069c77b8f3b1db61e7432b82210d5e3a4448a935511f638d47a0823729d235ca3c8cef70cae1a340d393391e8e1e443578917122a4b5c9aa950d11f6381c0b88e34923f35ec3858d5e905f01348ac47958f1a1e4414a8f468f1f3b8c11b8d7a8b0b053c79d43658f2a1e3c7aa419784463a820a7c197029e19b40d3870d06ca1ae414a842b105e3bdc7a385851c0e43ec1188eda8b0b0cbc455935511f6161471a482f832e1c341b2814f0d7219b414a842b034e15841b688b911764b5c9868231123e1e4c4bf882f1d9e43ec6fe491f829e0d940cb874f0e1a1ae43368295085608c41b688b925ae069c7838ee9123e43ec29d8e16923f5364383848e8857171c2dc85510b8211a43a7857b1d563adc2158ec68c6314e469a4585843608c4748911d1db50d960cb86b90e1a053c33684690b72171c0ea82950aa2247c2c283650e0e03621b2c7cf07a61f342e083c90f96171c34a87830f02244c32794410e0e1c041b28f3f1ec20b04318491f88d21f342e087cb0b8e3aac785891304363a122c2c6cd0b8e16e433682950aa21c340a784690f9e0f4c3e685c107921f2c0ea85850d2a1e0c3c089130c9e510438083650582247c3188ea104363b1a48fceb704363a42318c539155a261451087ab05aa3cf22c2c1970b8e16e433682950aa207547a48f6f0a721acc3e787cd0c9e1e8c556448f8b8e16e42a885c108d215ec7b08eff1e7e10ac06c42958f9a3d8c7168742832f053c38687070102065c34c86b1052a3afc9a587d1245a3b1a14ac699043608c474c8e810fa248b475041978cda069c3e787cd07820f243e581d50c9e1aec0cb8a9b26320e9421c87eb14dd065e33687cf07a61f341e081d50c9e1c1c00a828703d9053e3838197029e35ea0cbc66d08d21f3c1e987cd078217041e483cf0b8e010c25d87011bbe024403694e90592065c38686950d6216141bd818108720a5473e8ecb29f23a9a215c5390f26158469a414f9ace197433681a70f9a16e43e5870d0e02357c6bf814f1a8e4c642158d8708163d8c3fd87b7286e1d0a215c1a70fae10ac195840a8857357c1e083c90f96358c21c87990856342435c8d1c834f18c40d3847b091e48dca7b48558b9616e4273818509c9123e42a848f009a04d44a44855891e19b423d88550d761a4c48e81851cb609cc48f84d90e29247e31881a729ed24762e585b9123a2514273870709d9215631881a710aa418ca7b48558b72171c42a491d87a6172c1e085b90dbe13ac3868286891f123c31881a71aee3c5c24694fa891f18c40d3891d091e53fa48ed5031ad518c60d380430c622524831891d29e63c5a48ec1a70c62418c0218949123a120448f491da9e63bea318c1a71262247424d8630923b069c4988631123a01bc4988dc31c5e01ac6d08dd49c5f3a342428e909bab37542428dd89b43370c48e893129da01bc27c85031e621a4c6d08e649b87069c48e893129da01ac7878dd11b863c5c34984fd1e3924c61e4891d00d6170403681b900de) (ReplayFast.packedGroup 6 0xa547718e0f00023cfa11acedf1d76382c79d82191d2a1a8c7ac80018f3e00020cbc02d246e046c0bfc6790b8e4ce40bf411b808600b411a82f90236065ca8886ab01163d320cbc02d29da3c6c78b808b0d32065a08dc2f9005a08d4021811b1e36022c27d411b8a1e00b424d81d5005a19e4a5586a902360be60168235008619e40ea8d7b1ad6022ca8894ab2a2635da11ac2350a1e1f3c01684430f9a19e417c936529da1a6438b42f9805a53b417e82f91d761a4c27b8ec285f300b4a7682fd05f2010c4a2832f0d260d8e36f8f4c865f086c27b8e9c85f335dc34982f88237046c83142fd8d5200b4831811b2a25010e366823505fa010a194c02d095a522a17ec02d0d9a08d428794ed0d261c5217cc4f71afd0aae3a087c884e715f43c24235805a143c24d41979d5e086c744417f905e216a08dc08107a60f541e482fd046a4e1a021c50f0e3100b60168855023605fc021848f1e2d010ea888d6b09761c040218f1c82ff046c42a8197005a05fc78b832f005a3b4c38682311d5d05fe08d95111df605fc76f821f1d2a3ceca8881d5295619dc7aa807d0d4a3b7c0d3897f0a721eac458930d24f216820bfc855032e544408d842b0fa23d5208dc855005a046c0bf8eef1e060aac3828d67046a3aaa0bfc11b10aa09cc354802d02fe0be478e8ed304660ca217cc2ab1afe1c1417e417f82fe0aac6bf87051abe156422e417f8856065c329802d034e35ac790817f25ae245c78987a70d5e1a04a7588391e4509ce42a8197005a09cc17c832f88561612194c7051d5d0be6016863084e7046c42a827308560ca47b4832f1d3a1a1417c432f924a0d8c7b6868105f30be47a143298e0a156411a8fe084e7046c42a82730e0a08dc773427381021aa417e411b90aa1aa42a0855f04e60bf442a854104e60ca42af867f032e046c19792d706ca08dc7678edb1dd222a47b18df886cb21540cb8541065209cc33f855f02360cbc96b82371d9e25fc76d432f8cfe194c0d381d5122e1abc11182371d0252ac33b950f1dd1046e0cb8653034e358c08d89170d5e1ecc6b9411b9ace065c32986cd034e4b5c08d8d471b4619dc20542738652157c33f81970ca6069c1b2891725ae19cc21585590e5a359c6c1811b065e351c1398d4e8e5b10ac96b81970ca6069c1118e851d42046c1978d931be209ce13994e088571f3421546739abe15647f04365832e194c0d386af0f1a48b41b287a11b063dbc11188fb1d410d963c6922d0d520d92194c55f0cfe065c329802d034e3bbc7578d6b0c620ca496b891704461abc744878d11f648b4a834329834e046c6cf827313ca1d347908329065e3802318c2371da5157e0cb802d034e0aac7778f130abe3b4c3d98a1f122e4b5c4548e011ec616163e88f208abf065c01681a7267205fc79092d70f4e245c50f404380861b840d383d30b820f24a74872501223a246e882c900da0a6c58681b9019e2f922acc5c10b8e23e22a0c855032e1aa436682cb26c505fe0168eef034e4ce4790832f02fe38020cbc02d034e065c7778f1b0ce61c2c75787071e2e15046b5804303de0c1c119821d1da63a2441c933906523c8c79089331c0115063838f170e1613ee11a8eae832f0754a8881971e9a19cc38594ab1d763a5410d848f855635da0cbc4450f9e1f340ea848f0d3a193c3398705032e4ebca34448f891e1c2c77f8f5d0cfe1c2c1558d7b0066069c3e787cd03aa1e3c1118e990d4a24948b9945f06820d8c71e8f6101b23cfc2b284fa891f075424794ab0ce64ebc0cbc4b1032d123e22e8e7d04460aac48f445d843a08d46ad82ab8962522a016c02d10a90a563e58f4d0ff603620a7c6b90979046e01c935681cf1ae4712402d8ab2053c0d387cd01ce00b477d8d7700ba046c14a86771ec638b4705874b0a760cac0c188011dbe3d6410f836f1d290a5608d814f005a3bec0738d770ab2069c7aa853912fe22ac4589355261a0db49b48f591c720dbc74a821b1d761c2c3e88f4c8237053c0168efb0ab211a407384c3034e16e42e3878d023615447aa87310f5614e43c98ccb1dbe3d6419485411c1500b6073855908d21f342e087cb0b8e00b43c687a70f36046c6c18f6f0446244c750411b8cee0a52016c68301ce15640d3802d1ace088c11a8e851d561c143858f031dfe287c48a935506da157c785836f1c5500b608d8683029e156407387cd055600b4215c6771ec60cac716874a805b053c2ac80e70d06046c1558657034e00b4339870b105e10ac6c18d4f12220cba215c23505f23b1a016c0e7005a10ac6c182351d8d10ae3e881979af608d475f402d8ab21a0c073802d1ec20be46bd402d81ce00b43e881971b0500b62ac87050816069c2158f69143e245c96b802d0a0636b44dc8de688571a0c17c42ab85fa358c38582ab05f23ba2155c5cb0b720aaa08dc683029e156407381a70b9616e41be823704421ecc17e8d5b0e16046c155c6771b4613b208dcd6706fa11a426185b90b8e15446c18539222a348c6a9836f0f89039e2ac814f034e010c08d86771ec60a5499c81ed0f1a10ac073865708ba37e411082331be237d43858a8f04e6383c7098d8d143e00e496040e7834e053c2ac811b1ec619dc14a933908561a0c3c68ecf0b0a08841198e851d562a3c7818a1f122a4d542af85031c56372c15580e688bb))) (q (ReplayFast.packedGroup 6 0x4c4a3c7c2fb083e219a3afc2ef07061d54a2846858ea60e240fa91ce8c9745ac8ab821b1f7d0bf632581c514fe1a144f7840313220bf4396c3db07160b7c77e46af81563ca2325c9c3022218ec325844305fa0c1c08c8aa70aae02ac3a246858d0a02ac560468583761a12355c56722811a164e181110f1a18ec325844313220bf40158119154e1d142ab468185f60e5430ec41306e108d635c871881571874055858283f71c143f140ab846a07142238027152a17541d38445003a008c4da87e9153602ac54885eb0d020fc450281c1130203840fd89e3019e50cc059903b107640fc2b1928f03551a060e0824f260a278c16582e9143a035c4c08a050cfb14544834673838a2682329c0cd0ca519560e289a68ca70b5488646318e82361230ec235088e009c3f98a948b43107c96e4583804e29bc2c18a85046b1ae411a4583888e1fbc53f4447838e160c2908015088e110c01185e109ca207c2734583804e160c2d045c985c64b322d0c1c914dd16162ff857a8b07009c0d387eb1535157e3a587c8832f065c90045598bfe15f227dd20522be097c82c449b882a4d7a247c5ff0c3d009e013847b003a005404844498432475a215c25920e90a562a68284804f11142218295004e0f3c38684490856089c247442b852a110c2228027079e18ec321870d089210aca3694f7003a0054971849b0906086c8ea449b8886086c8e9448f8856009c222844323064622224c42b004e111422191f709064802215c027093212342218445079e51b414a94f7003a005438691f30436089c8e892f122fd0f3ea49848d0946126491e43658c0a173a107c47f09163ffa013c29506ca11141e7820f158210ac56480ab1566535455984450886009c380846b091d009e5598445004e007422187e3270a27bc52f816d028e3e9423f8fa288570d941e7820f1582110c14a842b089211fc2458fff0e0e1c0480090030fa21f5c80287b7200d10ae1b283cf041e2b0414a842b0e0e1c0481090230f6e1f5c8134449888a110c7fc8497201a1c1c380900f20221f443eb90130f6e4052107c365079e11143f887e714fe2b241078ab30b225352107c44508860a541b28449126a181452f857b0afa4d043798701041e28a421581f51f890f3e222844308f6190c31d801d079e1aec215858d0b322ae43f987e9150a2b3c49a860508f229949a08fc50de607d451743cf888a1fa41e784fb09362aea27dc3cf09f611143f4829500461564805842b0e0e1c0481090230f6e16049a785031f2915663218445003a110c1d3875b1fd611e45348fc5070207d4525832b14690f3e27d829506ca190c31d801d002a106405585590b1a0f3c1d3855f0f921f1c3a0876f03de11e4198455f8832007401187070e021f8c3ef89e901c21edc4c580cf231d156614a842b0e0e1c0481085418f6e1f7a27dc4450fd21fcc54580ab14ee126e2c694d488170fbc1274295852a102a215c445088652621e7caa31566162455340ab8c0a02aa1b2c443088a53dc1e78295085611fc2468d6506c9123e7fc845d892e4032215c3cf052a110c22294f7085635a41b2442b879e0a54221844529ee51b41b243cf88861114a7b83cf08160d96223844906c9102e222844308163ff4805847d202d102e22284430816122424a923a8817111422192430906493a1e7c445088651b46b843658c3a186c2e74295852a111422183631ff212147fd4363892211fc804429589320a52197c2e5128d0cae1f794e48653033c0b340ab888a112405542fd932200ac5224295888a110c24f848d247108d628e8e24834f18044414197a432159c896417f9652124c48840d9929e1aea021c5270b924ec2016c6a111f9000601680010086036476b849b1d6605fc1198f2a82ff010c000802d09363acc06c8ed729da1a6410c8e8c81b3036400080431e4e00b4831830729da19e44a281a7065620bc7998e030a7a126c0bf8f2b0caa20c434e869f0d363c3ca7781971e6d05fe0169063065619e441785b90b8e155491b86b329d9036600080431e4e00b4a76906302fe3b5c1958f330f4e1e4c06c417f8f3e1ecc06ccf370d2a3caa021c02d20c6010c19580d902fe136448e823482ff147428f8043005a418c0d387cb246e1d040bf42358f621eb476f40d98a3e010c016906301b21d041958edb29da069c3e5845702fe1e643d78f490d2a3cea0bfcd2d02371fa469840d9805a418c021832b1db648dc25b84b51ae608dc79d4043805a19e42dc85c7008620bc2aa80d8808700b402180d98a3a48da021c02d20c60f041e79076800300b4000850f0086126c354850f0e2d010e06c8001008600b4a76869f046a046c045829482373a641108ee281b3036408d817f00590be6256935881b30004354850f005a251433c84430f9e1f3491b849b01b24d947a740d98a1e00b424d923700021aa44a28f4f005a010c4a280d90dbe3cfa06cc02d0cf2046c2c194ed0d36000435480430cfa25140d387cd01b24ce481942959d4e088473e4235843a08cc74040d981b21b7c7b040d98caa1e9c35786df122a3c6c74c80d926aa01a49e841978e3a4f449b887368003046c021802d128a000425c83628003046c19480430a1e00b4a769063128a069c91b849b032e000436f8f1a800304d42998307078217041e785c7067208d434a857b0dbe) (q (ReplayFast.packedGroup 6 0x704954874b298a004c01080c70036075407091ab138a2a4469a80030626479a69ad2f301de0c4c82b49c58026008406390350f4a2712694c1d703aa459c8dd8433042647b2691c013003600840c680c7006d332e55e87311481310e11382111fa52a9e1f882e90dbe526a4d4d28f1da906a60e481a89307100c39641a9835226a40e1897b05960b5450c81a71306106c8d549a985be1fac4cc8a8505a625aa0d4c1a912f6071c0e189ad13ba069c5438411110616cc2df861b1bd2212441e86bd1afa02a450089878dbe13aa4c1ca87038627744d48a4d05de2ab444185ff14e625863ab9450835326a455381c7038625844b287eb1332180445a942512ea25ac177837f035249cc09f814713062a6c4c349c9838e2722553c7eb1886100c5534c43834e070c4fa4aa793520f9c1c58efc93fb1784441851f0b7e18044fe84eb01521af441d928f0fd62a9a4fec6df0fd62a9c7588a10935325c40e381c9038626a451c8c430d7a35f405489fd1947178436f88830a3e4f72621c9d708063b344b84be58a4239c230ec1d703b618725d8cea5085d2ca612981a126992c363f58998959f100c20289f495931fac4e44ac1803600842b680e295770bbc9394ab98bbe187a559c5210c3d2ab61c0838b14992a9e6f48998916f058445b4aa388063cba54dc60527f12a563f48a409523275c0668a149517283c39889fc950b1804a12437187720dc253fc2db05be0b5450089f9082a46aa4e2c9c50166283a53bc7f30fde2a02419c947106529be1c5842c8fcb1bcc3f24a699c1a52bc7b88f9301ee40f2532c04f0d9a2ec252fc02b16850d8e1e794b706c629661078ff894ab00ac5a942c5858a4b441d74a4b85f60e5c19c4a458bb2224a285c5f30a2611ac2854a359bd2145479a46f78ed61bdca5e4a2f8896151a514c66925b128864848104943f1dec3bb864e861f0c3ca0b4a1d8be23a6a502c0b3006250ca4fdc5870a4a186494e854493df0444a6949e98c0a1f724f1d2fd23011e762ed81190f39276e1a58347237d0d26897834922412756047808d0051002604e80470011274631f839905f6190431a8932916b1dbc45a49c380ee11ca390c7210a921d2a4dcc4e91252000a4dac6b90f7d269e3b7932c806b10bc01a86bc934314942f5856a821b17c47dd861880130024086499780123a4a4c8c0091af1262e0049422930b0024a134981801242ea1d7c009075d1ed600487b492b3002473b44d38012134a4a7c0092235251e0048ca2928300249f4476180121d8226ec00909b922fe00488be927f00249f349338012310a498c00914a924ae0048a5882c700240b14133801204ca493c009288504e6004813892430024493491f80124db2327c0090c9d00a600480288ff310f43fc491d8c0a1db43ee48eb91d643cc27c925a91d713dc27e90e28d8b0e6447545c78002171c48e8e588b8f000411682211c9d09ce2e087cb0b8e1b14139491d845a085c74049198e4a018a48bc699253d245602e848d12b1244e0008229043a393a488d41b113d23ee11482111d2923e657a80cf179523d60008d5704b635ea478c211044e356a45ec0011cfa394c10a8d5e91731a543c048af8c6a1e02439c1a309aa154a1e8c0090836091417d8941153a064c1e8887300524c5c9a448ad80a225144a3916e84cb077c13241498012052401b481f872e398232bc41d02b20e5c49f43458c021f720bfc65702fd09d61a28275044a08a410891c684eb207c1098274915306242088e3a90cf10643ef4655819e43b2223c3d30ca90bf600194a123690026004844705f921568a4915b04363eca40fd1af042e47aa3c8c3ef0f21039e1d39304804f0b6c0ef904880130024073851d004d039e00487ef103e039c0048027804e1fa454d481f8fd22b3a3d0c5ed0c311e3e06693908ce7033c9c8465580020a0a321c3e904ba067231dc86d035d126e171849a8b070fbc40f44458b0e102ea6490ca829f051c94240d9873e1e3a004c7f3001102ae21187a080471094163401d9016240c30c401591fe4a3c6cc4009829e190c31d801d002a008c055885501c2160c06c84450012082c4ea82d501a2431485581f513b6102c0f7909504f2085c04884bb2191111616582e905ce27444ea80d1272219ca06cc5ed0046007407086430c76005406c82e905ce07b410582e705d20b2c0678445020a024c412840d107a27eca198654888b020422290b3086e1e1e3868330888b085411180030e1a428206cc01d00460384067801d01b2002620c86f309be1e84161800908870ef412740d98c8618ec222801d0886082c433824f074e06041cd878701b20a4a433c643003a082c31d801507e210cc0f68867212a42fc10990aa90cf0b6c16a89fa90ab07042c1478788324d043ef86050f0d02ae05587ef132d20be4238618829f1114221850f105e1454288814f130120be3f78515132d207e1d1843888170e542054801881a50e23d7c41d02b224fa3d5c5db0e664a923d3c40108591e7686593c70a891e6612186af81ae378217ec2fd0d5e29fa17ec2fd038a270a17ec79914520bf4217883b251e46040e089ee8f331e6456482e7082a15b43ce8439077a007401180e10f431bcc162479d8f322b242b682e70c860074011839b01c211e437982c28f3302ac3f38ac08f2b10641634791872a) (ReplayFast.packedGroup 6 0x1bbc4c887c293030f6c4c0475d87321d7251ec2cb1479283e28a8a0e8627178c18949a18b0e26823d5c1190f55083e246820e889b1244226448f8bbe123a532c0a914c922de1cf88b692a30fc44a847e588461f92665c66929c50f4e1e283d2854b19b415244478782111a36cc6d91bad2b3e2589104959700047394ac9800236e2562c0011ca50c2e1f4830a85c3101c170434d880e0d3255ec4071bdd2ad61d88daa8c27101c3094933883624ca556c55d19dd26061ff90428ebb106c4c043ad8cce1d72184c3ad06112a562f98edc929f0e644a74299880e0a62193c001064d2a461be9176900f0e944034959873e4f7a1e9c3d312b12a2e3028a1f0fc11ca6181872894ff09146d7486d85a221b2533c12f06b9298684689450c61275e0ed81d713ad29260ec81db0f9610641eb4a4188460f5a51ec1d703aa084642a8211044e3f0a51bc4032816366218ec37f05de0c72160c1d703b20b02515c6b90121274e06880cf13a5285e28a9336942b0b5c4364a1182fa154a507c2d101a24e42504caad14720e1451b49ff85be0b6c50049fd838627724fcd46504e927d6054886d943a033443649f1873e3a1a4f5c87505410b0621182c093b7076c0ea83f50669275e1cf8372937f1fcc5204913a826187a47dc16f0b0120860ed81d510411d4e0d3875291eb14943ce48f18dc21aba3a9c7530fd626640e18acf13fa27d202ac3ff00aa35f23d0c7eb0fe22b2a3a9cac90fe6069c4df4685859e10b229fc18f0a7d0b0637982c08a7f1f2c21292b488671fcc3f88abc882f14543d043378bfe220a01bc337006e105420b8a7f293d0cde01b84330d0a0ee40ed81d507460cdc19a816f0a7e075c1a487b704e91a1629f8433006e105420984190772191432681db03aa1e0c3428a111462244c3a983a102de0cd23a9c1d707420d22342c4330742193401b8419082619143c1853f086610541dc81db03aa0cd43428752869323c447a8349224d23d61a789db235d23c68f889db225d1d4e0eb81d50ea628ac0fa9147237e46bc1a5822b224205c47e047538ea60e248f84685806e193420c84130c8a1e0c29f841503ae23c41668685141d23c60eb81d514561d4c1c491cf042245f229fc0370826106453387e90392296a219c037082a104c31e864d03aa14fc219874511e227fc51b8a17059a077c8b548f1806e105420c88f1149223d450848f18c7a19342198745006e106420986450f0614fc20a81d511e227e450a8a2b03be1d4c8d648f18c7a19343a281d703ea46f48f182cd0ea6283a219c037083206a421989d7006e105420c88f111ea2922478c1a9006e105447d89d7035223c454a49d7835200dc209841914ce1fa452d491385a2266247dc7e9144923d651888f183ae075416681f503be451a2a0c1c9144914fe29f8037082a104c20c83fd0a8206244788a491422299c51883e704860bbc3ff8849143a2662478c7e90a7d150629f80370832105c3f489f48a7f14fc0d48037082a104c20b83fd141227ac52d8a251482090c17783e70312020c41d8541038a26fa2a0cd7d131914fe01b8a8b11e210642098415082e1504398853e8a8323d40c489130c3a193432287830e560ff40eb801b004a291c5658a2b05de506c4248541199623ec0b68ab5028e1d5c7219125052244ba47dc5e307920f1c293939f06b317fc1ac48f18832105447d88f11995244e5308731146d23ee32486450a3e1be438a48f593e21cc44eb48f188321502189c51d1bd900de0e48313006e1f2c45ec541157a1f9c56245418fde1fa4565453f8fce2922189c53f006e1f2c0d48313086728443f48a08862700dc2a081d703aa0c4c3668181117a23c447a821b1c9d0c4e01b853f0352150418987bb08661f2c0ea88fb1492077c72982db133123ee0ea87e90fae29040ef8e6f0df639ca2a0c037078210e229fc037078214fa219c1d703aa3b2c73c82111d450c4e0eb81d506263aec72982171cf90c4e0eb81d5122623ec73540378626076400d81db086600da189c54106262a446918a3d141d2a460eb81d504e928f63f781c914110c4e2a08a3d0626075c0ea827507e60fbc9d98a911a471ae4009801b012100de1eb818d276600da548c63d0c9a07543a287d1138b271412f825d22d52716829825b20c115061898a3d07de10cc2a08d290c7a19343a281d703aa2a2c325454188660fcc1f781d70026075401081a91a52282413a80c712d22a4469187d10fd227143258a110e021502694c3f3002600846ab80c71a51355e0eb81d504be09746ab4d2983ae0754691825b10aa08648234d2383ae0754621d0551eee08548244a3d83b2076c69183d68c3b34a451e872f148d0c4e02792b506261872325c64b188646f410a8fe692e345e48f6825920c918761f781d703aa10cc13a89711ab6004c00d81d512d205d404881df0c3a072425d800312ea26341c0861722e9356e1f7843312e207540eb827503b23ef437d82c112d225ac0ef82cd1aaf3ec442a8d53843e451a6a7c8551a6b3f5c10a91ae9a531cc439a8aa88627013c95a83131523070453f43138026006c69483130e0e147404881d703aa203a189c3f30026008406381d703aa0c4c21989c5209241541099056938b075c0ea82fd01f23f5c7d882131f810c4e2198013003602441f98021018e0fbc31e864d02f6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x15942b091308ebb297c66647538496029a363c6c71fe208548ba46c78426087c7dc464fa2a208ac8e2404d809a2522326d131226e1584899464b8e3a1e4c96f401380262a2a324c01319dd002600980088c8b004c419463d8026275230ec013143d171e00989d087a3004c1e8402d802600b22ddc013272516e60098e048a83004c4c8453f8026262a26ec0131309134e009875c875f004c1d744338026134a1b9c013129d0d260098946862f004c4a042c980261372160c013117d0a2e009893e83b7004c49941d9802624c20ebc0131255058e00981628267004c09941d58026249a09cc013027106a6009892082f3004c47e40df8026193a014c013005102d602880b4812f04d4032c3130b8a094a00dc6e70f31004e009801a806f0a2c10d82272125004e0098aa7006d009610c82251f5d006e00d802512d2004c0ec81d512f627fc16a8a1905821e840d486df2519009600d802505a601943f98a24804b006c012806580260b0404b402594320b544bd401b80ca037c00d8337012d006e18b80df004a006c322801303ae075413a86b926121db447d40df80ca191400d92e90026075c0ea827502f2076c18b8373012e037c35c82c906910dce35c8969069329ac2358a72862f10cc0d387a083b70094009817b10a905e600981d703aa457c8d9821323c901960be80258026075c00d802503aa01941a48373012e037c0ed83b9058e05b4817831702f21eec40743178026075c0ea82750f6e0cec504915b22160c5c8f441db81be004c0ed8a0902ee05d442a41db83b607541d2833486e70d240d483a5069206a4032801303ae006c01281db03aa09d419a833b07721edc1b988830c0617fc0b6434980ca004c322863d03ae075421987a102ee09d41a485bb1aae18742e3916a8693004c0eb81d504ea16ec19d406580ca07540eb801313f1019600981d703aa01948b191b7042a084c7ef818123d1019600981d703aa019487f9109042a084c7ce81812215019600981d50a82445c1a4806522d61ef42dd40658216191431e853d0f4601943dd85b880cb075400981d7228e0194374916d0d1e1c743b1434983aa004c8ad83490f620cec8b583150a7d15062a08349062f075419d85c7062e1e8c29fc53f0352291a1a4c01303ae16ec3db8377069229344b487f314b516ee322863d0c9a16ea2e3c01303ae46f410991ee8a83004c322863d03ae19340ea81810a82192c3de85bb88661e846ab87428a83191431e83170a7a1e8c2a085b988661e846ab8aa88a8315041d289690a7d15061d28a388a7f26fc51c44358bfe4ba206fc41f01bd0fce8d283f323ba085481443f3845e085c7e742c98fe61b1a06fc76f13ad00861ed8a368027037c010801305ce025c3f58753032a272206fc02100260b94173897b14022a1c06f8a7b12ca35f441d928f065227f206fc01305ce28f4010c01303b2075c37984230592006c010856d01c1004e00982e907e61f2c06f841f086a069c2198289a49a072a06fc3f301be075c0ea84250c121f8c56081b90e06500c0bb833081bf004c174828912d20fcc00982e90c92191431e81d70c9a25ec50c8a4d03ea16e42198a810a8218041c483f50a7e037c4ee80cd215a06047c4817d01122084535896b0e8516e600982e9143229340fa897b07e61924322863d03ae19340ea85b907ea14fc06f89dd019a424c51583a5215916e600982e907e606a42dc842505130a240e545b980260ba450c897b07e61f2c00d81d5004210d40e580e30fc612a4a0180d10e0605dc9764541941228e431e81d70c9a2a043a283a90e62473221ac18d07f24ad21f9c01305d20fca144c0c50dbe0a221f9c3f3161a25ea1f9c09707e61fac50c87a10352071c0e189ad13ba373c1d2884913de276a1f9c09712d22a1a04bca3d2635004e32486450c7a075c32688f105d610dc2188435002606340de92b501be274c6de8ac90426371a009c01307e60bac21a8431086e18f40eb801b0c9a076c0ea8541256a17344028097012205ec4ba88bd141a440c189874a8a830bac0098021018e10c421a85b9086e0fcc2a086490c8a075c00d85cb01c61be42dd87090e1a13aa2ddc5c715963a5414d8ddc8b7316e42dd92b492eb0724175454194621fa42a043f385d610d447886490c8a18f4009864d00420fcc524853f018e037c4c689a312e9263617584351492170c9a0864d0c7a1924322853f01be004c01083f3018e10dc47882cb03ae07544c689cd019a36ec6db82131b8926363708243131a1abc4ce498d816625d64e98d888f431e8454087e7150d25ae2ef8ab292d3071c3a94965838e26b2478c96912d60fac478897b0fe61fc43f5898d1326266469a88b512ca25d40c480d71ece4602478c96b12d2090c1658431086a29dc4cc8a490a7e170c4b288f125f129de3f48a769a6b06fc3a94a2b83ae004c00d822d0456084c85b8a2b1f110fce0c683f314912b2e5658ee704263a72144c1d903aa0fe41444a7783922632219ca77086629ea51ec7f30fd22a1a42ac1d703aa215451e8d348fbb1f1c38187dc932f4f2ca0c87dc8d871c5c361871883cb07944cb4d6b860250526b4c06b20f1359e3b4830306e9359630f817d2339358e35a90d89ab70b949594d578c02177c55986ba9a53042c1a5814c9a47178c75c93ee99df4e141cf876f0dd6) (q (ReplayFast.packedGroup 6 0x18543f689ed03121f945528963156217dc5228849003a162454986b9134e22ca4b1c5d10c2a1f9455285d90fda27b44a78a07158d253e2e8861512ca174430a81c5138122ce6cc8a5c8fdb174430a81bb13811f962e886151382261430a85d1131e18542e889c1038a29f44a78855152506e63038163037118563f2861500391f9645989c7003a184445987e51376161c2c689b713661fa43f989cb135e0e9ca628d590e7a26ac219899e8fcb22cc00e861712c626bc3f689cb0eda0b1c30287e5205e0ff44d2899d133d258e459801d0c2e07044cf81891282258a4d5c441087a1d3c3b789ab028e36644bed33d0ae125b635c87c70a7e4d12060c457106502ee05d80c1005122ce3f485d5003a071445989dd03121fcc4be894113de25f2459c1bb038a27544b687f3116525b64b685f10baa062445e8849143a1fcc5388a891436165421182c7150528668c08a1a94131bac16448b3838a22ca500ca01156e16545504a018b1e161c55548c58b1e163454c89e108662a5a42ac51d10a922ce53a858714e1007600e87e9003a231445949fd838a29f2462c5d1038a259200ec8b3003a23143f987ef038a2a0a462c5d1157e0714154c7f114f9007600e85d113fa28041548ab10f2a29f2154c5d50552110421f89890bda14544628619144623fc2b688950312279a154c5d5088210f421f86050eda1e54a12891d205e286c37089df0bda035c0c482a90a1928062e88a010fe6263a503c1890c0a174421e843f284a247451386e10bf6035c45e88c70a1928063f983e10ba22ac401586051486008c4f68403126a509452e8a2706fe0b5c77e49ff887a10fc2f6850493fb22cc2e88ac7038a1fcc54449db8be2429c50e49d78dde2472459c5d1138222cc3f989ae916717444e0801d137622cc4e58795138f1fbc4e348b38ba21fa44e04507884a461a21dc43d087e17b4283401d887627f44d7801d0382267a00ec43b13fa26bc4ed85d1138217ac0d28189003a272c45989d706be22f41d3813f028e1d3c42489ab08260dd41dd93db12c60b9c71f89a4803b062421d89db0ba227042f5801d0e9e0d7a00ec43b13fa26bc20c89db0ba227042f587df0dc2007428a896293fb174421d87f31381276e21d85d10baa2702471c3a71ab110ee47185eb087607144ed896d031210fc22085d5112624040e287f30c3227be287851710aa29b24edc1c513b6238a21dc8e3087627760e289db837627563f989de887710ec471493f9df223fa21dc1890bd6175446f835f027e051c3a7893f0fe60714538843b147524fe0c4843f088217542d88851038a1fcc4be8a4f143a24fa471c5d1131e17444ea85f50bee2b1c47189ec93ab17440e28a7d0fe21fac55f8ac711c627b40c4802b148610ec5528a670c92282c52e889985ba008221dc43b088210fc2ec8735113126160dd89ec803b10f421f801d0a0925b63f9897c92cb1fac53e48c5887a10fc28a80d10c32231428348e38fc61b84817874f0ba2110421e843f0ada289c2f9856911c6202c28680d1131d0d5e0fa83569167267c4e38189116524fe40f8a1a8ba325940e4896d12ca07244be893f15121744536851313aa2a1450d435f888210f41af493f930a259449f4985839225940e189df08220cdc4b28a750bea061c220843f130922ce220843d087e17d43a888b293af17d446f49d5881a26724a0c441087a10fc06785fb1281274e26580de93a310bc2ee9184939b07044fb48df888210f446f49bf802e11ca4c8c5ff275923962fb88e492cb178428f81a7110617a430189bf0ba2264420189cd13a2071c1f089651365273628987eb139925962ee896493231fac4c8494f8a26253a4e8c94f13c1268e23893a5134527364fb894f8806253a4e4c6a1067d26fe3f5899a929f033c4a749ad8e9e15a21afc8bd06bd268e3778344933b035c4a745d18a4217424bdc7330f3917464bd87eb0ba1266641e8ed893271b3438745d18ba217844c8d33f229a27da0b5c2fb02d5262e17d8397140d237e45e88df0ad525ee0e485d112db070c4ef494f887a10fc2fd92ff035d24ce0c48441087e16c442881ac8ba3253c2fd897b0c020624220843f0ba2224c4248da712662a144b645d18ba22aca4bdc5fb038e253c20187eb0312110421f899b12f6272a4a7c98b039225f44a78a89131b18044b4494f8312110421f84110bfa29144a7498b93160724538498b8bbe262c290861f0c020724544498b882217f40c48441087e072449f898592fa25ee2ee90a71bd125d63bf858092d3178455949658312110421f85b110a221140d780ef0339253e4248de8928f13340994941a6a2225a472c1470ad623944288d98927f071c0e489ae91334e6c44c49338a4210fc0c489330bf6110444985dd0ba2291406b843d0c3e16f42df860123022134405850d0dce272c5948aae926721248c049318c0e4ec2496c3ef26cd249e6d287f3124e36921d7c3af037124ae3f88a5484df00ac59d413b9aaa04ec1fb926504de0cd2493c7e90fde3472490c7ef167923f659d88fb8fe22d4a478c24507760c041418d5b009200a245fc40703ea0b5414e48bd887e1104449485588ae178c097862900ca36d4295852903aa02ec31e86b3098d20ce35c851d098d208603b892c900b458466c87351a6d1f6e15d809d0fb51e8636f85c88ec7) (ReplayFast.packedGroup 6 0xbbc661812d074a0fdc71449c7887e326c68983531812287494788ff019a10342f885d50a2a024c30c80810396344c5338d451d1e342c2c98d030d722834419929b28b90d4e21f83531a2627063f78d1486a7344c64d80d10a2a22cc817924d0fc610cc3a78ce30dc2101c0dd8ba713820df41d28cc303ea0d4a4e0c6b503ea0a844388877107a20342178105022202043e494830cee4bb24ddc1f50542184c370874f10cd02660678098936f3a6c4d9d3e3286509c65c081f5173509ae135827107ad26be0e28b80935737a461249a78f9a4c7a4d2c4050806309201ac349205d007600e803482270074089400b803a002a479c01d11e518ce00e8632900700744014759803a1d624cfc7eb178526664cc8848933b16f442d47ed85d21fb24cdc37d12a111061f88440932b176439a9416865f132427542358a4208d2162c421031e1b7c1fa824505ca2a7c1978e4d088e030c0ec8a9d0589146e28d933e93274a1c35e498fa4ea04024c4c2d10035261625e86a11bf525de225854292cf0b9453f496587fe323a4b1c401196122f645e88b2929f15b4459494185ae10041218d7510f124ce17793aa91e31d1c90b48598fd2216246fc6e1132523161748582917b108c37982e5257a09143f784df1a2a1a8c3b78e8291671fa43f98d16912f2d945f48a0f17ad21663f78d408fdb1b7c9a247e585aa0b6c61a4727851623c2147c84910961ffc444828e887f10fc0d38b510fd62ce40e4843e8bf30ba49e7443f969a1fa43f987ef16a22ce45a785f9087e2bfa2fccb4d0fe62ce40e08b4d0fd22d443f98b390fde2d3c5768679162210342fc467988321bcc17384df270a4f3c3b58631877a3a0a2fccaed2302035c12182cd109a1abc43a86e1053a4e140fa8b2c8be71ad43874505848a108c37982e509be4af40f187270d460a2c6ad43698de625bc21182e5257a397c26f87cb07e20da47344127824e094a220c2e927b510fe17483f1087b0e9c127443b8d4218c21afc52d01bd0aa630283b9077e4be4a1d8012803b141415485ed0bf210ec00e85d7030e10f4375934110ce18143a7843f0fde2adc1af86171282265221fc5050bf24d043028505055217b421d87ef156e19e44f9443d8be617e4282841900260aa42f6843b003a175c0c38441087e10f430b87ef0b622adc428867906be27cc3a7918109be28b221ec43d0a0b10ec15487ef0fd22b3221ec2a90bda17cc2fc843b003a175c0c38441087a10fc20c80130fde225c2d88ab71016214433c850513e61b846cc864514c517ce15487ef05521f9430b86110c6e18d42fc843b003a175c0c38441087a10fc3f485f3112e2b34088880b0a0a1b849a088670b7a16cc3028a010aa605e42aa47e5803a0aa42eb8187088210fc3f285ed27ad1f9615485150fde10ec4ca47c18d6e1c622fcc2a90fe610ec15487ef150510ee21d85f90fca007415485d7030e110421f83a713361fb45098d7d0f8220ea3f6c01d0552175c0c38441087e07044a889f713b628ca3f2c7e905511f0644a85f1139917e621d85f905521fa4544443b855217b421d85f90f821f5400e82a90bae061c220843f112a16c447f885110b21fb435a86b9003a0aa42eb87e51b3223144f085110c3121663ca82c713be108c50c47ed803a061c15485d7117a231c21f84410b62214444a88ff10761f946cc89670a2a50cc30c89ff139e16343708f5f13c11f964f38ed513111f0600e82a90bae061c21e843f00461f8c37088bd118e19e42828515131119e600e81870552175c45e88c70fc61b84817874f06be185c4ff4631a5d24cd403b84a8887710ec30ac39f0ede4e1420f84df0dde1bac318861501bd18c635a87c68c2b359c79693ea8c1315043e086b525ea037a21dc01d0bf20fb415485d7030e110421e843f149e1e5452b85eb112a22f441d88c7033a02a430486150c2e10ec28286e10fc625dc06789d88c2b007415485d7087e11040c3879514ae17ac44a88ff06be18643a7850f0a22536c52885bf2699182600e82a90bae10fc22081870bd6225447f8a530b0e186428a89768bf31fcc15445d1874a18c484687410cf21f0c16486eb0db22512286c7710ece037a154c5d105522b1c28689648be700740c38441087e2742286c5d1003a263c2ee85d1087e11041548ac7003a061c28685b110a2070419489ec8a1b174415485f9158d0a5e1778383052d0aa62e882a9084a18242f98a7d0fe21f8497c8abf0e9e1db4370850d15610aa62e889ed0ba217cc53e8403003a17740c38441087e17ec44989331092460451382a90c2a2afa154c5d10be60aa230ac4230ba20b1c558814727da29722f9c01d0bba061c2e88441087e185455f8795156217cc4f685f7112621246cc918114ba4fb451345f38ba2185455f879515621f8c81786e10e9e143600e85dd030e110421e843f0be6225c3f2880b027e399c28646158ba21854558885914ba1fb40e089ec8fdb17dc0a387ec90b3174430a8ab1003a17740c38441087e0e6c0e089ed0bee2254449883b1092263ca168e3f1416254451347ed803a17740c387e50f2e237a3f2c01d0bba061c220843d087e216230ac605003a17740c385d1088210fc0e089ed284a289c8c085fb214d00762e88615138227f430a85d1003a1fc455f401d8ba2185400e894f158d007621f84410ba2))) (q (ReplayFast.packedGroup 6 0xb449849e98eda1efc35c89e8947b10141ff8c0294772dac50e8b86947328e42c98599177528e65d78595176923b630288ec946f14445744a338a4e50f2518c5111639289e5f9859917ed27a629386050eda2a6c51389e8945b175c2e98ba4945715fc513c57b02be413a4edd4310ee2276a512cd111992432c5d64a238d621c047414a1fa8e6060a50dcd011746432c65f49c982b6181c9c689c90af928663a587be88bf117c2614a1386fe2aea4e7c9cf017a00a2505d18116150eb637580df03ce467c38183ac940f1f2c1228a4094030fe401480b90256068a4ffc38b070a2c624eccfef2386086c8f346558e8e51fc4ec872f0a3a1952075d06721b603ac7fb472f8e5e331c39a8d0e8e5f1cc43978cc0916f1d6c9d788b682d70e640b549fd8b6a2a324fbc6cb01bd273e4e7802893eb259c0724139899a04e24f9c94920c6130a4f7c2df05aa32824f6c0d11941279e3978544875f10841d749e18a5a15fa4efd0631f6e15424eed43b0db1276e29385410a1a1184a6549cf923e4ca240fc161103d1f960af89ce817302e43f24281848a0b9414049d9980e165460649d587124eaa3fbc5270bc61fda4e8c7e9181d273e0aa802893971fa43f78b56938f1fa43f78c2a93831fcc3f48b3e935f0ba44d5c41328b1269616486ef10cd267e838920d01da43a24ccc1d90e29253e0898632928f453c6e748f39dca0c4c0328017128d22ce16494bc90c321a41ed840104864daca0d47e5817e00a2093c52b024d0da62b683688cfb026421f867d0fca072416f886090071a8c3c547e58cfa072404c843f05be19f43f2843f150a345c0e18c090652071c4248ba7107a1af40548ca28fcb10fc04c82df133119f604c843f0cfa0d361a682db18ed0d3621f80990cfa0d343f782db18f10d3621f8099069a19f43f282cb0fd2200c16d8c7a9007039c1de83a70de6137c45980aa8cfb0d3404c843f07e2200c16a867d1959200e1a683f110061fa43f7834d07e20264165843f11e60e9c12782d5196123ce16a8cae869b23cc0e58099087e0d3443082dd0fe631da430c2db18b90d364a7818d11e609141fc834d133e1fac69f87cb084621824cfc7f3069b0d344a7c099133e10fa479c099087e267c4d2856d129e23ca4d2c94f1a25267e4cc82d70fe632b24ccc2d51935259604080c092c70f940ce48618a0a0f5a42cc43306a71ad41d28ebc813302640e483528ca307d4430435381320d4c542843f0ca21fac0e188830a3e26940e388591785225e28f823c8ca3345c2f081c31812220c28f84110b7e071c6f48ba7109220f46be86bd18ba02a44c3435381320d4c32881a7112e10fc0e1851f11061fac42cc9ab109220f435e8d7d015231ec32cc6df047919461a980990ca2071c4cf4651813219440e387f1178119461f088b5038e21645cd8b8103862d94786918086a7194404c843f06a62e9c68b8c9b1106147c0e18c091b9e006c4248c5d107a1b7c35e80a9047919460d3809886a7071c04cc353085202621a9c43f0ca202641a98659184223cc0158cd508060f843f88d3d0de64e146f4940b19ed19661a980990ca215b447943538fe60d4a328c0990cb232b41f0843f005633543288c2108024604947889d14dd194632c843f013232b432888f38fd634fa328c02b19aa10041f087f1205e34f43a7876f01a233dc1bf8650917b11840548d22912f10144b148598802259232cc7f3013310fc04c835305ce21640158cd5112e31dc0e28bbf1afa02cc41d8841251e209c45e8d3d0e621f9c1028d3f0d9a15b43798c210e2a033c32c48bd887e070461080cf02ce19e469f489790b20fc433ec0e71a7a07041b4867c90b310fc44b81c50a2a10fc45e87ef10b22f0463c856d2722033c61148bd887e07043f486791786309463d80b3019e264a459d38510a61dac704489787e2200e07381c106d221623c7c2e307423c1237ac80311e50d4e68989c11a26026421f894f181217c445984df284a1bcc9c2876b0eca14540678ce303aa4afc2048a35015208f428e80891a050d3645e8d12813310fc1a9809903820d346568d3d184203343f38d3f0832039437a839b19ee4ab40fa843721551bd68c08849107a1bd40e28e9e8deb0fc4174824f0cfb1f9c69f434d887e0d341d0839b0cfa1fbc6578c2318f2335c67c8189081a273a33ec43f05d21fbc42c8caf184633e420c92ad1cfd0d3621f834d0fde32bc33e81c5178119f6611878f18f10d361f882e9049e216204cc43f074e02640158cad19aa0f9c0e08c21019a19f463b8243038a2efc6be883b251e0d3474d8dcf19ee17a44768d3e8cfb0fc436f82e9038a10e41278bbf078a34fc138c2871332373a04cc3a7087e17540e087e9139609c437a8c35013219f237ac5150de91e3e4d98a1c8deb1bd4612878f18f51bd60ca89c70baa0e9c04c8897120e103450e8093109221344258081107a21d4444842f0222060c09f80891376319c37a8c5084e326bc1d389cb038a2f0c5b28b71081a033450e8243109a1e6443a86e1053a4e1413849cf943a27361f582432821272e1f886df05d21fb412784391a5632c461283c50a2e27d414349c78be2225a1a9cd13138210fc64d8d1306a6302450e884d10ea2124434883d019a10340c489c718ba0fac121943305461ffc5d386e105da179c459938519c6) (q (ReplayFast.packedGroup 6 0x2c52363c01f05d20fc412783a1038a0df449a879500861fbc5a48b3115b62aec59146118fde2bc22e4c9f1233108768c08af283ff02e40d094148087007c10e80430f420ab40e0936f00ee07fa139c1ff00ee4a9c9b785c883ff25440bb83f105c626ac3c78415048a1604139932303fd0ab64a8841505c609141f8934309361a7c8b98a5f0f1e26ac74589250b0200640ffd457263a0f5a009c6eb0025010e4ba804282371fbc08d40438d8e087400f83f100860ab436f851d0e321c5425984b909d2030c05e89af06061f940ff42ad80861b1c00f83f10dbe14745348719018602f435989af04121f941e389cf0a5e246c4a48f19050605f451d40438d8e087400f82ad06061b7c1f889ab008605d438c8715210207fa181c3f10302093a156c6c7043a007c0e086df07e226ac53e82ad049e298a156c6df07e226ac53e82ad038a0e840be83030a4e178c2a984d925dd0c0e28783030e025014531430385263fcc3088a390fde033c18147278bc611842a942ad8e321c5434986bb0cda1c9a152d0c701e63f7a0ffc1ff0b01010e36f82ad07e226ac0c0817502f610e41278f190b020f0c1e281ff050e1c4426c82a500863c5253ec20927961a6438842f785ee087c8594a7b82ea05eca0a89ce94c71fbc08d80890fd2298a53bc7e9196d298e65b8d6119fd136e26d8580944f03440678bec92eb007c0e080e48e4f145417e4303944e30542058c1c8027106400941ffa56e1a6c9de405382de05d402987e4829307fc181814907ad0c0e18182010e4d24f649e919902c225d21b2c7cb06c928ee1e5810f123d112690684492451289631c92ba927f0e8498c42ad855a522c1424823a1a6479c0788fee8a5b483c80c80f121d5136e296878280830114020855289a301b403893b0878f11bc03f4165817206840b28d6a843b007c1f8944b0d8e007c531821d078e0f2635a83f108720f1438387011e320a1c529933126310f1e00f86c707e2298c9ed821d233210e41e283c3079213743db8f19050e4c6419c817b078d0f2610e86b9144a007c36383f114c64f6c8cc83c78a2a141a10ec01f0fda007c36383f1043a298c0e087c709ba3c64072871908720f1414384d1015201241fe83c9078e0f0c9ed879509b202f426d87e50ae6208c29388070aa64ec4088817b0bd2175449f8a3b0fd229ce06780d117dd28ee1e78f95041e3e4249fc7e9199e28ec5db8c17035e4f8ca3148238f8e137438886e10e32143c3a785d52332208c16a86550c3a27742c985f1127e186251dc0d1194d27669928286904b1f240da8275011e3eda411c1b50102041c5398823104a18449478957107a1f6435e8a3a8a0f27648ed82310a0d29ce8f49213044246da536d01720e203dc9064a63874e007a52fc7cd0516111a363c2e9003d143628685410f850d0e3e383430f91193e001864f1fde08548e1464f845653421d6c3ad0d8e193a52dca5b0a7214ec0bd911094b7491c0bd853d221d29260018a49045a084c8ec4a49a456085c8e145c985c609141f893c10b91290e22c84bc944b05d4840858093bb1fa45f749218fd2305a3eec5f1105e28722afd29b0abd19563f48ca68c3b1fa4655450784323f221d6c6c71f950d0e33b850c843b071400f41e79fba3f2410e9018814f00a405c80a6805b1434a2b8e46803f007c01681638fe62482016c01f005a4cc44e0876d14be296a016c01f13821814a1289d700461db41638a47078a27a43ee87f316362c2c5738b3715ae0d0c865401f8c1a195474781cb0c1a00b449386550fe60fd43029425148e24d436f87e3205e241428387770c3a007c97b81e702c64ddc5218dff0dde0eb232ac60d0caa072c32a802d0fe609243068927126a1814a128507003e4bdc0b1872f0fde339c5d58d0f05de0e049ea41638a0e063c30287cb0a4e178c2e784cd0052058c03b93b08cab00b430689270c0a50943f985ab01a214540dd80e514ce1d1c397865521e920363f78c0c85330a6445f461383ea184a2d5c7ef193d09263f78cc682d70344150402d8fd218342d5816b1b1e00b20b5c5ab14c61fcc28a860d1d1e2eb40e583a523220fd436f816b058a33a44f68ca11492466428689ef03ea092436c89930dc202a4150828710ee1c14381880d2386476411b81048b5718342d58a6713ba072a2d5c7f314c629bc28a8a25175a16ac35c895914e5289653187f30bda14542ea835d12ce32845128c0f13ea2874095812102f64a3c4e788ff0c32529428e86b908de1312512ca630fe629b2205c5d70b26102a2d5ca6f175a17745128d11294a20f439a879d120216ac30c4a7592b21ae445b4a739a2233a4538c2ef070249ca537c7e9199129b60ca92c294d7128c24b8ffa93bb178c293818f0c0e27740ad89da94bb0e2c2018a5c94c7183430280230eda0b1c1e287dd039527a62a089e88fbb0d746d7817d0fb9297e35a873f0f7d297616b8e151439290e16286df148651fa52dc9d7148e037a52bc0cf01a22f8a52ac6052849294e36f86d90e22294635880de949f1c5c38a86b1051529361698b1694934e34296815b0b0227f436f83a50f861f1c39f86b90d624c3c06f800d0db2119c3809282948f09248804a438a3a0fd40f384590d6e4ddc6ff84c694831a8434a84c4805b178c29381cb031e181c4ee8527026a056c9c692eb10b6) (ReplayFast.packedGroup 6 0x1fcc3d78ca30cfa1e2442c81bb0cae28b414c8c790dbe025a14ccca705c60a640b14cab895205dc8e242998bae28e406884170eaa0a6447f4ca78bd62cf45d5851501a22a0c47f86df25c2237404b8d0708d6142c54a86e10b5a329a516c65703762164651867d28fa1fbc51685eb167a339c5d58d0f0a2a03440c385250c3223fc43788dd112a0b540fa82a10dc213fc653c9ad1bb51e260e08ca68caf0bec1cb81590cae1e2478f84a8994f1fcc3d7885903760ab2651c0230376070400f82ad85c61fbc1568b3c925b1adc76847c18a3a1f02364c6c91259324e47f8416991f1fbc6304c7b8a02268263cd4970b1e163468347af8f5e070462a4abd8eaa2cca14cc88510de0b541c482991579315630689268f5f07043f98c550fd231e400f83f50f5e2a1c67487411a22161c59f85d713da105c47f886f05aa07d462382a101121b8468486b91ebd1e2e520878a98f3315459f8a0f18c5319e5638a0f138131560e081bb155d31462c3858d1a01311e28a80d11442105a3a8c7510eae2cc22e5c5cb1b9928161688a04986b145c30c44f389e616c2612c58719a52e3e5c7858d17152e365c785871719308e1fa8740848f091c9944c2198e6164c63549778e5625da561cc751afa2ef2502c24314091ebe1fa83a5031e107417d87af1586391c0eb4c1d91fe11aca1548078ed24bd23a0c3a50e82201ca6087c30f920bfc358878a982b2b1c5078abe980304441ae49418dc22502429c6f310a52fce2b689268efb1df43bc81d513a52fa620693c297af332c9bd866f0e212f0e9fd93470e21223e3a6888e9373000c9fd89b89783088c8494bbb828e498c721430f87ce25341874bb58d9a08f25d3c39f0305274e27490f908c2274a508cba71f7e469c111915682db29ac5084011802200340b64ba7974e085c1178fd2974f477c10a902a973f2e7c5d38221046e3f3a5d3d1dd043e40a2535cba714d62c425d3c491093a127c7ff4b9fa4663fd411191c897374064a47848b20112846a5a901693ab077c5ec497b82fa4fdc50848db8d261aea469c69b01bd042e085930886e30eec1b841258602049446d47ab8ffe221c4ea432f8bb625ec3d585250152234c19788948e6708f427481790fc10c8608c873306421eaa5c0ccb503ea33f21adc14706b63662594c79722d9223e49493fb09d9218627484eb08c613340144199907a21840cc487ba7ea4e02313c42926220e4466c437b8c4e0dea40dc2ef103621ec3eb88892755002e447800a8deb0f7c59441f983ee07e437a497ba6fe4f1c3d541318e9e04fc9424123824604c401441d3a6ba336a0e8c5250b1625ea041c1d103a6020a4f3c52513cd2dd62928a4496e3051c89f49d98d620a2c4ec476b8de6137c3b58e8296a30b7c7844b4f8bbe15524aec95d1b312d3644e8b3896931ad436e8718967310041698f088f3b1cd43ce4a5994b211c2596c2ef12c12ca6865838b23292b2e56588489647004ca02491188020dfc17789110d092c4692292690932406252cc9c302151a76a5483cf14b1042e34e93af05850076085801c940f06341fc8a06961b1db41a24aff8d6a037a576c5150fb92ba620492848d3f18d4377864488870b9c37984428d0b0f7420086848b434e142d0869f01b12b6e3f78b22823b0fc408e4acd88d6337a53cc7ef1925243e1668a78888702ac487844293f71fa44fd495d909e257482f4acb907a253454e4ac98de64e1473445058a0a281a555cd99189525261e583bd06710ed61da831887ab2524142437386e60f545554ac78fd21fcc631449b88224a3c4ab81b702ce04fc064934309361b8449287d9a7c21f62132c2db04c92b063f48af2957f1fcc5574ab78fd24c02559c7e916492ac63f48b32923f1bc448f420384060b0a0a4c001029127463f989d0955f1fa45d64aab87320f42554c7e915b92a9e4658a82954b1fbc5f64a778fde29da550c7ef15b52a7e3f78b02953b0fb4a6186bd022202a419c93e5050d2a6e3f78bda95331fbc6004a978fde2dd2549c7ef173d2a363f78cfe95171fbc6234a898fde3152539c7ef19b927ee3f78bc89087061c421942c939f1dd41ce8d588d3f1a7c796491f8d661c5a439ca73139d0c0e1748302814f247c05345c58bd627ea13cc5c510e500de01b8278934b18fc4d2413b879604ea496c413125928f62018a3c950f007c33e4a298f6e28a22e3c41b0b8d1c8633a872093f7174c4fd48738b6e21ca502c3e914090f461fa83d09507175c30c49e993d22472540c7e91a1129fe3f48ce893d3275c37589e894731fbc673402d8eea00b23c7c7e919410f263f48d1085c71fbc5d542ad941e3182139d3310e7e037a021c3e72711007e00f83f100860b8c20a843903821e3c1d38273055905261228148860b0c147454043803e28e41e4852705d2010c1f889cb0c0a4d04127801302fa1c9a51cc01f07920704174804307e21e541d38441279e0f0c40380e50b9228e43f48b17164a2ccc531c3811c3128ee3f48b4494731fa44e7cb1701ae2bca4bac7ef16611b1e3f78b148793010c36389cb0fd2007c4ba83a107e20ba44d585c9038203943638043162e2bcc59981f501ae42d485590ad0c2e08cc85983c9216d25d600f83f105d226ac3638043038a1fa4592897507022cca4bacb3316962c9455d8adc843b087458b491b81ae)))) (q (q (ReplayFast.packedGroup 6 0x10ac90a4b6396ca161c5b14c5d80ea2e62626c87f18930f8c0ef8c2c986b249440743b5876a0982619c2db071e3b22616c381063530861dc93a8981310442068ca082a7017c8658c98824b054c0924bed85de386c6cc4b9585de0e0c9e94b8b83be2e5258ec6f3284a16f42d988b30d6a50fc38849db8de63aa45f68667116527261d383ae8afb2e2c58e9433187d14ae75c92ea875f358c219415b8bc615542ab852b08c60eba06dc5270c0e056c2be8421230e272403b80db1811132e2f1818f0c0e056c293857d275a276c3e784cb0ae530260998252980744fc937856324ad232e465896297df0b6c56e4b6d83be2db2561c38517411b2e1e986ca9367012c11e45cd8fe631822e5c5cd0b95020e4d98e3e803b252c4a9928f251606b49478189035e020c00e4a4b825a0fdc0c682fb08362b0c5254afb98b6161c62e4aab95563172518cafd14622bec2c38795087d2fb63798714903f0fbc1d093048b331dd440f4595984216542cc4be78b0e163c6394bdf85b6040a5ccc92508f21a64262469d924a1a7423c4123a20607b49ca40dd81b6037409194828b8f31340598b9883b7076417d83990b8e076c0ea8a8187a6398a1e4c7f30791298628b831285571ae415546a396d62bcca168bdc80630fa401894b28d3b1a8c2c044e58fe62a02189c3131505134e0ec8a6088bb171c39f873b09a60f4c0ea81d91cc50f3e2f194cb299a139429481d4841f52a434e83cf041e11725edc48924b12dfe2788a4496f3409c7d4856720150a96a3d82a5294d2c0e2da93d89587365c26949998a3a247c0ea87c113312abe89e8567249d080e3788202939f0fa42eb819a89b7136c2be46ef8fd2300a1d1c4190b063ad41d188670dd61bbc3818d1f01bd265e370895c931719f4156caaf055a017c14c898b0fd20e840e2801f132e1fdc58180e50baa10342f88873035e212441e894d07da10bc4e78b0516962dfc2c9853d168a1f4c35c851d0d9a427c04c49cf8742071400f89970fee2c0c2f8840d035e212441e86bd01524a3c47f85d515da50cc561861715a631b44e7851d1ab225b462b877105964afc10482f69607007c4cb840d0be22aa474d80cd109a4a3c43a88ff0fd217545de8b7715a60b449c08bb70dc226de35c851d16f235624cbc5f113f62adc4db89ca9317007c1d083ef0f2a18144c59341049e265c07286e10e0a0b2c5ed87ef0f322c0a5edc40d0be2033428a8a35100202a417bc08105ed2e1e16889068b3316646324a8d8fd22a32417c5f1230214444174b858fde1fa469d4b7f9396039400f85f103121fa4439821d160a4a3c12183eb11fe18642888b45139e25b459990d505960b825bcc53f0e1d2c3e1689380955f0ab402f8299155d2c1e35887030e12398c06f4aaf955e007c3ca81c50fd22f745b58a0f15e52abe00f81c50fde18445ed8a0f16d1298638a8717101b1ac40ea42ad8cfa203402f87f314c20ab43178a8718ce2aba156ca870fe60ab2553c243059a4fca530ca61150e2a9a565c5170fb92a9e2f383f70c5e2b1c5658617025a2a9c4e04acb8c5e460494788ff0baa105c4e04a61950e1fcc2f38c8f0baa29841fb8617025a058c553c1a3015221b2530d181251e23fc20b816294632bf42ca8b02908f0274014480d853220343f98c08901b1b7431789d08dbb1fcc40646438d6a1efa04cd181109220f4321879880bf017c3f98c8301322c1c1d3829917be1fa464481c5023a2de461685ef819e14541fec2db2721026602f87ef190d017e02f83a505321b741f78099108e110417488c5003e2a1c0e283c3078a0ff42f78741154e1fa45f78c95170e36640a38aca908f211c530861c908f211c3f48c3a908f1fa44ee88470be2175458b8d7d107a2114480895515a628c432a4ad38b2630d2518cb1707da1754a62872b0fa61b349a282cb10e63122423c1c50ce71fa45c340998dba017c20c88c50dba017c20c8583059607143ca82990baa026442385d10b422b4c3398c33161e32340598409146919ce0c480990bd617542c385250ce652545848849109610240a38a451012043427889a08ce728c43398c2e946317545184ad395a62dfc5bd858714631454461c409028e0432423c5eb17962d6c57085d11afa2f9c4618a308dbb017c14c85d50fe61fa45f18ca10ba218bc64c8c9b170a161c5f185f116161b744234b85827e051c06c8c8a8c5f0e944eb862f123a1bac1394b158eda356202fc5ab05321fbc5f683a100be047453b405f962a0e841f78c39038a2e140598a77049e0b2c06785151325007602f801d0335312628a93908ce714543394aa78bae174c5bf478f8fe61e3a316c4571dca4f9431648d98fde2e12423c1ab108e105a2d5c7f30b55230e28a8ae090b3145458546dd94ae2c2a14cc2990fe61b740e08c828dbb07043c788590b5514265c2943318710c4e465943285330a643f98c4905321fcc0e0824905321fcc55381c11946145406881bb17122a1c2f587e30dc249342198cb90dba0b540fa82a110ee23644618a830a12142c2c384c9197e0c4c6604ca3838229ba553c2990fe62a9c624c1c116352a9e14c87f3037607045534c258b1e30925c9c7ef17252a9e61e8a0f171129ce3f48a72836b09d484c81b49463161c5534a2d8fd2333a3d7c7e917291e263f48c488caf145451842998382) (q (ReplayFast.packedGroup 6 0x212441e87ef0a11202e37085f11d3610340668849109a4a3c41e887511fe2c3c2ea8515082e278c2648a9707ca067405484370b2b09ac04a8e6d0b291ade1838c830c6229e46cc875f109220f428446318bae17c41838e9b01062124947883d11fe105c3f78be70b1a19bc63545c7802a106495680e50b5600441708307150e0ba408e830319060df40be81770b8e29e40a394530e9e1454067886705261c0484545c787ca175c2f88e9b019a212441e90cb033a02a493f8a690b1e0c1c5dd8037052633d483187070a5516ae008801505c22da420c85ab023a2a6c5078aa509be1bcc173930510a60ef477a45ab802200542f6851505c22da418385ab09be509452a8e690b7a16cc54d831312f630622d5ca99083203949568aa5141e3ce41748a9a8023185400a89a50832004437982e70c6210f2008c015074e16ac00a811d01ca1e5433e82e108324ab42e386b70a2a033c00883fd16f5004618381471b32212441e943316da0e0484b9087002207a235bc0e50cfa23e42ea8c2f0812051c1c083550a2a043486990870ac2147493e90d08b8f0b542f6811d1d364a3c47f80cd081a175428a8a35082e2004054858d17760bdc28e85c68b5700543ca82e10baa005408e80e508324ab42d58b5b17962f84a1680b3108220fc435888118921f4413245ab8baa17b418383e701a216ac31b8a0f16c62d7c57f809f03ea392c64446378486034428a841711fe21bc18988bf16bd16ae5318bce85eb061c64442e1838a005600a816305c215b481787e30b561d3c37086eb01a21fcc31b89ad0d6e0bd431480348d6f19f40b1862318f211ac28588c91016202448194790b4e105a31bc163003e06ec6478a0f05c50bd600a82e10fe628e42b6890502c616ac0688515060e0ea416a81f507020bd40fd91c28c531adc28e8a4287ab31e433e81630dba14546698a3885c300540b186dd05c2260c52a867d09be1d3c06785150be20c1c1ea862318f20d5451c8317191e175430c808905b628821eac01502c61b74170898314aa19f4a1285bd09be1d3c06785150be20c1c2ea835514720c5c64782db120e077c17183d50c32240c4138103015214744dc43d5a8fa4e2c9bc8628862f1bcc26f842305ca091472f831703c64a9c1ea87108b530b9495e445b87b60e2c45242e1802a058c36e85f10b563a6c947889d109a202c07280cf0312116c170867d0c6e188c41785a915290b862d58307003e24d464782eb186228e41d483e304860b8485f46378b56058c28a86dd0c1a072c42a947d0baa1f7222dc2d70f4d054e3b687c6802b005400f94290eda24f41af8c3105d60c1c0a9435f923a1bac4eb86050d721ad41af8a2a82a71efc9ba89f8802b185400a87f3265610cc0b5856d120a17541f3867d02a632dc64582d519be0a862c68089188d05ae31a851d1259054e3f186e1205e1d3c21986db135a15b42f58153054216342c38ccd02d6116a150c3810fc61b84817874f086618d431c856d0c32143c42c89db03ea331c1658cab111603244f541538c6e18d447f8901110a20f46638b7d02a60674a3185411179005633e83070bce06ec3f980151592137c37994250dee1d3c3b285bf03aa223c45986b50e1e14749d282a106aa32dc6258acd19be033c0ef808921364abc7da42a1980a333c5e8401583761fcc33e82a117f632dc64585d50a2a00543ee8cdf0b0e215467042a1854216342c38be31776325c42a8c9897c7301442a8c0685432f8c5dd8ae714ae0a825f1cbe310b2334e20481470baa0432150c5eb177607d416a85d50a2a186462388ff011221bc60282a10f821ae43708f5f17a1333e0ef858d298d116e21986b5166a116c59b4ccd88661ad464b8c9908b70ebc22d944882d7331c0fa82d5111621d40b54cc7870224ca661c2df00411e9e1ed838b0f4d08ee1ed823a996f1fcc5934bfb8fe62fea5f1c7f317c522ce37b86cb1165134e393885b0e72134a658c7e917b932be3f48c56994f416ca314ca3957e1bd41e44ca185de090c0ef83812769326e1f38c89859a3222632c1df05de0e04632481b8702206a646c735190d32260ef8243080e0bbc1c093ff0fa24ed2643c58711e932161dd94b097ef1fbc5fb4c8397262a4c5b488d91777035c5dd4b698fde2da25b5c7e916d52e863f48ba094df1fa45fc49db83aa29ba126d3ed13b609343b54aff83be2d62537c7150e321bac57f47df8fd22e2a1c9c7f314dd002e0058392851f36640a3818907b600841bf82ef051d09263f982488f3b14943ce46af84861f7c35749ad887640ba3efc6e109ee26b43ef482f8c4631e441740158bd616344178619002a322a639c7e91942519c67446238fe6188a633c58d02192e2e5c58b768a9f153c5d34a2b8eda28ac48e4bbb83ea2eea1e8c39707a12eee1778381177530ce0ef8c32960f1ad45834bbb88122eea569c5d315a521862f1886086430f941904c6587ca51aa41bc41b106d279e2ec89e6981310a498842e38fe60b8a4f1c5fb13c52a9e2ef8d648f83101c553426b8db61f02000c00104d52d962018c08855b1574156469f8c7e1a7a4d2c6351349262e02f8c8487970c1c4c54247817a091a182c3cb06090a3e203828e8cdf115ca318963022202a43a28d510cde14aa2d6c5ad13591d166a882530a521d12215c42b20ba0974828442ba342) (ReplayFast.packedGroup 6 0x174c2c38654854318dc2d382d708020edc0088abf1946175c1db801102722a1c31b86df0a2a034415045a78fd2169a32ac1bb15da27422d3c5a7076e004409c8637150e17540ca8a67259e0f2428a86538b0e1f722d3c7e9076e004431b851513de00441db8139150e2afc64683c90dbe175431b89ed0543169c0548ee50542139209cc3b7002204e43c7423b86fe08ea318c5eb0c6104e600883b70ca62b1a093c6b90a3a030422b8127097a01c405d934d02724aa2329c655076e004433986530c6e0f8c52e46538caa0edc00886530ce706ec4e846538ca6262431b4653802219540ca8653259e1754121863705a20edc008818916ca28742fc8849251e1b84639830f11fe27c4366867d1016223427246558c6e00441db8c148ca700441db8c548c3b285c4848416876f07141db45538e9a4d840d143b783821b9431b8011074e187433e8a87076e277433987e913e230ec64a90af28650ede4f8863700220edc5b58ba10312103450e82ef10921fa4a0d8b76876f27c431b83b70fd20f942eb81870022118c41d928f143a2f743778243271d118ea1690cb18e90ede3f483e50bae061c4f88011076e2f7435186ef04864e3c41d43b78a4e178c1f285d7030e27c431b80110be2103450e8849109e20f4a16896328c632bc054811105de09542a983b718da118c120851701ca4ca43f281830102194a30ec0110f0e19cc00887870dca18dc2eb8843105e187418b8c870a2e1caca6286549087175c372863700220fc417480130fda1b7c1e28655050e202c05488ca905f00443c389dd0dca0e9c31b87e90bae30eca19883b107a4a3c4808d991016325432a860911e51e1e372863700221e1c2ea882f16d638fc424928f11fe202c42187ed0fd22eda421c94d00221fa4421485385821c3a421cb77177a2edc4ca82d10bf21ae428e88de905f1754008882f00221fa44218083191a307a421cc8d18e91e1e37280110f0e2dac421844117762e82421c63700221e1c5b58e3f251e23fc424840d03121fa45bb85d505a2090c405830f176e1b3447947878dca18dc00885d70f0e20be1f882e900261fb436f83c5050e02a44b1883b107a4a3c4808a1d101624823c3c7e90bae18dc008878717ba38fc424928f107a23fc4b180a9105e2eec62b482f8022175c37283a70c6e18247728c6d1017163420b47878bd6020c50286cd11e6305c2c68a608dcb18dc00889fb14ee1b940e089c68dcb175c0088a1d109220f4a1690cb156e2e1454385d700220c1c50e8849107a19bc08d858d15951b8e55e8b568c8b0e7c0eb87c68c131b541608d270c1118de32286368d8f1ae435bc457130a3562322c0110382270231bc637002207144e04637802218cc424883d1552432c34585d512c602a4a318111251e23fc2f686b70c32191431b8a868d6f143c95485108d171fa45a545118a2228ea322c0110c66212441e8aa90baa258c054946302220f9494788ff109622243228ac1081a06242f68619002219144e589c1074e18dc33e89f115621a2c3e187c70e5617246508381198e07d458287d723961c048e1468b80222ac4322874f198d19163f48b168c6f00444e089cb074e0c1c2ae858d14761ae4a62851d02d64a6c954874a8c671fa410e44a9895205dc3e446258bca1892318c587062517e650e80cd081a21ea08fc409028e047a2d3d28712c511162d985bd20c601342a9435b8486210a1aad0ef21d2158487043178bd61112170c18917d9047e08f85a7021900561f2830703ba418ca678ca6802300440e0801483ef17b45ac8b630c6e2d6a089ca0f179d004600a830705c200442218317015f4a9c22182e7038a171a008c01106aa18440c482e10bda1b1c18d840d035e213443a8849002a0e6c0e28015023a2a7c55083e5107a17540ce80af0486518c43482cd03be0a8c14e82630d16073c0fb86bf02261b44a0d82f30c650d5630a82e18022005417089750c220d5426f8a550e9e19f4a29835b06fa07cc429435580220b8430889750bda1b1c203831b035e213443a83550f822a7a1aac61117762a1a18dc0d70d8d0b8600a841905c20bd6173843d077a1daa170c01508320b8400980110baa1e541d382f50cfa17e4a4a8b0915ea0f9c42483550702077c43f874f25320c6a2fcd181109a21d4424883d01ae10340c48bbb12e62be456a8243059a1af4a31941b0f320c3c14e80af05e61b9437186d103ee253a17acae515c22b7c56883e705e9004e1f885f88023005417080130a1200441738443254e171e4d5937d077a16aa013c0b3004d16aea1285bf0b66137c3bc86f30d3e0754880933b09da19ac3224011802a0b8400880130a12165449a867d060e0e6c2d58515019e18c41fe87ef187116ae284859501ca17b434f88d9152e14540678e9b081a0b44121886d109a1e6440080a910ea1b84040829d2682219c0f985b30b7e1de40ea823d09da24a43c38bfc8b2b2da45528a0f153514261f889ae802716ac00882e1002a004c26f8a5506d21d3c284867c86b70bbc204835a8a13142428a80cf06aa0ff4544450986aa2a4a009c01501ca16ac2f8801105c210643e592ad0b8e1adc33e94050c0a1b8400985091d361034066880b10922134947883d10ea23fc58785d5152e14544f1841707ca067426480a90b2a0334165870505ee2002284ca791daa))) (q (ReplayFast.packedGroup 6 0x20c94788ff0baa0edc5c78416815f026c0808011015e0fbc1d0881f049e04741e5805f0b2a03941658a1d019a1034426928f104e23fc28a8a35020a02a409c85d51016105c2c78be718d604d49724139815228744268875081a03341658243053a07cc10f822305ee1c3486b40af8136040420c801117262fdc0578139023a1424181836905d205f40bb805f01ca4ab406682d5006e0a4c84290c70cda2a1c6128745155904e60088a8a815f00440808bf7016650cc41d8841251e209c50e805f14aa19f46cc80af0fde32f2057c443019214545ef409b81361e5433e81010832004c2148011015e2bdc56f832b0746174402f85a10e9e28c457e840d029e2be2080c0110ada0a62057c09b0f2a19f405785d5134a1e5420c8011035e143c30a813900be04045718a3707463ad40ea86b902d62824387413988320b9c12641018202212c404884d10ea185c2f58419002204e41d185830e9e0b2c13281470ade13e43e0426596561494357413982722c620d7c5eb083200440d78ae315d60cac1d185830b0e149402f85a10e9e0b2c30c824315ca23fc20381f510de237414e829f0a0615a20d7c5eb00220404426928f10ea23fc30c85870c2a2c7c595832b00be04e606b87c0820300446cc813916320cac080413980224fb4080d18100bd02be1d3811d0f2a175400886490ba2272458c8ae3081236640a38849107a0edc32b8c670af9026e0088aa102020fbc1d0881f049e070408e83cb00be0b2c30885ed153e090c206831b015e06bc41d884f139e21dc08887c1053a04e44ba81f305f6523404d4139820204d440f81c10c220c6c008805f081a0e8408e8a9f07de093c16587c1270225d437091a9268225147ad410180222b6a057c61104a210649478d9912ea040405784428203004402f831b04860b341b040dba5c24e3c2d78a94804f3b546d38ce8802318340088027124e040435c80db079227041328abf0376274409c8a87158e0b6c18b4139804e004409c80db0792183449381010d72099455f81bb13a2270415082db12ce2b1a18bc1df07c617b400889c10a2a174c3068927054219f44ac842b05de0e0476a8849251e21fc47f8c49063214f430c42a18022270406785ed0a2a174c30689270b0e105c47f8903251e209c76a81ab020a10ac09f8081073e1cd40c181110b8909962f68011138214542e9860d124e432c41e89010c32161c33e8a8712b22b1c632842a8203009c00880db0792139413286730022009c4e080db0792164c2e984171206209c480894d011204e41328517019e040408280a905b6265456386cd07f2356a132c0111382145c55f85ed081506d6067898f1da904f63f48bbc804f0a8409c82e7082a036c18381c501ce0e9c13283bb077a070418b867d016e143429f9323254e04f4a43802711c61ae43b884790369009e953937d060e07a400885ed0baa0d445b58463107a24040138bd515a62f4a1a8c5f101921754008830726464a9c09e81e90e4a060c09f81ab1092212c41e888908c61f7c5d082ef070210248ad8fb304360d42231c0110fd2118a29fce8b254242a450f450d80222aa43458a71156112962f5880b0a1a186218bc317054204e417381c1038a09941d380db060e129435c826b0abd129628a84a500222dac29f83fd0c62304229fc5eb0b1a102c5308bd4894b17540088515019e129440584170a1b161c3f48d24894b23fc4808903251e20f4413816708c62ddc5f79485176d0c5e15080db038a17540088aa90d16321c18b872b298a1442150c011094a2a1c0e281c10541129606d8011170a272c0e289fb04ca2adc28a863088571fcc53f40db81b604e44b380110856036c252867d138206ec4e880cf0a2a17b456382db10aa183449389c109ca22dc04489c101264afc2018a7e894b00442158ac703be0c1c04f80db0aba183449389c1024e13942c680891f724d64a63442b838a036a1fec7e918d90f3e3f48cf081b71fcc00880db04ca2afc2ea860d0022249c4e0813905ca2a1c00f86df268a139428a8a590b1a11ac40592011202240c41e88c112c6518c05480f702221294225852a84cb04e41f882e5150e00440e080e71356271c4fd8a8d0bae3664424883d12c6046e05487a081b7046c008860d124e04e41e7867d157e27045639433108221ac41d928f0166036c13289d1116e3b5453f43cf8022046c55f89c1158e50cc41e8901108221ac05985d510161394132c8f30d9a099208dc11b0cfa04e400881c1079e0a8615089fa879f0b9c20a80e7074e25b41de88b7079e1ad4358850d0dda3a0a1e7c7c90f8e4a6c39e853f03b24cea150cab7138e17bc4e5411b8fd204e4008811b13f62ddc1d389fb0aba0b9c1db8bb714b216342358bef2401046e150811b074e07042ae813905ce00441db851514b20f3c2c68c1718da033c1fe43cf802214542eb85eb060e0c4c30c8c6d120211ac41e922328c60c4418a918926ea497208dc2a10bae04e41738011156e50b441e884512022554405811b0a3a23cc22b891f0d9a0f3c3959416854300444e58b05074e070456080111396157409c82e7076e28ec288858d05410ede28e86c6854300444e585d70bd60c1c30c88ff12024a3c41e8d9912c6518c55880a9022218242958929085504e600883b70f1e18dc09c8a87076e00441508a670792) (q (ReplayFast.packedGroup 6 0x137c3b2874f0dee1754573801117e2075404b85d10a3a301c6028c510a4a3074405405f8106040400f809b00222fc409683f707961b742e88c070b0e017c2ea8ae71d1e179ca3b81a301521872041c10101364caa00fc01f0a2a02ea00fc09b0022007c1c9860d124e02ec1d28083015e2b1c54382e5022617541b988c3085502be00f80bb0106026c00883930c1a249c1d280af0cfa4cc43fb83c9232207640868593136e1392086c09b00220e4c30689270fee0f242e980830b3210ac20483a50be20c4c30c810d157e240c09f83f70bce04b441381830346020405482db020d02be04d8011003e0e4c3068927074a02bc089c09b00220e4c30689270b1a161c27282ab079102be05d809b0022007c1c9860d124e17c41898abf1496334c2154083813600441c9860d124e17c402f83cb055a287494788ff01062b1c7478c23157e02bc1e44083813600441c983cb00be020c43688cd157d02ee00f809b1381025ea1285bf09be1d9437985f31165007e05d94250b7e007c26f87650dee1bcc04b83a503aa464445940bb8176145404b801f074a044c523919105921f0c3e3873b14a1044e008805f0fe602ec50e884d10ea033404d8097003e18bc33e85d10baa1f742c38afb0c2a1f0467040978176007c04d8011022619f45439429123a017c37080970fe630f2089c0bb0a2a02ec00f801102262b2402f811f0fe6026c00885d50ca6330208fc0bb0022007c0898ac900be287494788ff034a1fcc04d80110c1a17544058cbf024e072a089c01f0022044c02f84df0de650949f686f70e9e1d942d985bf03aa22cc35a888f0e1e147433d87f301360044628811f1971044e05d809b002217543ee858702261fcc66041138176287494788ff0baa202c3f980bb003e026c0088c3d197e020c0938b888177007c05d809b00221744317867d0226048c2c3812900be137c9f6874f15d232da094c1290176007c317867d0ba2048c29281130be2062420681ad1092212c4048b7f134104a605d801f0c5e19f42e881230a4a161c08985d50be2062430c88ff251e237444a8c7b0355048e04d87f3166d044e04d813f028e036465b40bb813600443f98b1a812f0b442fc401f834a026c008824901760fd400f86f312de141200fc0bb0136058c008805f0a2a026c0b18a1d002209242f8801f1d1e0b8a00fd28f11fe2a1c008809b0492058c2eb8a831016188c00f809b0dbe025c3f9947c8177044c52a809b02c600441248515019e04c4a1285b307ee04b40d180a90cfa16f426f874f08461bcc2f881370252048c1be839702ee38dca4492d903da02ec8dc833d27920bb416594510c76100c51c412387ee04b478a82fb1c6e048a094c09b026200441248137034a215409c8397025104e604d87f307a904a60548011013609240b18515019e04c41fb85f1034a04a4932813b05f61d841ea82cb080618ea098c09b2971044e04d81630a2a026c008805f0492044c171812d07ee3d4c04d816310da285464741138136058c008805f143a4a3c47f8249079617c40418a830b1e1732057c5871505026e04d8011015e0fbc0898131103e0f2c156829900be0e844e385d50272231422082e9078a1bbc0e28b6b0d0e04f449088e30d725314a0c873b04ea41f416a81f50e2209f482a413d9016240441e86bc82730044057881f053204c404d81c519620044057881f00be044c04d82990262283c5b54131826202bc09c82e90882044c00883ef07424c1402f8a1d251e23fc1e582ad01361d042ea880b109a21d406687ed0dbe0f3c252850f0e2a0b540fa92c48263044c00880af07de0e84982805f143a4a3c47f83cb055a026c09c87410baa202c098884b10120ff4471874f027a32bc0a388130fd231d209ec0af0272044c04d801107de0e84982805f143a4a3c47f83cb0baa202c09883fd298a1cfc35c88e30c8a14743e782c10e1e38c436441398262044c00880af07de0e84982805f143a21244a6883d081a0f2c2f8809b156e0ba43c88439151a07141e183c5028e27ec2eb8a9c8263044c00880af07de0e84982805f143a213443a80cd081a0ab41e5809b05a2090c041829d03e607144fd8741027a161c09888bf174104c6209868102621b12089c0af0136272c19583cb07de004415687410d1614942c385d50bd60a643198849251e235447f86190a1e144447186b9298a25dc4c240af813602bc0e0801114dd02be04d801114e60e9c05781130f1211041748a8712a2071402f87af143a175c94788ff101628b447186b928322092089c09b0022044c0e287ae8227026c2f780af80222aca04dc1c50136040420c8011015e1e544d280130cfa04e419583a30b06174475a805f01ca1684a0c82cb0baa053c0d78b5917aa044c2c380d103ea42d20d7ca1d019a2134425928f10ea222447f84170b0e313c0a389ba829f1754008805f0cfa026c080814f141e07da0a7c2430832033420680830bf20d8437088ff2682202c2d985bf146a105c0548587175e075428e84ea827302bc3ca867d0202106400983a70136004433c805f027217545e685150fba161c2c68c41076e30fa09cc011015e19e402f809b020204e45078b5c82730044057867900be1e5433e809b0272175450e8083251e2e346494139815e1e5433e83a701361064008864902720bd402f4139943a) (ReplayFast.packedGroup 6 0x2344f982e509ba0a0a090c0eb049200ac33e8b41005a09141fc826913fa04840d1816503fe0f0c1728e8a815f00440e3812c805b06ec015867d01d60fe40c680af03da083c0b0817502de055421380b9034616dc053824d0af200b435a845e849b083c075824982ee3562107c011005619f407581bb015e071c107874f0eea088c0a7cf11252e0924770814f025509260088c9d1816537c68d422380222c4c5aa94df15dd083e015867d01d607b40fbc26902420d72095c7eb185104860958121014d07b60af808d0b920f1a057c02b0cfa03ac302876d168202bc0bb8b14815f15fc13489fd0a5e02ba0d8cda901bd03ae0e38011005619f40dd80d91a8a0314533835d13ea20143a3817b124e24d41c380ea829f0f8477e413980223c0206cc01111f900ae0e28011003e071c01581bb0022007c0e38aef01b204e45258b2f028e17dc59d8e57029e2c041f081ad251e227416c8f08829f004400f81c7005600440e38b3b027a036456481398022007c0e3814e812f1da4394401f838e007a041c0cf1729007e00880d9003e020c04b81c5198a04e43f58cda827300446628cbb16422b242b68c4517ea3c449489352812f00449f681c51ed5020e008801f19b21fc409c401f838a004406c801f010606c43f581ed03ee083c6a680110de615b4a1284df0dee16cc2df89d50eca223c0ea8097116614742ba86b50cf6304c60d8589298d083e0088403041e137c788874f28a63cbc629420f802233f444c8c7e83ef00440f6801f0fd606c404180d903762b246148cc319f907b6008801f0fd606c404180d9165e2d54564856d284a137c5808aef0b7a1d3c0a388f7110e21fc624872b0e6a4e2c5a341b18022020c00f80d903761fac0d893ed28e21cb461441b180224fb45aa41278022369c5ff40838022007c06c81bb12ce1fc45a98c2718fa3024551401f8022036459d801f036233940dd8c0b0bee051c041872b0e6a3434093938b1a0a148c2de94251a361d5c067846b12fa390a041c0110362339459d808318be06ec60580cf1c86078e6268848836300440418c5f01b2007c59d82db0376302c9f68d1b082217d406781e3024e06c20f1c0111676036400f81bb1816033c0418c5f05b64fb468d84110bea0e7c2ae81630363427468241638d7205ac2af408392ce036200fc927003e06ec0b1401f802234643988b3b0aba007c62f81df010606c40088d1910aa341423585910d5a30cc0448513094e226c43241b18022346468687470b16468a041c011125207a484c9347001a51bc28e8473041e341200fc0d90de606341fc82450376281c1728083003e0c049e4805f001e4ee414041638022339468c875f181503660e380d881b71fac3f88cdc81b3004406d81e3038a06ec00880db01b2058c015801101b22cbc0088aef16760f846cc928f1699058e0088b2119762fd46628407028e17dc06681b1251e22741f08b3881b307140dd801102c6036c0f680d9005607ce008812d827a2cea06cc01107ee04b41cf818d083e39543b780d9048204fc015801115de2cec0c4840d07c2035c5f480e9059e0d7458041ed802233143f5861519b5078e4c5802b162506be008802a82c7071400880db0276053e4958149802209ba09dc0111b9104e60e28cc481b706ec06d41298fd61fc469d40db838e004409d813902520f9c5f58aef05ae05243f58c290c922ffc5338bd90486049c60980d101b6227411d4149802204ec5f5812915de0b5c09c8c1b0e6a1fac61481490c2a2ffc00889d513010526008813b025204e4577801117d600443f58c2918361cd416b814f113e21fc1ae8111063a05220a7c0110476052630a8bfe827704a4201872d038e004409d8129027b1fac5aa413b825204e40e3801116260a3c30a8b2e8273071c008812902721fc46134139825204dc00883e70fe232cc6048112826f004447d4129838e04a2098c7510dc504a60e28011181604a40088c9d167604dc68d81311312317a098c0110262004464e8e3f1092253446a85f70312149439a85d9132a291436684c90bce03141ae84ed022228ba09bc011193a103406685f703120f9c09b8c5f05a2090c09c87ff05da0bbc672839f083e515209cc011081a21244388e4305463d1467241378022327409b8d0d0c922eec67241378022176439a852504a21f543c685f70312327471f884911aa253452289950fea1b044af88910da60d7432e81110a8d04a60088d19002232746058b3b0252317c09b8d0d002221546828e3f109a218c619413780222cec64e8c5f05a2179c20685f703123bc42c585d90a4a090c39883e710d22354187941b148a4a942a186cd061a1324225942f04c104a600881290263299c68641298022327459d8c0b1de2176439888d518024a92091c80909fe15c208fc58b13cd045600881c51675044e16b84011c2a38fa086c1d501be1ad4389410188ae0b9406086b90a3a0234418860f097903763958c48817721fc12a940f217102be500800f014d026e122841b134e0764041c2e5048a106c4d385a904020524145828280bf0fe405c92b2803f091421186f305ca078a008c09b0022017c1c9860d124e0e9400f89d1053210844e082c503762b1c55f85ed286602cc28a88410626209c089867d230e032408a80dc80bf1fcc04d8101003e017c52a867d0dba))))) (q (q (q (ReplayFast.packedGroup 6 0x1149e645c9926622843d345c588be0bb425284a707b62ce445089328b6f1fac0f6422f845e3e5c85b8215214108be1178f89042e3e1a117c22f178116be2d38487203d16a600194ad288a3f222d3c5a509421274242900c8943128424f8bda8b4b2e6ca4784a3091a4942116c22d1f6a08dc8c5422d845a08ac80645a38ec6489a0d1d1cd042e068a2cfca2b0b6a4cfa2cec3ff16a106e619f930908e2091c00681b889e313c42b542a38b3a2dbc15187eb034e2dda2cec1c90545166e15481df05a1165617385948b331cac719459585d211bc2ca81ff086e10c425281af0382262c23180e503be033c2cc859b21461bfc385870925f6018c976459ba5964fec9a39099173d166625282e90382118c06780e5035e1b342cc946f21324dd428e918f011206ea2ccc2e908de129416581c108c616540ff80cf035e262c0ef80e50b1a0e3c1c082570c2a0fda1dac841107e21ac44083b48b2b0704174846f094a118c2ca8849107a35f40e282688b2b0ca425245938f0a3b122c7ca651b29163684b843721291516195852505b21cd429985450b12161e0b183008a630fc41748530817302e40d780d88aff039412341498292009a2bec66b0ce21c622bcc26503ea0f3a17fc2ff074a362a2b8c2a10fd60a7a2b7c2a10fe209e22a9d18104c9152625c804508cd151e3d982b08a2f125428b401180223b822a1c011170114fe00889d48a5f0044402452380221d7228cc0111229145e00885188a2b00447884511802251c2286c011289d1416008941e8a0700449db44e580224a5a26ec0111c410ac600882b0894f004459744a580222c4a237c011186d118e0088bea88bf004459d442b80221672213c0110b3d105e00885a2881700442cd43fd802216921fcc0111a650fde0088c9087e700445ce43d9802232ea1eac01119d90f3e0088ce48797004467d43c9802233f21e3c0111a410ede0088b468727004460d4387802233ca1b9c0111a190d7e0088ca886bb004469b4351802234e21a1c01118ed0cf60088bbe86570044689431d802234f218dc01118250c660088b66862f00445ff431380222fd2187c01118150c360088c26860b004457743018022341217bc0111a310bd60088c4485db004459042e38022334216cc01119890b460088cd8859b004466d42c980222c02162c01118a50b060088bd8855b004462f42ab802231c2154c01118f90a8e0088b72854300445d4429f80222f1a14cc01117650a0e00889bc850300445c8427d80222ee213cc011178909d60088ad884df00445a9426980222e0a133c011195909960088c9c84af004465942558022346a128c011185109360088d42841f00445aa41ff802232d20fbc01118fd07b60088d2e83c7004469641d380222d0a0ddc011194906860088c68831b05940c681a1042e44d42b192248347477c8d38213246906868e08563224506369178217238905968ba83d922e1057e3f887eb1a61053e3e687cf01bd04f61dc8e5c825f07644fb412b80222f1c67e8cdb142634e205fc2cb12e2096c12e904a814f1cd42c488f480a718fc1cf86450ee608043498836804f004405f8001005619f40e381bb004e2c8459d8b0115de062409e8011285223b40294027802206ec0e380bf000200ac33e802718be331460580a7025e3bb44f482550e56346c45b832903c63392053c1bb038e009c00080bf005619f40088d0d1816331462f80a7285223b40a740a780221cd468d8329109221fc53a8c4919c9009e00881bb038e02fc000802b0cfa029c09789e904aa22dc01340a78bce06ec0e3802b0cfa02fc000812b0c0a1db4a14835f0fc21f1c05383b90302154c2e482eb101d04ae008812b002251c41f0815502be0b7435a816502a63bf20b6c011025505963ba839f02c227c420d87c31ace1d2a013ce57004d057e008947112b2009e0a9815510f2227494787eb004d05560088e1c82a700443f581d2817f071c49380bf005619f449a83a8829f004462f8cc51816339464e83e30486062420482ef1c363b52062c16d14d60314588849524910316250949c817f0044015867d018a249c0088001005619f452a814f1dda201405f414f8c0a1f2c0c687470bca04bc2938a030a9219d41548278804f0044013412d81e642fa090c01118be077c66240a7814e00441334027804e30a2075c01118be0b6c59d40c5870e24d449340bf98620bac8f740b98022189c68c838f198902be41180f501fa3e32053c01116762c041678b1280bf00446828b4305ae3292029cb1312222cba000c1c5000100b60089297193a33943288d1a800306ec4fa8000801f28443e883f28003259c00881c7017e00ac33e80eb00021dd4057874f0376053a000c0bf005a00ac33e80eb07f20314057800105ca003c0bb817502aa02e402f828114d21b5c3838342801f042c2c040018022071c05f802b0cfa03ac01680c5116e02bc0dd83f9084e04840bb817502de055405c81a30b6e029c0078f11252e095c3e183f90c4a05540c68f6510be00040294121805619f40fb80c5805a00ac33e80eb001a057c13489fd07f235140628a670dbe13b442f84670cd61f1205fc02b0cfa03ac1af8d4502a500b607583f9005619f4016824502421dd409682e509ba356c02f8283017e06840b281552829059617283c3060904b6122800d08de) (q (ReplayFast.packedGroup 6 0xc341c083a7235d02d620c83f105d226ac14681c1255a093c0be80e50bde10f418181af026e0f2c1ec873105aa0a4c01b90cd127e02d436f852b0e8d04de14680e505d23ce2000c3f105d226ac0e08153035e04dc000829f07e610641b480e5255a3ce41344153838a006a09bc7d507e20ba44d581c1035e000405b831907e609e41d380e7002609a41e183c51b9e212443f894d02a609f409b874f29bd054e14083e705d21cd44ca86cd1e32077461640998faa0fc417489ab0382065400d80b7035e055c04c82d10626039c00981531315055e0ca87d503820fc417489ab016e006c1ae839301ce004c1af8153878a1b7c138409987e20ba44d583ed0382432c04c81190e6a20ec41f86cd251e22040a983a701ce3c640ee831f05de0c5c6e783f682a7432c41d928f07960c341778dcf27aa266c12b41378f8e464c4ec411d803606bc14f81c104aa054c281812b00aa07dc08e81ff05ca167422d80a9113e20f436f842f050a0444456852a823b0a7c00d825500aa07dc16b823b113e228c41e88270d7a02a436f8ee50ba60344289948481bb1e3405b81c1124d02de05b87e7053d02de05b87e704a102de05b80bf8fce0f2205bc5050a1a1e3400d81af07da1f9c1f1892705de1cc46f48849107a21fc3ff8d7d27e2090429881f68037006c13780dd026e04742538051016e02fc182801b04de10643028157094a039483d80d7071207d41d090ac82af02dc09b83ef02ad04de13a801b017e02dc028811d04de0c1425382ed026e0bbc1f28409030e1f9c10784190c0a1f843a7877b0eee07cc35e80a907e22954174828b094a0a1c12087aa83e720ec4428cc714aa12920eac3e5176104de164826f094e0bb417783050812061c3f3820f14aa1294a109180823b014449a820f00361f9c1374051803609bc02880dd8fce083a028c01b04de0374028838f05d9014600d826f00a20e2425340dd887e037417680b7017e0c1400d826f00a2129c6cc8755028e212c4448357103e1292028c0b704ea0fb41f78419017e0c1400d8187072a1e4417d85090d3e4c141658595059210348c080d70486212442680e90ffe21d43bc8ab503aa172c0b780511e29037621f80b7017e0c1400d826f04ea1d7c253850905920c1421f826f0ebe129c34f8731060e0e6c06e84a50b2a137c3798bc317ae4ff206ec26f0bba10fc0e883b7060e0c14146918101ae0394424883d0cde074c238846b21a102fe0e080b788be04dc00dc01b0382006c05b80bf03e6117c2538ac9086640bc3a7838506a6171205fc0bf08be17d4926801a817f070400d40b784ea0b2400d8187016e15b4219924d094a129c0e0845f12220d4c17640b7841e006c0e087eb08bd006e00d80b7094a509437984df0dee16fc3b281d511661ad499d81ca816f09d400d83ed060a02dc17680bf08be4604424883d21960edc4f48649087e0a3c25340bf881a0e9c3ca811d087e0b248c0824310920b8441e84a7219619241db40b7860a006c317843f051a168425381471b32213442588751112072c20c858307460b2c3a780d70c25026686592b91329006e00d82ed016e12940e583a7041e0c1413a85dd04464604373874f109220f44a686bd219602a41db87c30f8e1cac39c873d0d62505c0ea809913a60b24386870114a5006e0e58305016e129410780bf05960ba400d82c8817f072c13a8305016e12941f685dd0b0602fc16486df027a46040549490817f072c13a8305016e129410783ed0bba0e9c11191810dce1d3c42480990b321f0a05bc1cb051a10542ca8583039609d406e828d0b2a1774107830505da10541d380e708820eec1df83c1059202dc0ae81ad1076252c21786bd2196044405483b70bc6049404f8609017e14ac43083150c16133ca0b8721138906b61de83bb082a17f4208928f12ae06b40b3813f01920dd47ab939681bb072c1468595082a0e9c182820f0bfa104413a84a701ce0ef406e928f12ae06b40b38d99027e032433e9397057e25b437093af0fb1037607383f10592129c176820f107621f421790cb02220edc06e843f07022cb206ec5e301ba4a4a094c0770c1d036e06d87350a5e183439781a70251036e29786110a5e069c06d461183921cba306c1c90a5d17e60ff87e704ad17d63f5820e852f0fdc12b8297131517ce2f982d907be0a022f9c3db07ca0a822f8c1c5004d17be06780d108c517b633e802b039517ae18782d9054251d41b9453183ba14c2276cb4903b2293a19ac0d104c903ae16f80ea83c30fac0f086d104c50cce0d785a480a304d42f1833522060ccc02884ec8333061c1ed80b30331179e15487e703ed161e9268bf28293052422f8587079e06bc16c82a10bc6029e1b985e714ea0cac1cf80a68bcf0bdc49381d1126a0caa2c3c3410542117c0d782d905de178c1b9851524e5029e1b982d90aba029c2c345af835e13922cec20f07920a7c1f0859d25561af22d2c027039512862d285a7094216bc80545e58c7222ba2ebc38f0619106e708816687c70b343f382d0817f02fc940437b88360dea1dac2e50202449c8f48a592819067e1f183b5033d103e2eb8265081e09522ebc405080207fa2eac6b10d6a053a2e9c5b7060117464c5826921960d7a14bc29706bd139616c82a1079e0dcc14b82f685a7139422f82d3094905560aa82ac8b9b) (ReplayFast.packedGroup 6 0x257459385bd0816201c202874f29be2c2c37681d902f205f46b1440b803618040d04405803617fc21f86e10c022cfc3018ae712ba2c9c40384050dda1bc40ec85410c85101600d860315ce17fc21f85bf0bbe282c424883d09d602a435e83fd80562b5a0bccceb02f22d3a1f8c71f11a505e634d817883270fc4355927a8323064c0c8863c87f341ac838856320890fd61fa83f9248e0c2c93643f9863a0c1492543f5a4ba48fc14c925487e3158c2b0914487df47e4901830b24250fa68fb835323e50f9664c82d5166d0e561ca836307f10f6e3f883ca86f3158c374837922bd0f5623d842a878f11ec20b43c588f6114a1e0c47b089d0efe23d840a876f11ec1fe43a388f611b202fc49900bd0e8624b805e8113022402f43998a26017a1cac59700bd0dd624a805e86d7124c02f4369893e017a1b1c59100bd0d7e2c4805e86af123402f43538916017a197c48900bd0c7e243805e863b121402f431b8906017a18ac48100bd0c2e23f805e860b11f402f43038946017a180c49d00bd014e31a805284034c1c10042fb85ca13b2176c0330a2d0b862148026803f0c1c00f42c98cd6152200ec5dd0039061e0c3832e858f147431642bf88461daa15bc85511e5053e0a785b88493053c3da41bba6b252ec062402384920adc1658023058e0f141dc9429161a18bc3ca876d03761c0437e87bf18de30c2124c023161a1814124861f0e021db43e381770c5e27a4011876d0f7e1814124861f28522c3445a828f0b0228644868acf0e0a19dc40742b78046146c124c023161a18143b685b513fa15ec03d8249209d0a66248805e8047008c3ca81cb0c5e1e54013429780be012c26c84670cd6169a147c76713c1065e0cb85630ac244ba143d26724ba44ec2c085650cf909f689581970aca482a13ac50b00bd09c618786bd27c6154a137c0010395099e15b836b121904b6352807d086902be0578823025a3f5a12ec0f51f09096e4a1871684b33e747cf80f51f0509360018fef044e479a111ca2712362bc2062c0c5098e017a107c4cf1cd9080600382a7057d07ce235805e82d31084983930b14b20cfc0b441ef88ba0e640a99191012e076a098c131087d077627d81dd209a096c83741dd84b209748c641a183422d5c3f58b3c83431f9c3f88b3e82bf070c08dc1c117e50456456828481b31314250805e816f13041b1805e80a306bc00dc115016e006c31780508037006c0e280d8822b083c00d87eb02290146028802b087d02de2f8801a80bf017c0af80b71a12069c18040b783de1cac05b815f00be2cd418081a10236220c2de860310b60774088902483df068408d85dd07da057c02f8b350602220c28f860303ba07b64248123907a253435e87d301522ed205bc15f00be0c0405b81c3180902de0af805f016e340c02f815f066e0c0205bc15f00be2cd40d280b71092077205bc15f00be340409180b70342046c59a85db107a50b462c81a100be057c41e8a1b07ea0e5c180811b085e04448d4923703a71b7c28f93c4824714942fe81a10236176c0c387571b32051c4ae88491096048c449415f8392070418d852303a6057c0ef82db0342046c05983e90d7a20ec420928f10d63ab413041e3928e243a0d0c1c50341077602f83291809068602f81c70601057e00081a080bf057c0d3805e837718042cf415f80be1fac19b81dc80bf074c0d78429004e16dc08d81d300be0b742918d7d0fe220f40af889f047602dc0f1840127da06ea0f1c1d300be0b74291811b1afa20f444f823b016e1fc40af85dd0b6e02cc43c830b27da090c0dd405f8852017c1ff84050802100c05b81ed0376161c18d405f82361fc40af81a100be02dc21486150ba5017e29187f102be0f6c0e9842906fe078c33e85b7159206ec02f8113085a0c6c44e902f110a1d3c49941e38a46284c1e387f102be10a44f485d282bf078c69881ef02be341a0f1c1a703c507be0e481e282bf1f540af41dd83da070c0ee8d091a5600ac5a2811b182e07bc0f685e1110616fc6d38849107a1af46be80a9130e31b20f7c51f03d907760e481ec82af119c4d9888282a716d449d413d8bfe244a09bc6b10ee61bc410086a682370a6408d81c91745046e08d81a70531046e3f58bb6816f02dc66f81c907a902de1ea81a729f902d63e5892681330264024c04907ee000423784a5038a09a42ee81c104d2118c857942c809312940e08463009210642ca8731126a033c13385fb000207141cd89ab08de09a41dd80b31afa0744102883b06be1b3494792e111ba06ac479813f03760dd42c8846b0b5a2a5204cc7f104c901263c685f8802b0a041f983190ebe09e2009c1af003500060e2801b038a0fc417489ab038200040d785dd016a04dc0098419049e0da4181843d06fa17bc072898b08c60a5c12b92ad05de1d7c01b82930cfa00543348b22802702d409b81af00020fc417489ab038202dc08d83a701ce004c0ff80991ac61b7c78c813d009207ba08dc1af00020fc417489ab03820c341688257049a25442fe837d165a0c7424d883b02361af209bc3f105d226ac0e083f701ce0da405b83ca816b00041f882e91356070405a80b7026e0c5c1e583c91b9e004c424883d0dbe1af4054813c826f0fc417489ab051a04dc36f8a7c826f07d416a83f105d226ac05a81c1016e0a340d78e7b0626))) (q (ReplayFast.packedGroup 6 0x17fc26841298a760f5201cd15d00c607e48b18039209204a48af814b05060c8c45d428382e2000c8b1818b222e13e4110c8d12129052e0b8915d0252457c0a58002825307e4259916522c605ec0c090ff0a8e456a01cd15d22c607e40318039025214ec176412982520efa0bfc3b702534b241e0406386da05c42ae8063000607e48b1822122be12cc256812922ca45748b487b30a8e19fc0bf90ff2092002488b89850dd10886141916282e307e48b184bb096212dc8b2915f22ba06048ad854721fe08848b181f9097645940c0915b0f6612dc8ae84b122be1a0c2a390ff02e2445c1e3806705e50c8e98683c68443458c2b18171222d07e60c091630442457c1a99165063a000c185915d008a28fc8a382c9099e2b14728915b064645b40fc867d06ca39b41a38577222d0d968b1822122be0d4c8b2831d00060c2c8ae80450592178c3358a3f228e147c380916922b60c8c8b686950f621a440348533099e394433e852706ca109c473885703fa0a3437386bb13e2150a191c74f0ac20c8c33e429d8bfe39b20fcc29d03f1088696a86970d4a45948a3822106db06048ad429d8aba0de48b141f5a8b6458c1b181f509660a0c8af41f5a2c607d48b686e90f3e0e4c88b41f5a2c60d8c14e8fb100ba457c25581f522b90a768b1836322ca1e6c14e916c85d32384407429da8b6458c14e91170ac6457c8b282e9095a457415882ed82f643fa174d163222e158c8af855d000e203a14ec17505d23ec2141c56303f107d68b1805f095e000c34a855d054e425407982ed22ce1bec0fa405da2c60d5c8b1829d00ba158c174911680bb0174190829d05060ba61b79147043e0e4a141c28322ba12d4174846906da19f21c9c17722b50db60a98558864f05bc87f42f182ee445a174c28322ba0174178915b22c60c843d884b5078e0ba400142f1853a0a0c8ae805d22c60c8425a87bb00060bc429982e907a90c868b1916528b61a0c1e382f3a1fa0e8a178d163000615f4131916b0f460f1c174c8e726aa0e8c0a5c14b09f2425214ed16304a245b2143c53912fe4b241db428388d2020422584bf0a4211a4040844b09860a0c45586b908d2020422584c322c64d541b6916d0d2a12fc02e87010e0e45a48b386890cba1afc1d1855d0ac6445c1b79147039e087c3fc915b0e364c82141c4690102112c261916312fe45ac141878d0f6e14648b6428388d2020422584c322c625fc8b58669097e00cc38391670cba0f14299825122da098e38f80510e9109463cb851883f305d488b414b8d121a448b4814b228d07d627e916883d30e6408241e383be0c820f0c30d0fce2f5c4338250832719340c992230ace48c20c9c5630b4503360c98286816302c40e4801a81630724056c1c10b2a02b412182e9064d02b61c983070be20b9c1748393060e07d40e081e90b2a102c20b839b08260f9c165840507a60a0c18c840d019a02b414f80e50bf6163474d838f01d21dbc13c40ad819a10341f381e31152059c05880ad05e60bc4424884d10d221d40f08263053a1b3c0fc440585d20704193c405058107d6205839307ce0c1c2ca82e905ce0b2c0e08417064e07a421b84310836101c1c081f52292326c40d92ad03ed106e1f983d3058907a6a37909927f607a49ba851d25ee02242f7918e882f0c1c2f8850c8817070417483930a7e077c202c393060e165417482cb0bf63a6c424883d129a0ff42028111085e102a202c307080a02a435e840b8be20a8a202c3e7038a0a8c2ee90cb058e0aaa1fec089073220021e9c0b3121e37946be4393838a1654174801305020bd46be883b251e46040e08312864f0c1c2f8426d899a031a124c7c90f8e0fc438b41b78dda09220bcc2510fce0c320a2c393028a301c3f581a7183d05160e4839282871fc4154412d87da0fac1514123880224e208bc32720c503562f0933e8017006c2ff843f0016006c3008b3f0fce2cf2005c3fd0036180c57385ff087e002c59b80d5028e2c9c403839f0a3e18249e2889702f21c3c23087150d622c1c13683d31be503561f685dd0036002c59b860315ce180459f84110bd216f40db94c31092044441e894d169e1af439580a90fa61b3444b400b803617fc21f85250c062b9c0c48601167e17a4091800b01aa06dc424884b148a202427840d58246006c30d85ff087e14cc0158ad70a4a180459f860315ce06242f485bf027e051c593839f01aa2124425883d148a202421786bd081615a408880a90e9e060c96382c90f8d035600d860315ce17fc21f8147164e002c30d802b15ae176c2928601167e06242f48167141613d42d88845219607bc58d400b8246006c30d85ff087e14cc0158ad70bb614943c68601167e180c57381890bd225e4202812d028a050c0a388930b622c9c4248845073e059c21790cb2452035408b800a8247006c2ff843f0a6600ac56b83ed0c36176c3018ae70c022cfc20885e906be105c0db94c3109214f40914417803617fc21f8601167e180c57381470aca2c9ca6f839f1616283422e8162825b006c30d8b370bfe10fc3008b3f0c062b9c2f48405027e051c593839f0816493c09683770e9e4e943b494df02d6058c0ed8b0a8817104428084ff0ace106a202c525082206dc942913d10961d3c0bb88090f8e15ac35c81f282f3006c2ff843f0dc2180459f860315ce) (q (ReplayFast.packedGroup 6 0xf6429288e480cf092c12280c680c70b7c1f2404d8386013202ec7eb03fd013602681c105a5012612b8049131501360e1811b05be0132027c7eb025501360e080eb048a01442f882a10bba0b640a4804f05961b7c02683730232432c9a2883f02d2235c2a2875b00b7145455d83ce809b070407586df048a013c02884210596132c080867d040207cc044805b02b20174119822500822e9c806804d1f69010695880910b9a00fc75c804080bb09147f692b101221534997405b848a14547f692b12542377c14a404f8ada01442f881c105960df41cf818101d60b7c1508255079e0b641779273009e1b7c12284210996040433e820103e602243ab900f202a1ee43e8901280af09543ab83ce809f0e9c1d2839f007a013c16f83e505b6316c1d38373150a3444177837d00ae0bec0bb81c3028a258433e85ff051d015e28f8372809f0b7c660403d85be3382019cb2b16962cb458f402f80360b7c16d82f700020aa2004c02f2976157401780330d2e00240029309001a013c7e680571fb200f4332805d1f3a14ec213805b11d1017602b8697261200347e68fd90cca00f49d78fc1223e3e8488980631fd201747f387bd065a1d1a031cfc11f161eec3808fe505860a6c28f825680bb14e41a7868f0c9624dc02dd2d708a9015e34b9309001a3f349d7805a809f00bc9d7911f0066444c02780090a4e015c02f8063286227f44c8806709b244a486091b123fa15441a787bd00b9019e4c889fd050a310c03382a90f7a05f49494067800a097c10a91ba80c70024017804f0066015c9d780050f7615d402d866b09b216ec1428883041e163c154405b80be08548d840578d2e4ebc88f91131aba357c02b8575041e149c9cc94ca80af3f047d08f8b28623fa44c8834f00c500ce027802f0012016433585bb00ae0da46ae805b0066012c270914308ce149c26a85cf0ae6181c2478fc1223e3e847f4834f0e2a250c7c5806380ba1ef4051405d861a0f2c06b837b04ad016ea5d802e80af015c0174033806617fc8a540338066250c38a405780b2450c17e404f805e1a5c3668667009e16ec38394bb00b2138c02b405980b20da414c8fd880b33f7402f91f480af011c19f8032808f054c1ac402f80721c1c017835700720c2c7ec84d9001200140e68fe3050a197c02387bb0f7a3fa47f385610d1a1c743808fe50d7e1f5c3ac404786ae0c2c7ec84d91eee097c023402f807200247ed805f23e6136401787bb0e0e0a140ee80478a3e0aa2017c0090e0e017c8f984d9050a48140ee802f0f7a1f44904402fa4161c041549207068a1f5c6404009805e002201cc0391fba0d5c8ff4039863a0da47ed403394d2006a004c18100124e6434a803306ae1e5c905403380124e6434a87971fd10026004866b0a6a00cc1ab8fe70f263fa2019d2090f26482a017c78d0d2e50249cc92d50013002402f87a323f500263d18fe6800b458c01c8fb100061e34002830306ae017c8b2915f28124572002c00322c62ca40019163206200e47d8805d000a459400181f500723ec48b184ab22ba00248b5897f0a7222c498683d4801300148b284ab00061e340048a29003f19a434a8d570bbe1feca1b832d19950026002916500a2332a002c0030d52516a001c0391f6200248ad8003046e4592001c00922b600e47d88005222e01648b1801f22da1ba428c834b22be00bc1e384ab095e239c477915d0006021440c8033043e34a40a68d9d228e43fc08480f901e601f48249095008e211a017d16300723ec400f916d0a32457c004915b275e354a00fc00922b600e47d89163043e451c00f835700be457c8ae93a32811007e01c8fb122c6007c01784ab22ba00cc143916b0cd21c7c3a1853302fd00be01c805d1f61007e8b180391f621edc8b5828702524572004c0391f62458c004830322ca018c8af869706d2000c383939922ce1f448b5400982fa43fc01c8fb1005e018c8af9163001212ac8ae853b02fd002601c806322be001488b800905d21ba2004c0391f6205f487f806322be001488b9163078e239c0429461068230d2002c0391f6201748b180391f6201a48ae805f00ce4594257800300f600cc002904901f200240b88d9c801300e47d88057212a019c8b2806922c6457402f84af0006001482480f9036601ec00d80a5258d00168b180391f6201a48ae805f00ce459425780030066088414183b711d24b5c6f183c50cba459c0fc869700f600e47d8803322c6017c5628e511b3a001402b805b212a451c13380091c124c9c87f816106ce0acc41a801b087e0f5c183801f039209fc1fd42838506458a110d16300723ec4034915d00be205c9868283076d07e6079822082e3205c98683c70aba50d2034c06722ca00e47d8916300d200e47d8806722ca04a6255805d80ba457a034c357223e457a033c0391f62458c354880f046e0dbc8ad916d08ea14648af4063807201747d8403983f200e4256915f09724594341806322c6019c88b812922b61ecc1e388e726aa01a2094c2f100cf07e401c84ad22be12e40318067064100e60fc8039025212cca2d41298072457c09491630d1a1a448b69147107240c2094c1f902e2457c8ae80630006458c0ba9117031622ec986812880d3018c0b8800303f20e8c27c84f700d242548b4914705764c52141c53b064d04a609482ec8297) (ReplayFast.packedGroup 6 0xa642718f8e816f014c6a482cb02520a4c7cb8925279608a405b82b50572045c7c341299f261ae41cc40f19f1203d47e4407b84ba3e9a03cc17500f22e62029c02f0596020453480f101fa04a4050807b00a6053203dc2cb010229a402380a101e201ea050c83309c608d203dc08105962a1407e8047014251ec48f807b21da4e84877825121c2249410d90b28143020416580fd008e0284a3d891f21da1e5c9d090ee829b0204a3d80fd02161e8c3cb87ad21da43bc875866914824b646ab93a08143018c3d1947a80f702540548053009a01ec05080f101ea039a03dc05300c61cac04a8047005e01349b7807300ee12fc22b807b022b042c1658a8502a626642ac85928143018c16580a101ef036449282928143018ca3d8053021602540548047005e013407b80e71ba60a1c86f804b281219ac87085e10a3243bc5208a850f0a1e0c2ff864709b6053c05087e481ef51ec029810b005e071c07e80f7001a019c08a8f8501da04be4928f910233158c19b867c822b1cac0238053059605bc0bb90a91aa20f0c1dc833900f503de07e804717323e240768f8502ee08647c640ed81fa0b2c029810b05861bec7cc865b1f1251ec0238219015e05f41d48f83060e14f41db88e911ce4b5c4979355089a1cdc7c7862b0e361c74a04866b031606a487340638e5602540238053009a0b2c0c0808d26de018c07a80ed02ea05ec07b84b90aae01ec4a4833b1cb609ec19c83c32542042e16f82d5193d03de07a8181008e03dc86b90d5210e41fc29e82b1076e433c47384ad26aa4344341818a81ef011c046805305960b7c112823319ce428484781851cea1c4a076c04d012a011c046936f03021cac3d24063809a0254023808d26de0604040872b0152014c165817b01ce1ea425c855700f6252419d8e5b04f60ce41e192a10256018c52d90e881cf0b7c67381b51819025616d82df009a00bc02980470a420b2c0d3809501ce52046318c4b0fce318419b8be5132e19f2073c6df022a4e0a04ac02f009a0b2c61880e50dbe29a41239383050a2c0c046817502f618f483181e5021d011e04a80f501f6039c0238917030201b402692af223204bc81f409581ce011c085806d005e0134165815302ea44642ac867d07f203b4957899f21c2158c845404781ce042c036802f009a0b2c534814d14da011c04a80f720120c2c7fd866b0d761a5480e85610cfa17fc2ad92a71f9903de2288a68812b03dc02f835720d25024835404780da042c165802f01ce05345368a69012a175402380f700be0d5c834811920d5011e07386b5005e01b408582cb029a29b453480470df6250c804830b1ff6055c44b8ab8808f039c2ea802f00da042c165814d14da29a404a804d0e2a0574804830b1ff6011c33e8563264607ac7d3415d85961ac419f8a68829b0b2c534809501fa03ec7bf8d47063a0a647bd8f79023320844a180470e29039e085806d0596039c534825b01b1039e085806d009a0b2c0a680710122011407392af023203ec86f899f074243aa0a6c10b00da01340a692af0249053607a80ed20e241ac1a9907281cf03d407680e68217147c017406d80da0134953802f0a3e01b401781c726fa0b2ca6e82cb005e01b40e3937d009a4dbc03b810b01b2053407280750df64f1417d8fcd0e722a9c1cc8506829b1b7c0e987150cd6236a085c03f0e4901b60178053038e0134165810b030200fc8aa809100de147c03680f502562a1412282030dbe4a841dc844905be0cdc33e836302960bec106817b05fe4cca0a5c0cf181901b6037806d216a086486a406d80e20494036806f025e422c870830b0ac6437c33e814b059104be18e90b104324342092c125025e43ac18e90e4825f0c041a990e0824b43a4871831f21e1042e09280f501e200bc02981c7009a0b2c095810b002e080c28f8a5f28f604bc19b8470825f147c6b680d920120c2c7fd82970cd6135414e86bb0cfa220c2b185bd1f4e05bc269410b825603d407882cb0216147c6b6947b1ade40241858ffb052e135414e81f30cf904ae16f8a56824b00bc09280fd0a3e04a68748357060643848758337297504960178f951a96352428f8f93063a0a641808f911f1e3e5c02584d51f9a0a74a5d4119a07240fc1d0904081cf41a483983a120e1014e0e4802f810a071408c802f00a604440428001023610bc16d883b13520b12017c2db010a06bc02681c500a6044400082c105460bd4217883b251e4604237802f03ee18541548de90e620e3c1d881d4805f0e6c16581ad0fce4f6c017401580a2005413c833d14aa0372029c08500a2014c16a82cb038a0124000802f02360b6c02882f50fce07dc52a94250de6137c33e85bd0b662f5c0e885550555014e16a811900a2021400082cb074e0714073861527b60eec1de812900a6057408d82db05ea07dc0d6883b0d7a432c05482ab0c120494403852b10c21184267812e82530214000812881cf021416a800101ce04a616d846e81cf021416581c502320144000841501ce0ef415f811b05b60bd416281f705de0e045969273069a0aac293885b0e4e134c975873903b2288c26b933a82370b6c1514119810a000402682db0581042615082f703a20dca06bc2f505561e7415140a5805619f204cc09904ad0216026833280fb2a14618407b85be1cba034c31305c6)))) (q (q (ReplayFast.packedGroup 6 0x119404a84a90e4a003a04ac5150129028628a843304c6025629783a9034645ea036c28d04de1f8c817869b084a1b7c28e87010e0a06e4142923705a601b2047c1bf00a2023a004cfc1000a203c1098fd700123f7a049c19704f9023e0de8026811b07dc0ef82cc80a7014c1e7407d949a2cfa03bc1c700a217c202fc3b92739016602c92431ff60d5c91c405980b2017c18d924e80b340241859016806b332468b8c63175a34440f18d1c802701648fb920d06ea3f7a008c01b010a0a2405c800300260f7c6cd807700fa0e64046889f085a004449a87e3135a18a401a408d80260a2403b8143107a006c6be800280fb000c009801b00a20a2405c808500fa0bd44c580b301a220a4342407d8036021414480b90006004c1ef807d085a100409c407d8026006c144889d113e228c94788271b4e050c00d80850026000c05981990206500423140779b36072c9d392f700ee01f497381fb205e1c943bf843b01b101f600d8085205e1dfc21d867d0e4a01ee0f980891fb501de523902f0efe0d2421d862880c70f7c0e890cb04ae20f4091401380360a2417b8013039624d419580850fc626b401a826b06c600560f9920080273a5c38287030dfe1bac20f801b1b3624d4195805105b20a24001810900261f84817823d015209c2009c335126a02141a4877d08c202a41388993135a12f41cc4003800615c400a800300260fcc926856e8027000c00d81af0be60a0400982a305420dfc2b7802315920cf4134811305ae0c6411d902f113a1d3c4428cc68027004c0288280802701dc134801307e6018c49a833d00060a8400d80d100f60c6492687e30172250203dc01b059e0f7408980b91e8a1e6203bc01307e6018c00182a127da15b413c8319071a100c797801a80c7000c2b840158006072a009c01b00060a841ff82dd035e0a0411d8013113a4a3c437857100460cf46cc83190fc615b4370823904d1004e2b78003803600040e08077002600543c682a300ee0a342ca81af050200bc03581df0112018c001407780ee070418c407780260fcc1348407035e0a04177818900020a8ca0d88491da9004e000807b04f202c400982810e620a8c00982810036046c0ef839b00ed01ee00d80b1088204b4151839d082607040178a7500d6143418c833d0bf60e640f980cf00f609a40728243081a38fc86193a501d101ee18c801b27da0a7c20880798112024a03bc005268e42649ba941d1fce08dc90d406d87de0fa418a83a1240101ae28e86b9298a238c38b86c304d60fc2031d3fb26ea42640514061851606c201ac6eb0069014e3f583c8808f1fac166403d81d60cdc16d82df009a5204075807d18620b2c63181c7054604b42ee803d0a3e0ca4424883d03361f9c088815309a6318201ec0eb05be071c151807d18c619f4618801f0fce31841cf8c5b0a3e07bc61e816306be1e7201dc02901ea00de6018aaf0aca158489c4029807600a42b2856721c500a63319088803f00bc023898d003e00bc0268047059601b401b801f005200bc02387850bfe00f40268052807b1e14035807300ee290426d4037805e1484023401f805e011c2908029005e013402382cb003e060401b8c3102560184085803d0c0225ac3d28a291e4900f601b82cb008e007c0c0802f1862018408587e713dd00de023801f011e02340c88181012a00a401781c70596019c54280371d161e1451283c30bfe00f4161869b0dda1784031826d029d018e047808d14f500f61b7869c805300f4014804d00e6014e9b78094807b011c0178521005205d400f4029805e013402380790a4200a4072812b0216007c0c090dd0d6605cc01781d3186100ee87390f70ac64242014c02f008e148403c8095038e0b2c48f8153027a19f401d801f03020234047806302f64ba403380cd1d160f0c1dc810f0052091c12991030e8d00ee01780470a4204f433e82cb123e01e404a81c7009a0274953936f26460a9c063896902d6019c035803d0076014c0a04079805e011c29086b900f21f1c0c0801e80f3011c017804d059601b604a936f00d6028201ec047097e115c271801f18ba00bc02682cb07524a344f280cd022a01b407e803d0436475a01ec58b0f2600f45b8814480db01345bc858b0f2600f40a281471f5900ee2e1803b29b9014e0608457097e01dc04e805301c5018635c8be5141a1f1c5a486c307e1014e0af80e080770af40db4037950a2f9435c8a0d123e08d4376820d253609cc2a0944c803f014c1658a69015200dc07a802f009a011c03680e7008e00dc03c86b3005e01b4a3d804d01ea0b2c02987b1015e05dc03d801f2012158c095867d150a17fc26d401f806e00bc023806d0596014c07a947b00f21ec405783a9060e05f412c817700f6013449284ab01e23fec0e7829100c202dc4168de325b614ec01d90a510ae23a445883d5078a032c31081fd0eaa19840a2901d003e406a05bc037005e011c036947b0596014c0bb817d075201ec491825880f303d4165805301b224940f3406d85961ae411a82cb01ea14b453481850a6d00de165806d00f202bc07b8053059605dc03d947b005e3e4c534812f006e27947cd87a301d901e6a3d802f008e014c10c8f89124a01e47c8811900f501b602982cb14d202dc05782331f2e1ae403640b780a63e4c1658a69016e1c5c35c947b0e2a) (q (ReplayFast.packedGroup 6 0x46008801300120bdc01380dc8027004c042802700221b7c00480b9075202d416c83cf05ee1cc45238e69008215e40e5818f205e1f8c48284250106515c34d8fd5239a09dc0fd87328023002417b802700221f9c12a4013804e000c00480b90026072c015814300aa0172009c027010a00240108121013e0014175815f0395002600986b9001205d40c080210046011c187802b035e14540269119073224c433e81f324421c348f240138046011c18780210012060401581af0a2a0134016851d0026132c8f591e926b20d4c8f2402d8046011c18780210012060401684cb0d6d00b600481810042008c023830f005606bc28a8399245248ac1d08353243e488426582f88027008c023830f004200240c083af009e023c001804d0056143c03d87c701661d3c15682e5005900260278023008e0c3c0478003009a00ac01080530012143c03d80b3055a132c33e81f30026025417281fb00ae00b204ac0230cfa07cc023830f009a3f6c52c93af13860cd414940138e1a52ec7ed400980a6013c0d78023008e0c3c026802b012a1aa435886b50866095404c80090412441c49282e500720a92004c5150142004c831800881431c0c38482e50af23f0c7e88fcf0f761ef43eb87d123c502660278023008e0c3c01581af0a2a023c001804d055a04846be885d047d025602981af01b203149d79063073216a2029c0c10041013e010808101820222023c1a50665008e0d78023034a1692011c047009e008c3f5816d00a6023c08e4047835e008c023404f80560cca011c0210c92013c0d78021003e14541f0842d113e20f4011808f0866000c39e842f022211842ab4023835e008c17080028047008c33e801f07c2013c0d78515085a22749478021024e36644518827113e253441e85dd00aa10bc35e82c1022202a456482c70bde02240f4404f812a100c20083ff009e15b49f68316812b14440158502810705446c0407b92b61af203cc369063a0a647fc40638d86092200ac0150a1e006c017800100c607dc06792a3014101a600d80b300a1018e208850f003600bc2fd851d019e01e2028c077000500560318a8500a201a428e80150bc6006c3798423034a143c2f8800303960b9c000934114aa219c2de867d00da0ef412793cf12f501b6542802f015644040648b1d25460bd41548083058901a60318a850de6069402885f100220b9c4d583bd184216aa031c51f003600bc00d81af0be2147400d850f0006465c00080cf254611bc2fd83fc80bb0f6c1e7405b817e0f2a027c46300560fda020c099131500ae03681c1124e07040158807146610740ac839f003619f4017805b009e0b941228201026e0a2c02e81490202010403d405d803600bc028867d073e1fac166838b0769013e02d802b1466056403180a9014a000c028867d0036013c20786df1dca017401780d10fd60e641668089020a209c451845a809f006c017825504ca0cd436f86e71dca0e6413a88c7119e20f4415842f009e0412031c40f005628cc0528003003600bc33e86bd10762104970882700c6095413283350dce03fc4b2827480c700ac51980a500061af441e889f00a21fac166845b0035016e02d802b00a228cc05285f30006006c03180b302a9018e01786bd107621bc03187eb04ca40dc15640638d7a20f444f884110d6177420782cd04aa07fc0fb842d06120d6a02dc02b14660294001801b005e014433e839f02b2201c04f85dd00b60b3412a81f7011a02cc1c5904b02ca067c00b81110c120194239405b814a000c00d802f00a219f402d872b0fd60ab46be80b31082081441386cd056e0e64044810680b7000c2ee809f0be600bc031884110d61fac16c82ad024202cc02d800504c204440bd8241033e03045838a9108ee07cc1164063800610bc088805b933a056a027c11101022e9a015c1c100430144007802b00a2009c0108003009e016c1b9404f80420144013800f009d00ae16687eb05b10086028801b004e000c017800f004200ac16683510dea0e2c1d8927280571fac010c051004e000c05382d8801f008400a851d0036018c00780b100a20294017806b000614bc3a3809524225094379891f0b6616fc38a87170d9a081405480f909ce05cc7f34015803600840518015016200bc0d7852f11e10086031800f0bd9005600d802f001e014405180630cfa00540528615000600ac03480210f3a0e1a034c00f00a2028c031867d03e601a2015c1450f3a0c4a00ac61500c619f40078015079e00ac2f540158146018c33e80b1134a11c400a40a380c619f400d800f072a0d7c0a2835d014a00bc30a8003070e01446cc82e31092008441e83731afa000415540a1838a000a031c05100c6008c302942501621d1c297800f012b006c072802f0bde4332031c935004617c4001813b09ca018c3f88a13079501b60e0808f0021018e3f8835c801f014400d81c1004e003c0018011004616bc3f883cb06ba284c168400f8382014401380110a2a070402880270022000c0078373079e2aec16c400f8382014433e801b005e009c0088063086615b42f9800309ba10b444f883d0ba235f435e816b0152003c06b835f0555018e001801b017216bc3f88bf306ba018c168400f8002065413786df001e01b4274400f832a0044146890500a21b7c831828525ce40bc05084590cea) (ReplayFast.packedGroup 6 0x764042869900220b0a024c87304460d8ca5f40438cd605bc0368036807300bc011866b00a6029404e80d326de01cc01b878500ea0f341b8809b01c9007e0be8177006e001604688b8800700bc000802500f500060348053014a009401580010b7e005c024802901b2138c02586b11f9a13bc00288070e72000c23c8039075a0c741b48fed1f8e084c7da400581b21ad43588079010a30c40044003900e1ce423c80390c9d0006011804d00d200ac00086df017a030c00e80d91f9a204422280610e06017c00187db01ca134c0be8004800701a400e802b01b23f3440884450d6200bc00a804d000601c4099820b0aaa1ef4002400380a601a4004802b10220364222867d009a0094052800300ce134c40390a902fa007c0218165049a089c7f6831d1fe101c6029801d0012204406c84450d62008c012807114fa3cb42a7807f00161fac03e407f81120b7c52b918e80e301fc0bb800480c3036435a86b1005616fc011804d29ba1b6403082e50a82025c072820910b605bc03f813280d3014c05289bf0dbe014c8cd94bb0e1d010e4ff8b2707022c6a020c7eb0fe230aa013c02707220e145984027967a0e24593401d804a01140c0801d0592242c3e4401d830205ec03880530cfa00ac2df804d008a05d4230881110b61ce4392809120c62464037801d03260ddc3e386b1101a01e4049801f13fe002a00ec18102f6013442d87390e5600ac408853300ee014c33e80270bd2005402087b700c6049416580690fd621cc17d81d900862e2c38786cd0c1228f42ee87d312a6255494588a7085e10b4188801d17f101a60c080270016295c17d81d9009201a404784fd07f1023e0778a4880e301c40298472811b14a438f885a80f70e640d040798e06021403082ea801f0c041b4902c8013003c004405d847a00aa02cc07b00b9015e0148051805600042df8051009301dc8aa402980b201e402c808d1ffa0c1480540118d2a1c3402680110cfa0124014926f006e495c1ab8175203900a602486950e1a0134008867d005207cc92f402980921a54386804d002219f4358870906c60a6418e8369248240546b48175005608f4014807700464554172822280931a54386804d00221a4c02486b10d32015c33e818102ea0ddc01b83990261015e00a86950e1a0134008867d0d26012435887090d32006c02b83630ac2023c80490110fae0e645ab408f86d2494c3eb808916ad015e03b80270cfa023c0468095249e23ac072805705ca034a04ac567065e44f48eb8177043e48a2047c1f32015023602c832f06ea48ea042c0df03b21b2a041c04500e212b4048407b81060c0403d408381060c7414c923c81074914185925080f701741a983a1247101b634a86ba80d716a411780ef01e63e047b982171ee901a6034806b24d60d4c929406b86020c7c92d4069a4ee498418e927080bb0174921923b063e492202ec05d249e0c54934405d860a0dac92c400183a6000202dc0d50001015e44b800080ab07bc0004053866e0002028d2c70001013e4b48000809b054c0004049868a0002023c9a30001010699f800080732a9c000402f834e0002016d3c5000100ae4418000804f180c000402583920002011c1c30001008628f80008037187c00040158bc20002009c0010bbe277a008c5850001001600980050022353a009c21104620092008c21304563f02007c0391fbe0cbc90040099fba483418180392976483a001c6b50d6220340ec8a810219000600d8009000600540004003800600840098178800300240178003004200040d780ad28de00142cd87e70119000e00180130022000400480ad08864a9c2e381c50011000e0108013002206bc00480ad00060c4c18b830d07061cc4011800f0de6219c9a08bd70b7a16cc0d78009015a00bc4bd91ee8047004c001802102f1000e0108001004614146f48849107a01dc00180dd1afa0aa2011c009002a00840098011082a00040d780ad001e1bcc4339341280a16f42d985bf0cfa01dc001897b08720ef4610806d269a0e62010c02f0042033c0048015002602b40358399218a4abc0448fdc8043004c0008009015a0b0401781c500d6000c1cc8069011201ea009c1c10011004600481c10022004c010802f000206bc00480ad058203942f7830d0626090c1f58dbf0e6243340118317080e0bbc8f086e103c1008e0d78009015a0c4c1cd85d7217d00860d780408027004400480130382118a009c0090022000405681c5038201ac00182c10bde0e642ee8b86802300bc0d280e5019e002400a80ad218a00440358398802306940728009015a005406790c5002200040d780490026003c01082a905ea0b148c08383172a0f9c1778399109202ec1a140218012004c20c824306c220ec6be8050802710340c48001035e016c2fd85e707c6273474d401180ee004c0548009015a00540088719034a039406781af000600bc1cd930301024c6485e4013801202b400a80110e32069407280cf14d2446401784e9218a430c86384b9063900460d280e500120054056801114d2033c000802f073626ac0ba86d50db642fc81a90c7190a01a43d881d7055100460d781f10152069407280cf001202b401781c5073642fc002800304564c0a000c001001306bc0088085001202e42d2802b124e2fcc3f8805d205e0104168874f0b91))) (q (q (ReplayFast.packedGroup 5 0x33243988187071e34440ea811100c9003e0118025001d0036005800900460094007800d10764a3c0028de9000500360058009004a01dc00680110fce2eb2008c0051afa000a006c023004a0034007c7e7181d003600a8001004a001400180770a3a06242fb87e7175a318c6f486df10921af40548ee509d634442648b74801700240118001004a001400180770a3a303468e8bab08220fb42ee800b1afa067463080a90dbe0172005c02500463034002800310764a3c0a58dc080131fac002800307c20024005800d1d8220ea006c001000a000c03b8bc90a3a1af46be804f01521964640400980160024201800500060e4477e400b80460102004c00505be000a002c0530cf9000e012800900060004011802f00a6029428e802507c21fac56e8af30bba100c0d086b900560e948c88a0d25361cac0f68af31b2208740ed80048007000c000802f0a3a002c00687f116ae0304026817b04a500363f5800b804a0022001c02500060026005802a80070004011802f00a6029401281a102c60df41cf8815000600cc3f58add14262c92000c0210001001600181471039000e59387eb166500060018001003a0142000c0250002014c00294bb005e00ac11e87090dbe002401e800b0fd6528a002c00300a619f406c8477274a466c93e87bf0f8e1c3c36f89b1233e16a41b4800f060215947d54003804a014c0018181000a11dca5d80c5008e466c38786df128a01ec2d44005805e000c0c080d900a6009433e80010056068411e87090302002400280d90052008c53480fb254e007c7e64003804a000a002c005001a41ac1ab8f7c801b0da418e8f7a800b41c4836832f1efd000e017807b00060014a04808300a611dc239847124fa003431a818308ce04d42a580131491001600180530cfa0014a0386950d32004401b81750a0d0016029867d000600bc06c804502ea05ec048803700de1794233808d0f021a6c38b870f0ffa2922001c0530cfa06ec02c802902ea05ec01b86950d7619a4192855701b60fd2000c00500d2014c052800300b2008c8418125007e138c0008091002e009c0168222804f000c034803f000a01642718053014a024400b8027005b0b9438c4027800600140348023210600bc09287e710e50016001803f00d200147e68056800b000c0008053005e00b4013817b000900b603484e300ad009e001817500d20004016802500a619f40138092805b0044a03802c804f014c33e80690006008c841803f26e600040c08377032619f401d80268007000c02980690052138c33e802f009603647e680230cd61354000801f0072010c00283550092017c32086ba80bf) (ReplayFast.packedGroup 4 0x9dc15786f8800b000400381810a3a00247a5805300b603040058641054e00349748019002a006c2e185c10b7e0e941cf86b900ee515c00184eb0e1e005c13b82af277d000e83180010a3a00247a589250d72001400184e300d5003600480050006000428e934509c629a2005c009074a0e7c00081810a3a014c3a5878b1369001e00080090d7214740298a0d0f8e4a6c33a8063000e3d2c02d8015003616fc006800b151e214c401400d8cea00540458da309d5002e00480010a3a283433a86b9000e005400d85e90b7e016c7a581750102018c165872b253601340118025000a01dc22b855f291218f4005805505ca076438786cd09c61d4c064800d0022003c5b040118fd62b0c0c6400f83122eb45d28b9702ce292429285d912ba2144279400d804a00140018077025a014c2ee82070fa6252c947800d1b622aaa006c023004a2f743f58bd0801715fc17540078012000435c8a0d0f8e01dc0298007095a1a8499a92e9030600640438330801300bc0008025001a0024005800f08222d942048ce9000a000c0678077175a17dc1d883ab0766014c2ee801318c600f400880b3040e00c441d8841107e0204366928f10d6235c15b81ab04c2344409f822b023e00d408883970305004e0008025000a01dc5d680150a3a1b7c172844707a2)) (q (ReplayFast.packedGroup 1 0xe94000851d03023d2c1cf805300b60054060800b0c82191c15392e9001a00144da872300060024000851d0036170c2e085bf0d7201dc275870f002e) (ReplayFast.packedGroup 0 0x100121ae428e80530006131c4c294468007000422c8009000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok42234 : (runProg 6 (evenMask 217) (s42234,get4 s42234 0) p42234).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H4_R1_H4_R1.H3 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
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
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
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
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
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
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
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
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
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
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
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
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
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
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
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
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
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
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [12] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6121 := (m.poolC false [6, 23] [12] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6133 := (m.poolC false [6, 34] [12] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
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
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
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
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [12] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 27] [12] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [12] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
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
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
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
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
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
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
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
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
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
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h20 h39 h62 h64 h72 h76 h80 h102 h103 h108 h120
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u16 := (R u80 Z777 80)
  have u84 := (R u20 Z989 20)
  have u29 := Z1466
  have u93 := Z1467
  have u38 := (R u102 Z1924 102)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u126 := (R u62 Z3158 62)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s42234 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3324,Z6843,(R u1 Z3 1)⟩,⟨Z980,Z4326,(R Z7653 u108 108),Z980⟩,⟨(R u29 Z1555 29),Z5255,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2411 109),Z6200,(R u109 Z2411 109),(R u109 Z2411 109)⟩⟩,⟨⟨Z141,Z3566,Z7054,Z141⟩,⟨Z1142,Z4542,Z7846,Z1142⟩,⟨Z1821,Z5507,Z1821,Z1821⟩,⟨(R u49 Z2577 49),Z6408,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R Z375 u16 16),Z3759,Z7204,(R Z375 u16 16)⟩,⟨(R u93 Z1292 93),(R Z4808 u72 72),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u39 Z1990 39),Z5710,(R u39 Z1990 39),(R u39 Z1990 39)⟩,⟨(R u120 Z2872 120),Z6554,(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨(R u80 (R u76 Z608 76) 80),(R Z4012 u72 72),Z7523,(R u80 (R u76 Z608 76) 80)⟩,⟨(R u20 Z1415 20),Z5109,(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨(R Z2239 u108 108),Z6018,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3046,Z6725,Z3046,Z3046⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3384,(R Z6864 u108 108),(R u65 Z29 65)⟩,⟨(R u20 Z998 20),Z4396,Z7697,(R u20 Z998 20)⟩,⟨(R u93 Z1593 93),Z5298,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2490 49),Z6246,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3616,Z7089,(R u65 Z227 65)⟩,⟨Z1171,Z4651,Z1171,Z1171⟩,⟨Z1837,Z5541,Z1837,Z1837⟩,⟨(R u113 Z2615 113),Z6440,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u76 Z486 76),Z3816,Z7320,(R u76 Z486 76)⟩,⟨Z1333,(R Z4833 u72 72),Z1333,Z1333⟩,⟨(R u120 Z2073 120),Z5769,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u113 Z2927 113),Z6592,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u80 Z708 80),Z4124,(R Z7547 u108 108),(R u80 Z708 80)⟩,⟨(R u76 Z1451 76),Z5137,(R u76 Z1451 76),(R u76 Z1451 76)⟩,⟨(R Z2266 u12 12),Z6070,(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨(R u64 Z3063 64),Z6767,(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3455,Z6895,(R u65 Z63 65)⟩,⟨Z1042,Z4450,Z7739,Z1042⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5436,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2512 113),Z6280,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u102 Z291 102),Z3656,Z7108,(R u102 Z291 102)⟩,⟨Z1196,Z4700,Z1196,Z1196⟩,⟨Z1867,Z5601,Z1867,Z1867⟩,⟨(R u49 Z2687 49),Z6478,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨Z524,Z3857,(R Z7380 u108 108),Z524⟩,⟨Z1360,(R Z4862 u72 72),Z1360,Z1360⟩,⟨Z2156,Z5861,Z2156,Z2156⟩,⟨Z2988,(R Z6638 u108 108),Z2988,Z2988⟩⟩,⟨⟨(R u80 (R u76 Z809 76) 80),Z4171,Z7579,(R u80 (R u76 Z809 76) 80)⟩,⟨(R u93 Z1488 93),Z5180,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2320 109),Z6122,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R Z3100 u128 128),Z6806,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3510,Z6979,(R u1 Z100 1)⟩,⟨Z1116,Z4502,Z7783,Z1116⟩,⟨(R u102 Z1755 102),Z5461,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u49 Z2530 49),Z6368,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3719,Z7137,(R (R Z348 u72 72) u103 103)⟩,⟨(R Z1225 u56 56),(R Z4770 u72 72),(R Z1225 u56 56),(R Z1225 u56 56)⟩,⟨(R u102 Z1968 102),Z5656,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨Z2787,Z6514,Z2787,Z2787⟩⟩,⟨⟨(R u76 Z548 76),(R Z3978 u72 72),Z7504,(R u76 Z548 76)⟩,⟨Z1394,Z5062,Z1394,Z1394⟩,⟨Z2197,Z5986,Z2197,Z2197⟩,⟨Z3024,Z6680,Z3024,Z3024⟩⟩,⟨⟨(R u20 Z896 20),Z4215,Z7625,(R u20 Z896 20)⟩,⟨(R u62 (R u29 Z1504 29) 62),Z5223,(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u109 (R u102 Z2357 102) 109),Z6154,(R u109 (R u102 Z2357 102) 109),(R u109 (R u102 Z2357 102) 109)⟩,⟨(R Z3260 u128 128),Z6823,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3333,Z6848,(R u1 Z16 1)⟩,⟨(R Z984 u84 84),Z4350,Z7657,(R Z984 u84 84)⟩,⟨(R u29 Z1565 29),Z5262,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2424 109),Z6210,(R u109 Z2424 109),(R u109 Z2424 109)⟩⟩,⟨⟨(R u20 Z160 20),Z3575,Z7059,(R u20 Z160 20)⟩,⟨Z1146,Z4551,Z1146,Z1146⟩,⟨Z1825,Z5520,Z1825,Z1825⟩,⟨(R u49 Z2587 49),Z6416,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z406,Z3764,Z7215,Z406⟩,⟨Z1309,(R Z4814 u72 72),Z1309,Z1309⟩,⟨(R u39 Z2001 39),Z5716,(R u39 Z2001 39),(R u39 Z2001 39)⟩,⟨(R u120 Z2879 120),Z6562,(R u120 Z2879 120),(R u120 Z2879 120)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4027 u72 72),(R Z7532 u108 108),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u20 Z1422 20),Z5116,(R u20 Z1422 20),(R u20 Z1422 20)⟩,⟨Z2244,Z6030,Z2244,Z2244⟩,⟨Z3050,Z6735,Z3050,Z3050⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3397,Z6869,(R u65 Z34 65)⟩,⟨(R u20 Z1002 20),Z4404,(R Z7705 u108 108),(R u20 Z1002 20)⟩,⟨Z1606,Z5306,Z1606,Z1606⟩,⟨(R u49 Z2494 49),Z6254,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨Z247,Z3620,Z7093,Z247⟩,⟨Z1179,Z4662,Z1179,Z1179⟩,⟨Z1845,Z5567,Z1845,Z1845⟩,⟨Z2628,Z6454,Z2628,Z2628⟩⟩,⟨⟨Z495,Z3824,Z7333,Z495⟩,⟨Z1347,(R Z4839 u72 72),Z1347,Z1347⟩,⟨(R u109 Z2115 109),Z5776,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2942,Z6606,Z2942,Z2942⟩⟩,⟨⟨(R Z745 u16 16),Z4138,Z7555,(R Z745 u16 16)⟩,⟨(R Z1461 u84 84),Z5143,(R Z1461 u84 84),(R Z1461 u84 84)⟩,⟨(R u45 Z2299 45),Z6086,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3067,(R Z6772 u108 108),Z3067,Z3067⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3462,Z6947,(R u65 Z67 65)⟩,⟨(R u93 Z1077 93),Z4466,(R Z7748 u108 108),(R u93 Z1077 93)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5442,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2517 113),Z6288,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z300,Z3683,Z7112,Z300⟩,⟨Z1200,Z4708,Z1200,Z1200⟩,⟨Z1871,Z5607,Z1871,Z1871⟩,⟨(R u113 Z2720 113),Z6486,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z533 u12 12),Z3868,Z7490,(R Z533 u12 12)⟩,⟨Z1369,(R Z4886 u72 72),Z1369,Z1369⟩,⟨Z2170,Z5958,Z2170,Z2170⟩,⟨Z2996,(R Z6648 u108 108),Z2996,Z2996⟩⟩,⟨⟨(R u80 (R u76 Z822 76) 80),Z4186,Z7583,(R u80 (R u76 Z822 76) 80)⟩,⟨(R u93 Z1492 93),Z5191,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2324 109),Z6130,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R (R Z3104 u108 108) u128 128),Z6810,(R (R Z3104 u108 108) u128 128),(R (R Z3104 u108 108) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3528,Z6993,(R u1 Z104 1)⟩,⟨Z1121,Z4512,(R Z7797 u108 108),Z1121⟩,⟨Z1765,Z5468,Z1765,Z1765⟩,⟨(R u113 Z2550 113),Z6378,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R Z352 u103 103),Z3726,(R Z7145 u108 108),(R Z352 u103 103)⟩,⟨(R u120 Z1242 120),(R Z4774 u72 72),(R u120 Z1242 120),(R u120 Z1242 120)⟩,⟨(R u102 Z1973 102),Z5662,(R u102 Z1973 102),(R u102 Z1973 102)⟩,⟨(R Z2809 u56 56),Z6524,(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨Z556,(R Z3990 u72 72),Z7508,Z556⟩,⟨Z1401,Z5070,Z1401,Z1401⟩,⟨Z2210,Z5994,Z2210,Z2210⟩,⟨Z3029,Z6692,Z3029,Z3029⟩⟩,⟨⟨(R Z930 u84 84),Z4232,(R Z7636 u108 108),(R Z930 u84 84)⟩,⟨(R u29 Z1508 29),Z5229,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨Z2382,Z6170,Z2382,Z2382⟩,⟨(R u64 (R u62 Z3267 62) 64),Z6827,(R u64 (R u62 Z3267 62) 64),(R u64 (R u62 Z3267 62) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3351,Z6852,(R u65 Z21 65)⟩,⟨(R u20 Z990 20),Z4366,Z7664,(R u20 Z990 20)⟩,⟨(R u29 Z1569 29),Z5270,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u64 Z2441 64),Z6218,(R u64 Z2441 64),(R u64 Z2441 64)⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),Z3589,Z7066,(R (R Z190 u72 72) u84 84)⟩,⟨Z1154,Z4568,Z1154,Z1154⟩,⟨Z1829,Z5527,Z1829,Z1829⟩,⟨(R u49 Z2591 49),(R Z6424 u108 108),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z459,Z3773,Z7269,Z459⟩,⟨Z1321,(R Z4820 u72 72),Z1321,Z1321⟩,⟨(R u39 Z2035 39),Z5737,(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨(R (R u120 Z2888 120) u128 128),(R Z6574 u108 108),(R (R u120 Z2888 120) u128 128),(R (R u120 Z2888 120) u128 128)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4032 u72 72),Z7537,(R u109 (R u93 Z663 93) 109)⟩,⟨(R u20 Z1431 20),Z5122,(R u20 Z1431 20),(R u20 Z1431 20)⟩,⟨Z2250,Z6050,Z2250,Z2250⟩,⟨Z3054,Z6739,Z3054,Z3054⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3417,Z6887,(R u1 Z38 1)⟩,⟨(R u20 Z1006 20),Z4418,(R Z7716 u108 108),(R u20 Z1006 20)⟩,⟨(R u80 Z1640 80),Z5420,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u49 Z2502 49),Z6262,(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨Z259,Z3637,Z7098,Z259⟩,⟨Z1184,Z4675,Z1184,Z1184⟩,⟨Z1851,Z5576,Z1851,Z1851⟩,⟨(R u120 Z2659 120),Z6462,(R u120 Z2659 120),(R u120 Z2659 120)⟩⟩,⟨⟨(R u76 Z499 76),Z3847,Z7344,(R u76 Z499 76)⟩,⟨Z1352,(R Z4846 u72 72),Z1352,Z1352⟩,⟨(R u109 Z2128 109),Z5787,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u62 Z2959 62),Z6616,(R u62 Z2959 62),(R u62 Z2959 62)⟩⟩,⟨⟨Z750,Z4150,Z7568,Z750⟩,⟨(R u29 Z1473 29),Z5151,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R (R u45 Z2312 45) u61 61),Z6102,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨(R u64 Z3071 64),Z6794,(R u64 Z3071 64),(R u64 Z3071 64)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3467,(R Z6952 u108 108),(R u65 Z71 65)⟩,⟨Z1095,Z4475,Z7770,Z1095⟩,⟨(R Z1735 u38 38),Z5448,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2522,Z6354,Z2522,Z2522⟩⟩,⟨⟨(R u39 Z310 39),Z3691,Z7119,(R u39 Z310 39)⟩,⟨Z1204,(R Z4751 u72 72),Z1204,Z1204⟩,⟨(R u102 Z1954 102),Z5633,(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R u62 Z2752 62),Z6498,(R u62 Z2752 62),(R u62 Z2752 62)⟩⟩,⟨⟨(R u76 Z539 76),Z3877,(R Z7494 u108 108),(R u76 Z539 76)⟩,⟨Z1381,(R Z4893 u72 72),Z1381,Z1381⟩,⟨(R Z2183 u108 108),Z5966,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3005,Z6660,Z3005,Z3005⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4196,Z7588,(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1496 93),Z5211,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨Z2329,Z6136,Z2329,Z2329⟩,⟨(R u64 (R u62 Z3169 62) 64),Z6814,(R u64 (R u62 Z3169 62) 64),(R u64 (R u62 Z3169 62) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3538,(R Z7009 u108 108),(R u65 Z118 65)⟩,⟨Z1132,Z4527,Z7804,Z1132⟩,⟨(R Z1812 u103 103),Z5489,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2554 113),Z6386,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z359,Z3733,(R Z7152 u108 108),Z359⟩,⟨(R u29 Z1260 29),(R Z4781 u72 72),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R u39 Z1978 39),Z5671,(R u39 Z1978 39),(R u39 Z1978 39)⟩,⟨(R u120 Z2820 120),Z6538,(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨(R u76 Z593 76),(R Z3998 u72 72),Z7513,(R u76 Z593 76)⟩,⟨Z1407,Z5096,Z1407,Z1407⟩,⟨Z2215,(R Z6002 u108 108),Z2215,Z2215⟩,⟨Z3033,Z6713,Z3033,Z3033⟩⟩,⟨⟨Z934,Z4242,Z7641,Z934⟩,⟨(R u93 Z1528 93),Z5236,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2386 45),Z6184,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R u64 (R u62 Z3277 62) 64),(R Z6832 u108 108),(R u64 (R u62 Z3277 62) 64),(R u64 (R u62 Z3277 62) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3359,Z6857,(R u65 Z25 65)⟩,⟨(R u20 Z994 20),Z4378,(R Z7671 u108 108),(R u20 Z994 20)⟩,⟨(R u93 Z1583 93),Z5292,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R Z2457 u16 16),Z6226,(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨(R u1 Z207 1),Z3595,Z7085,(R u1 Z207 1)⟩,⟨Z1161,Z4587,Z1161,Z1161⟩,⟨Z1833,Z5535,Z1833,Z1833⟩,⟨(R u113 Z2605 113),Z6432,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z478,Z3799,Z7309,Z478⟩,⟨Z1328,(R Z4826 u72 72),Z1328,Z1328⟩,⟨(R (R Z2056 u38 38) u56 56),Z5744,(R (R Z2056 u38 38) u56 56),(R (R Z2056 u38 38) u56 56)⟩,⟨(R (R u120 Z2892 120) u128 128),Z6582,(R (R u120 Z2892 120) u128 128),(R (R u120 Z2892 120) u128 128)⟩⟩,⟨⟨(R Z692 u16 16),(R Z4046 u72 72),Z7542,(R Z692 u16 16)⟩,⟨Z1443,Z5128,Z1443,Z1443⟩,⟨Z2259,Z6058,Z2259,Z2259⟩,⟨(R u64 Z3059 64),Z6743,(R u64 Z3059 64),(R u64 Z3059 64)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3430,Z6891,(R u1 Z42 1)⟩,⟨(R u20 Z1010 20),Z4426,Z7733,(R u20 Z1010 20)⟩,⟨(R Z1654 u128 128),Z5428,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u113 Z2508 113),Z6272,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z281,Z3644,Z7102,Z281⟩,⟨Z1192,Z4684,Z1192,Z1192⟩,⟨Z1860,Z5587,Z1860,Z1860⟩,⟨(R u120 Z2671 120),Z6470,(R u120 Z2671 120),(R u120 Z2671 120)⟩⟩,⟨⟨Z503,Z3853,Z7362,Z503⟩,⟨Z1356,(R Z4853 u72 72),Z1356,Z1356⟩,⟨Z2150,Z5846,Z2150,Z2150⟩,⟨Z2975,(R Z6630 u108 108),Z2975,Z2975⟩⟩,⟨⟨Z776,Z4165,Z7572,Z776⟩,⟨(R u93 Z1484 93),Z5173,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2316 109),Z6116,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3082,(R Z6799 u108 108),Z3082,Z3082⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3500,Z6973,(R u1 Z90 1)⟩,⟨Z1107,Z4492,(R Z7776 u108 108),Z1107⟩,⟨(R u102 Z1750 102),Z5454,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R u49 Z2526 49),Z6360,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z321,Z3713,Z7123,Z321⟩,⟨(R u20 Z1212 20),(R Z4763 u72 72),(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨(R u102 Z1963 102),Z5644,(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R u102 Z2770 102),(R Z6506 u108 108),(R u102 Z2770 102),(R u102 Z2770 102)⟩⟩,⟨⟨(R u76 Z544 76),Z3881,Z7499,(R u76 Z544 76)⟩,⟨Z1385,Z5058,Z1385,Z1385⟩,⟨Z2187,Z5978,Z2187,Z2187⟩,⟨Z3020,Z6668,Z3020,Z3020⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4207,Z7606,(R u113 (R u65 Z875 65) 113)⟩,⟨Z1500,Z5217,Z1500,Z1500⟩,⟨(R u62 (R u45 Z2335 45) 62),(R Z6144 u108 108),(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,⟨(R Z3237 u61 61),Z6819,(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3547,Z7039,(R u65 Z128 65)⟩,⟨Z1137,Z4533,(R Z7825 u108 108),Z1137⟩,⟨(R Z1817 u103 103),Z5496,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2558 113),Z6396,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z366,Z3739,Z7161,Z366⟩,⟨Z1278,(R Z4801 u72 72),Z1278,Z1278⟩,⟨(R u39 Z1984 39),Z5695,(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R Z2839 u103 103),Z6546,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R u76 Z599 76),(R Z4005 u72 72),Z7517,(R u76 Z599 76)⟩,⟨Z1411,Z5102,Z1411,Z1411⟩,⟨Z2235,Z6010,Z2235,Z2235⟩,⟨Z3038,Z6721,Z3038,Z3038⟩⟩,⟨⟨(R u20 Z943 20),Z4314,Z7646,(R u20 Z943 20)⟩,⟨(R u93 Z1534 93),Z5246,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 (R u39 Z2396 39) 45),Z6192,(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,⟨Z3318,Z6839,Z3318,Z3318⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3325,Z6844,(R u1 Z5 1)⟩,⟨Z981,Z4330,Z7654,Z981⟩,⟨(R u29 Z1556 29),Z5257,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2412 109),Z6204,(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨(R u20 Z147 20),Z3570,Z7055,(R u20 Z147 20)⟩,⟨Z1143,Z4543,Z1143,Z1143⟩,⟨Z1822,Z5510,Z1822,Z1822⟩,⟨(R u49 Z2578 49),Z6410,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R Z377 u16 16),Z3761,Z7206,(R Z377 u16 16)⟩,⟨(R u93 Z1293 93),(R Z4810 u72 72),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u39 Z1996 39),Z5711,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R u120 Z2873 120),Z6556,(R u120 Z2873 120),(R u120 Z2873 120)⟩⟩,⟨⟨(R (R u76 Z615 76) u108 108),(R Z4022 u72 72),(R Z7524 u108 108),(R (R u76 Z615 76) u108 108)⟩,⟨Z1417,Z5110,Z1417,Z1417⟩,⟨(R Z2240 u108 108),Z6020,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3047,Z6731,Z3047,Z3047⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3392,(R Z6865 u108 108),(R u65 Z30 65)⟩,⟨(R u20 Z999 20),Z4399,(R Z7698 u108 108),(R u20 Z999 20)⟩,⟨(R u93 Z1594 93),Z5300,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2491 49),Z6248,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3617,Z7090,(R u65 Z232 65)⟩,⟨Z1172,Z4652,Z1172,Z1172⟩,⟨Z1838,Z5545,Z1838,Z1838⟩,⟨(R u113 Z2616 113),Z6444,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u76 Z488 76),Z3820,Z7321,(R u76 Z488 76)⟩,⟨Z1335,(R Z4835 u72 72),Z1335,Z1335⟩,⟨Z2083,Z5771,Z2083,Z2083⟩,⟨(R u113 Z2928 113),Z6596,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z722,Z4134,(R Z7549 u108 108),Z722⟩,⟨Z1452,Z5138,Z1452,Z1452⟩,⟨(R Z2267 u12 12),(R Z6074 u108 108),(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨(R u64 Z3064 64),Z6769,(R u64 Z3064 64),(R u64 Z3064 64)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3456,Z6920,(R u65 Z64 65)⟩,⟨(R u29 Z1044 29),Z4451,(R Z7741 u108 108),(R u29 Z1044 29)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5437,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2513 113),Z6282,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u102 Z292 102),Z3658,Z7109,(R u102 Z292 102)⟩,⟨Z1197,Z4705,Z1197,Z1197⟩,⟨(R Z1868 u108 108),Z5602,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u113 Z2708 113),Z6480,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z525,Z3861,Z7390,Z525⟩,⟨Z1362,(R Z4863 u72 72),Z1362,Z1362⟩,⟨Z2157,Z5867,Z2157,Z2157⟩,⟨(R Z2993 u126 126),(R Z6640 u108 108),(R Z2993 u126 126),(R Z2993 u126 126)⟩⟩,⟨⟨(R u80 (R u76 Z810 76) 80),Z4172,Z7580,(R u80 (R u76 Z810 76) 80)⟩,⟨(R u93 Z1489 93),Z5182,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2321 109),Z6124,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R (R Z3101 u108 108) u128 128),Z6807,(R (R Z3101 u108 108) u128 128),(R (R Z3101 u108 108) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3512,Z6984,(R u1 Z101 1)⟩,⟨Z1117,Z4503,Z7785,Z1117⟩,⟨(R u102 Z1756 102),Z5463,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u49 Z2531 49),Z6370,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3721,(R Z7138 u108 108),(R (R Z349 u72 72) u103 103)⟩,⟨Z1229,(R Z4771 u72 72),Z1229,Z1229⟩,⟨(R u102 Z1969 102),Z5657,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u39 Z2803 39),Z6516,(R u39 Z2803 39),(R u39 Z2803 39)⟩⟩,⟨⟨Z551,(R Z3979 u72 72),(R Z7505 u108 108),Z551⟩,⟨Z1395,Z5066,Z1395,Z1395⟩,⟨Z2198,Z5988,Z2198,Z2198⟩,⟨Z3025,Z6682,Z3025,Z3025⟩⟩,⟨⟨Z908,Z4216,Z7630,Z908⟩,⟨(R u29 Z1505 29),Z5224,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 (R u102 Z2360 102) 109),Z6156,(R u109 (R u102 Z2360 102) 109),(R u109 (R u102 Z2360 102) 109)⟩,⟨(R Z3261 u128 128),Z6824,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3335,(R Z6849 u108 108),(R u1 Z18 1)⟩,⟨(R Z985 u84 84),Z4351,Z7658,(R Z985 u84 84)⟩,⟨(R u29 Z1566 29),Z5263,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R Z2433 u103 103),Z6212,(R Z2433 u103 103),(R Z2433 u103 103)⟩⟩,⟨⟨(R Z163 u12 12),Z3577,Z7060,(R Z163 u12 12)⟩,⟨Z1147,Z4552,Z1147,Z1147⟩,⟨Z1826,Z5521,Z1826,Z1826⟩,⟨(R u49 Z2588 49),Z6418,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u1 Z408 1),Z3765,Z7227,(R u1 Z408 1)⟩,⟨Z1310,(R Z4815 u72 72),Z1310,Z1310⟩,⟨(R u39 Z2002 39),Z5732,(R u39 Z2002 39),(R u39 Z2002 39)⟩,⟨(R u120 Z2882 120),Z6564,(R u120 Z2882 120),(R u120 Z2882 120)⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R Z4028 u72 72),Z7533,(R u45 (R u29 Z638 29) 45)⟩,⟨(R u20 Z1424 20),Z5117,(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨Z2245,Z6034,Z2245,Z2245⟩,⟨Z3051,Z6736,Z3051,Z3051⟩⟩⟩,⟨⟨⟨Z35,Z3399,Z6871,Z35⟩,⟨(R u20 Z1003 20),Z4410,Z7706,(R u20 Z1003 20)⟩,⟨(R u64 Z1624 64),Z5311,(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u49 Z2496 49),Z6256,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z249,Z3632,Z7095,Z249⟩,⟨Z1180,Z4663,Z1180,Z1180⟩,⟨Z1847,Z5571,Z1847,Z1847⟩,⟨(R u20 Z2644 20),Z6456,(R u20 Z2644 20),(R u20 Z2644 20)⟩⟩,⟨⟨(R u76 Z496 76),Z3825,Z7334,(R u76 Z496 76)⟩,⟨Z1348,(R Z4842 u72 72),Z1348,Z1348⟩,⟨(R u109 Z2116 109),Z5778,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2946,Z6608,Z2946,Z2946⟩⟩,⟨⟨(R Z746 u16 16),Z4143,Z7559,(R Z746 u16 16)⟩,⟨(R u29 Z1468 29),Z5145,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2302 45),Z6090,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3068,Z6773,Z3068,Z3068⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3463,Z6948,(R u65 Z68 65)⟩,⟨(R u93 Z1082 93),Z4468,(R Z7751 u108 108),(R u93 Z1082 93)⟩,⟨Z1712,Z5443,Z1712,Z1712⟩,⟨(R u113 Z2518 113),Z6349,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z302,Z3684,Z7113,Z302⟩,⟨Z1201,Z4726,Z1201,Z1201⟩,⟨(R u109 (R u102 Z1905 102) 109),Z5610,(R u109 (R u102 Z1905 102) 109),(R u109 (R u102 Z1905 102) 109)⟩,⟨Z2731,Z6488,Z2731,Z2731⟩⟩,⟨⟨(R Z534 u12 12),Z3873,Z7491,(R Z534 u12 12)⟩,⟨Z1370,(R Z4888 u72 72),Z1370,Z1370⟩,⟨Z2171,Z5960,Z2171,Z2171⟩,⟨(R Z2997 u126 126),Z6654,(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨(R u80 (R Z827 u72 72) 80),Z4187,Z7584,(R u80 (R Z827 u72 72) 80)⟩,⟨(R u93 Z1493 93),Z5208,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2325 109),Z6132,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z6811 u108 108),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3531,Z7001,(R u65 Z115 65)⟩,⟨Z1122,Z4514,(R Z7799 u108 108),Z1122⟩,⟨(R u39 Z1770 39),Z5470,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u113 Z2551 113),Z6380,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z354,Z3729,Z7146,Z354⟩,⟨(R (R Z1248 u72 72) u84 84),(R Z4777 u72 72),(R (R Z1248 u72 72) u84 84),(R (R Z1248 u72 72) u84 84)⟩,⟨(R u102 Z1974 102),Z5666,(R u102 Z1974 102),(R u102 Z1974 102)⟩,⟨(R u120 Z2815 120),Z6528,(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨Z557,(R Z3994 u72 72),Z7509,Z557⟩,⟨Z1403,Z5072,Z1403,Z1403⟩,⟨Z2211,Z5996,Z2211,Z2211⟩,⟨Z3030,Z6694,Z3030,Z3030⟩⟩,⟨⟨(R Z931 u84 84),Z4234,Z7637,(R Z931 u84 84)⟩,⟨(R u62 (R u29 Z1509 29) 62),Z5230,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u45 Z2383 45),Z6172,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R u64 (R u62 Z3268 62) 64),Z6829,(R u64 (R u62 Z3268 62) 64),(R u64 (R u62 Z3268 62) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3352,Z6853,(R u65 Z22 65)⟩,⟨(R u20 Z991 20),Z4367,(R Z7667 u108 108),(R u20 Z991 20)⟩,⟨(R u93 Z1580 93),Z5272,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2446,Z6220,Z2446,Z2446⟩⟩,⟨⟨(R u1 Z195 1),Z3591,Z7082,(R u1 Z195 1)⟩,⟨Z1155,Z4571,Z1155,Z1155⟩,⟨Z1830,Z5529,Z1830,Z1830⟩,⟨(R u113 Z2602 113),Z6426,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z465,Z3774,Z7285,Z465⟩,⟨Z1322,(R Z4821 u72 72),Z1322,Z1322⟩,⟨(R u39 Z2037 39),Z5738,(R u39 Z2037 39),(R u39 Z2037 39)⟩,⟨(R u120 Z2889 120),(R Z6576 u108 108),(R u120 Z2889 120),(R u120 Z2889 120)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4038 u72 72),(R Z7539 u108 108),(R u109 (R u93 Z664 93) 109)⟩,⟨(R Z1436 u12 12),Z5124,(R Z1436 u12 12),(R Z1436 u12 12)⟩,⟨Z2253,Z6052,Z2253,Z2253⟩,⟨Z3055,Z6740,Z3055,Z3055⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3418,Z6888,(R u1 Z39 1)⟩,⟨(R u20 Z1007 20),Z4419,Z7718,(R u20 Z1007 20)⟩,⟨(R u80 Z1644 80),Z5424,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u49 Z2505 49),(R Z6266 u108 108),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z261,Z3639,Z7099,Z261⟩,⟨Z1186,Z4676,Z1186,Z1186⟩,⟨Z1854,Z5578,Z1854,Z1854⟩,⟨(R u120 Z2660 120),Z6464,(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨(R u76 Z500 76),Z3848,(R Z7346 u108 108),(R u76 Z500 76)⟩,⟨Z1353,(R Z4848 u72 72),Z1353,Z1353⟩,⟨Z2136,Z5838,Z2136,Z2136⟩,⟨Z2962,Z6620,Z2962,Z2962⟩⟩,⟨⟨(R u80 Z755 80),Z4151,Z7569,(R u80 Z755 80)⟩,⟨(R u29 Z1474 29),Z5152,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2313 109),Z6108,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3072,Z6795,Z3072,Z3072⟩⟩⟩,⟨⟨⟨Z87,Z3491,Z6956,Z87⟩,⟨Z1099,Z4487,Z7772,Z1099⟩,⟨Z1736,Z5449,Z1736,Z1736⟩,⟨(R u49 Z2523 49),Z6356,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z314,Z3707,Z7120,Z314⟩,⟨(R u20 Z1206 20),(R Z4754 u72 72),(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨(R u102 Z1956 102),Z5635,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R (R Z2757 u38 38) u56 56),Z6500,(R (R Z2757 u38 38) u56 56),(R (R Z2757 u38 38) u56 56)⟩⟩,⟨⟨(R u76 Z541 76),Z3878,Z7495,(R u76 Z541 76)⟩,⟨Z1382,(R Z4895 u72 72),Z1382,Z1382⟩,⟨(R Z2184 u108 108),Z5968,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z3006,Z6662,Z3006,Z3006⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4198,(R Z7590 u108 108),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1497 93),Z5212,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2330 45),Z6138,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u62 (R Z3183 u61 61) 62),Z6815,(R u62 (R Z3183 u61 61) 62),(R u62 (R Z3183 u61 61) 62)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3539,Z7010,(R u65 Z125 65)⟩,⟨Z1133,Z4530,Z7805,Z1133⟩,⟨(R Z1813 u103 103),Z5491,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2555 113),Z6388,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z360,Z3735,(R Z7154 u108 108),Z360⟩,⟨(R u29 Z1261 29),(R Z4783 u72 72),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u39 Z1980 39),Z5688,(R u39 Z1980 39),(R u39 Z1980 39)⟩,⟨(R u120 Z2822 120),Z6540,(R u120 Z2822 120),(R u120 Z2822 120)⟩⟩,⟨⟨(R u76 Z594 76),(R Z4001 u72 72),Z7514,(R u76 Z594 76)⟩,⟨Z1408,Z5097,Z1408,Z1408⟩,⟨Z2229,(R Z6004 u108 108),Z2229,Z2229⟩,⟨Z3034,Z6717,Z3034,Z3034⟩⟩,⟨⟨Z936,Z4243,Z7643,Z936⟩,⟨(R u93 Z1529 93),Z5237,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 (R u39 Z2393 39) 45),Z6186,(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,⟨(R u64 (R u62 Z3280 62) 64),Z6833,(R u64 (R u62 Z3280 62) 64),(R u64 (R u62 Z3280 62) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3361,Z6860,(R u65 Z26 65)⟩,⟨(R u20 Z995 20),Z4379,Z7675,(R u20 Z995 20)⟩,⟨(R u93 Z1590 93),Z5293,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u80 Z2470 80),Z6238,(R u80 Z2470 80),(R u80 Z2470 80)⟩⟩,⟨⟨Z218,Z3613,Z7086,Z218⟩,⟨Z1167,Z4588,Z1167,Z1167⟩,⟨Z1834,Z5536,Z1834,Z1834⟩,⟨(R u113 Z2612 113),Z6434,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R Z480 u12 12),Z3811,Z7311,(R Z480 u12 12)⟩,⟨Z1329,(R Z4827 u72 72),Z1329,Z1329⟩,⟨(R u102 Z2067 102),Z5746,(R u102 Z2067 102),(R u102 Z2067 102)⟩,⟨Z2893,Z6584,Z2893,Z2893⟩⟩,⟨⟨(R Z694 u16 16),(R Z4047 u72 72),Z7543,(R Z694 u16 16)⟩,⟨(R u76 Z1445 76),Z5132,(R u76 Z1445 76),(R u76 Z1445 76)⟩,⟨Z2263,Z6062,Z2263,Z2263⟩,⟨Z3060,Z6745,Z3060,Z3060⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3451,Z6892,(R u1 Z44 1)⟩,⟨(R u20 Z1012 20),Z4427,(R Z7734 u108 108),(R u20 Z1012 20)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5430,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2509 113),Z6274,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u102 Z282 102),Z3647,Z7104,(R u102 Z282 102)⟩,⟨Z1193,Z4692,Z1193,Z1193⟩,⟨Z1863,Z5593,Z1863,Z1863⟩,⟨(R Z2678 u84 84),Z6472,(R Z2678 u84 84),(R Z2678 u84 84)⟩⟩,⟨⟨Z504,Z3854,Z7367,Z504⟩,⟨Z1357,(R Z4854 u72 72),Z1357,Z1357⟩,⟨Z2151,Z5851,Z2151,Z2151⟩,⟨Z2976,(R Z6632 u108 108),Z2976,Z2976⟩⟩,⟨⟨(R u80 (R u76 Z804 76) 80),Z4167,Z7573,(R u80 (R u76 Z804 76) 80)⟩,⟨(R u93 Z1485 93),Z5175,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2317 109),Z6118,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3087,Z6800,Z3087,Z3087⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3503,Z6974,(R u1 Z91 1)⟩,⟨Z1108,Z4494,(R Z7778 u108 108),Z1108⟩,⟨Z1752,Z5457,Z1752,Z1752⟩,⟨(R u49 Z2527 49),Z6362,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z340,Z3715,Z7125,Z340⟩,⟨(R u20 Z1213 20),(R Z4765 u72 72),(R u20 Z1213 20),(R u20 Z1213 20)⟩,⟨(R u102 Z1965 102),Z5646,(R u102 Z1965 102),(R u102 Z1965 102)⟩,⟨(R u120 (R u102 Z2772 102) 120),(R Z6508 u108 108),(R u120 (R u102 Z2772 102) 120),(R u120 (R u102 Z2772 102) 120)⟩⟩,⟨⟨(R u76 Z545 76),Z3884,Z7501,(R u76 Z545 76)⟩,⟨Z1386,Z5059,Z1386,Z1386⟩,⟨(R Z2188 u108 108),Z5980,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3021,Z6674,Z3021,Z3021⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4208,(R Z7612 u108 108),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1501 29),Z5219,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2336 45),Z6146,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3255,Z6820,Z3255,Z3255⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3553,Z7040,(R u65 Z129 65)⟩,⟨Z1138,Z4534,(R Z7830 u108 108),Z1138⟩,⟨Z1818,Z5498,Z1818,Z1818⟩,⟨Z2574,Z6402,Z2574,Z2574⟩⟩,⟨⟨Z369,Z3741,Z7165,Z369⟩,⟨(R u93 Z1281 93),(R Z4802 u72 72),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u39 Z1986 39),Z5699,(R u39 Z1986 39),(R u39 Z1986 39)⟩,⟨(R u120 Z2867 120),Z6548,(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨(R u80 (R u76 Z602 76) 80),(R Z4006 u72 72),Z7519,(R u80 (R u76 Z602 76) 80)⟩,⟨Z1412,Z5103,Z1412,Z1412⟩,⟨(R Z2236 u108 108),Z6012,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3042,Z6722,Z3042,Z3042⟩⟩,⟨⟨Z953,Z4316,Z7649,Z953⟩,⟨(R Z1552 u126 126),Z5247,(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R u45 (R u39 Z2397 39) 45),Z6194,(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩,⟨Z3319,Z6840,Z3319,Z3319⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3326,Z6845,(R u1 Z9 1)⟩,⟨Z982,Z4332,Z7655,Z982⟩,⟨(R u29 Z1557 29),Z5258,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 Z2420 109),(R Z6206 u108 108),(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨(R u20 Z153 20),Z3572,Z7056,(R u20 Z153 20)⟩,⟨Z1144,Z4544,Z1144,Z1144⟩,⟨Z1823,Z5516,Z1823,Z1823⟩,⟨(R u49 Z2579 49),Z6412,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R Z378 u16 16),Z3762,Z7207,(R Z378 u16 16)⟩,⟨Z1304,(R Z4812 u72 72),Z1304,Z1304⟩,⟨(R u39 Z1998 39),Z5712,(R u39 Z1998 39),(R u39 Z1998 39)⟩,⟨(R u120 Z2876 120),Z6558,(R u120 Z2876 120),(R u120 Z2876 120)⟩⟩,⟨⟨Z618,(R Z4024 u72 72),Z7525,Z618⟩,⟨(R u20 Z1418 20),Z5112,(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨Z2241,Z6022,Z2241,Z2241⟩,⟨Z3048,Z6732,Z3048,Z3048⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3393,(R Z6866 u108 108),(R u65 Z31 65)⟩,⟨(R u20 Z1000 20),Z4402,Z7699,(R u20 Z1000 20)⟩,⟨(R u93 Z1595 93),Z5302,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2492 49),Z6250,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3618,Z7091,(R u65 Z233 65)⟩,⟨Z1173,Z4655,Z1173,Z1173⟩,⟨Z1840,Z5546,Z1840,Z1840⟩,⟨(R u113 Z2617 113),Z6450,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u76 Z489 76),Z3821,Z7330,(R u76 Z489 76)⟩,⟨Z1342,(R Z4837 u72 72),Z1342,Z1342⟩,⟨(R u45 Z2084 45),Z5773,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u113 Z2933 113),(R Z6602 u108 108),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z724,Z4135,Z7552,Z724⟩,⟨(R u76 Z1455 76),Z5141,(R u76 Z1455 76),(R u76 Z1455 76)⟩,⟨(R Z2268 u12 12),Z6078,(R Z2268 u12 12),(R Z2268 u12 12)⟩,⟨(R u64 Z3065 64),Z6770,(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3458,Z6924,(R u65 Z65 65)⟩,⟨(R u93 Z1070 93),Z4452,Z7742,(R u93 Z1070 93)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5438,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2514 113),Z6284,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u102 Z293 102),Z3680,Z7110,(R u102 Z293 102)⟩,⟨Z1198,Z4706,Z1198,Z1198⟩,⟨(R Z1869 u108 108),Z5603,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u113 Z2714 113),Z6482,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z530,Z3863,Z7395,Z530⟩,⟨Z1366,(R Z4867 u72 72),Z1366,Z1366⟩,⟨Z2159,Z5954,Z2159,Z2159⟩,⟨(R Z2994 u126 126),(R Z6642 u108 108),(R Z2994 u126 126),(R Z2994 u126 126)⟩⟩,⟨⟨(R u80 (R u76 Z815 76) 80),Z4178,(R Z7581 u108 108),(R u80 (R u76 Z815 76) 80)⟩,⟨(R u93 Z1490 93),Z5184,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2322 109),Z6126,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R Z3102 u108 108),Z6808,(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3514,Z6987,(R u1 Z102 1)⟩,⟨Z1118,Z4504,Z7789,Z1118⟩,⟨(R u102 Z1757 102),Z5466,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u49 Z2532 49),Z6372,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z3724,Z7139,(R (R Z350 u72 72) u103 103)⟩,⟨(R u120 Z1231 120),(R Z4772 u72 72),(R u120 Z1231 120),(R u120 Z1231 120)⟩,⟨(R u102 Z1971 102),Z5658,(R u102 Z1971 102),(R u102 Z1971 102)⟩,⟨(R u39 Z2806 39),Z6518,(R u39 Z2806 39),(R u39 Z2806 39)⟩⟩,⟨⟨Z554,(R Z3982 u72 72),Z7506,Z554⟩,⟨Z1396,Z5067,Z1396,Z1396⟩,⟨Z2199,Z5990,Z2199,Z2199⟩,⟨Z3026,Z6684,Z3026,Z3026⟩⟩,⟨⟨Z926,Z4229,Z7634,Z926⟩,⟨(R u29 Z1506 29),Z5225,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2362 109),Z6158,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3263,Z6825,Z3263,Z3263⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3337,Z6850,(R u65 Z19 65)⟩,⟨(R Z986 u84 84),Z4352,(R Z7660 u108 108),(R Z986 u84 84)⟩,⟨(R u29 Z1567 29),Z5265,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨Z2435,Z6214,Z2435,Z2435⟩⟩,⟨⟨(R u76 Z176 76),Z3582,(R Z7061 u108 108),(R u76 Z176 76)⟩,⟨Z1148,Z4561,Z1148,Z1148⟩,⟨Z1827,Z5525,Z1827,Z1827⟩,⟨(R u49 Z2589 49),Z6420,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u65 Z434 65),Z3767,Z7235,(R u65 Z434 65)⟩,⟨Z1315,(R Z4816 u72 72),Z1315,Z1315⟩,⟨(R u39 Z2003 39),Z5733,(R u39 Z2003 39),(R u39 Z2003 39)⟩,⟨(R u120 Z2885 120),Z6570,(R u120 Z2885 120),(R u120 Z2885 120)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z4030 u72 72),Z7534,(R u109 (R u93 Z654 93) 109)⟩,⟨Z1426,Z5120,Z1426,Z1426⟩,⟨Z2247,Z6036,Z2247,Z2247⟩,⟨Z3052,Z6737,Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3412,Z6872,(R u1 Z36 1)⟩,⟨(R u20 Z1004 20),Z4411,Z7709,(R u20 Z1004 20)⟩,⟨(R Z1627 u16 16),Z5418,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u49 Z2498 49),Z6258,(R u49 Z2498 49),(R u49 Z2498 49)⟩⟩,⟨⟨Z250,Z3633,Z7096,Z250⟩,⟨Z1181,Z4664,Z1181,Z1181⟩,⟨Z1848,Z5572,Z1848,Z1848⟩,⟨(R u20 Z2648 20),Z6458,(R u20 Z2648 20),(R u20 Z2648 20)⟩⟩,⟨⟨(R u76 Z497 76),Z3830,(R Z7336 u108 108),(R u76 Z497 76)⟩,⟨Z1349,(R Z4843 u72 72),Z1349,Z1349⟩,⟨(R u109 Z2121 109),Z5780,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u62 Z2947 62),Z6610,(R u62 Z2947 62),(R u62 Z2947 62)⟩⟩,⟨⟨(R Z747 u16 16),Z4146,Z7564,(R Z747 u16 16)⟩,⟨(R u29 Z1469 29),Z5147,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2306 45),Z6092,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u64 Z3069 64),Z6777,(R u64 Z3069 64),(R u64 Z3069 64)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3464,Z6950,(R u65 Z69 65)⟩,⟨(R u93 Z1083 93),Z4470,Z7761,(R u93 Z1083 93)⟩,⟨(R Z1733 u38 38),Z5444,(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R u113 Z2519 113),Z6350,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z308,Z3686,Z7115,Z308⟩,⟨(R u20 Z1202 20),Z4727,(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨(R u109 (R u102 Z1906 102) 109),Z5612,(R u109 (R u102 Z1906 102) 109),(R u109 (R u102 Z1906 102) 109)⟩,⟨Z2734,Z6494,Z2734,Z2734⟩⟩,⟨⟨(R Z536 u12 12),Z3874,Z7492,(R Z536 u12 12)⟩,⟨Z1374,(R Z4889 u72 72),Z1374,Z1374⟩,⟨Z2179,Z5962,Z2179,Z2179⟩,⟨(R Z2998 u126 126),Z6656,(R Z2998 u126 126),(R Z2998 u126 126)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4194,Z7585,(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1494 93),Z5209,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2326 109),Z6133,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6812,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3533,(R Z7002 u108 108),(R u65 Z116 65)⟩,⟨Z1124,Z4515,(R Z7800 u108 108),Z1124⟩,⟨Z1789,Z5472,Z1789,Z1789⟩,⟨(R u113 Z2552 113),Z6382,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z356,Z3730,Z7149,Z356⟩,⟨Z1254,(R Z4778 u72 72),Z1254,Z1254⟩,⟨(R u102 Z1975 102),Z5667,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u120 Z2817 120),Z6534,(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨Z564,(R Z3995 u72 72),Z7510,Z564⟩,⟨Z1404,Z5088,Z1404,Z1404⟩,⟨Z2212,Z5998,Z2212,Z2212⟩,⟨Z3031,Z6696,Z3031,Z3031⟩⟩,⟨⟨(R Z932 u84 84),Z4235,Z7638,(R Z932 u84 84)⟩,⟨(R u62 (R u29 Z1510 29) 62),Z5232,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u45 (R u39 Z2384 39) 45),Z6178,(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,⟨(R u64 Z3274 64),Z6830,(R u64 Z3274 64),(R u64 Z3274 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3353,Z6854,(R u65 Z23 65)⟩,⟨(R u20 Z992 20),Z4370,(R Z7668 u108 108),(R u20 Z992 20)⟩,⟨(R u93 Z1581 93),Z5274,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u64 Z2447 64),Z6222,(R u64 Z2447 64),(R u64 Z2447 64)⟩⟩,⟨⟨(R u1 Z200 1),Z3593,Z7083,(R u1 Z200 1)⟩,⟨Z1158,Z4572,Z1158,Z1158⟩,⟨Z1831,Z5531,Z1831,Z1831⟩,⟨(R u113 Z2603 113),Z6428,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z476,Z3793,Z7307,Z476⟩,⟨Z1323,(R Z4823 u72 72),Z1323,Z1323⟩,⟨(R u39 Z2039 39),Z5740,(R u39 Z2039 39),(R u39 Z2039 39)⟩,⟨(R (R u120 Z2890 120) u128 128),Z6578,(R (R u120 Z2890 120) u128 128),(R (R u120 Z2890 120) u128 128)⟩⟩,⟨⟨Z671,(R Z4039 u72 72),Z7540,Z671⟩,⟨Z1440,Z5126,Z1440,Z1440⟩,⟨Z2254,Z6054,Z2254,Z2254⟩,⟨(R u64 Z3057 64),(R Z6741 u108 108),(R u64 Z3057 64),(R u64 Z3057 64)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3422,Z6889,(R u1 Z40 1)⟩,⟨(R u20 Z1008 20),Z4420,Z7720,(R u20 Z1008 20)⟩,⟨(R u80 Z1646 80),Z5425,(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u113 Z2506 113),(R Z6268 u108 108),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R Z270 u38 38),Z3641,(R Z7100 u108 108),(R Z270 u38 38)⟩,⟨Z1187,Z4682,Z1187,Z1187⟩,⟨Z1856,Z5580,Z1856,Z1856⟩,⟨(R u120 Z2665 120),(R Z6466 u108 108),(R u120 Z2665 120),(R u120 Z2665 120)⟩⟩,⟨⟨(R u76 Z501 76),Z3850,Z7347,(R u76 Z501 76)⟩,⟨Z1354,(R Z4849 u72 72),Z1354,Z1354⟩,⟨Z2140,Z5840,Z2140,Z2140⟩,⟨(R u62 Z2965 62),Z6622,(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨(R u80 Z756 80),Z4152,Z7570,(R u80 Z756 80)⟩,⟨(R u29 Z1477 29),Z5154,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2314 109),Z6113,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3076,Z6797,Z3076,Z3076⟩⟩⟩,⟨⟨⟨Z88,Z3495,Z6959,Z88⟩,⟨Z1102,Z4490,Z7773,Z1102⟩,⟨(R Z1737 u38 38),Z5451,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u49 Z2524 49),Z6357,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u39 Z315 39),Z3708,(R Z7121 u108 108),(R u39 Z315 39)⟩,⟨(R u20 Z1207 20),(R Z4756 u72 72),(R u20 Z1207 20),(R u20 Z1207 20)⟩,⟨(R u102 Z1957 102),Z5638,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u120 (R u102 Z2763 102) 120),Z6502,(R u120 (R u102 Z2763 102) 120),(R u120 (R u102 Z2763 102) 120)⟩⟩,⟨⟨(R u76 Z542 76),Z3879,Z7496,(R u76 Z542 76)⟩,⟨Z1383,(R Z4897 u72 72),Z1383,Z1383⟩,⟨(R Z2185 u108 108),Z5974,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3009,Z6664,Z3009,Z3009⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4200,(R Z7598 u108 108),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1498 93),Z5215,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u62 (R u45 Z2332 45) 62),Z6140,(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,⟨Z3211,Z6816,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3540,(R Z7017 u108 108),(R u65 Z126 65)⟩,⟨Z1134,Z4531,Z7810,Z1134⟩,⟨(R Z1814 u103 103),Z5493,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2556 113),Z6390,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z363,Z3737,(R Z7155 u108 108),Z363⟩,⟨(R u29 Z1266 29),(R Z4799 u72 72),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R u39 Z1981 39),Z5690,(R u39 Z1981 39),(R u39 Z1981 39)⟩,⟨Z2828,(R Z6542 u108 108),Z2828,Z2828⟩⟩,⟨⟨(R u80 (R u76 Z596 76) 80),(R Z4002 u72 72),(R Z7515 u108 108),(R u80 (R u76 Z596 76) 80)⟩,⟨Z1409,Z5099,Z1409,Z1409⟩,⟨Z2232,Z6006,Z2232,Z2232⟩,⟨Z3035,Z6718,Z3035,Z3035⟩⟩,⟨⟨(R u20 Z941 20),Z4250,Z7644,(R u20 Z941 20)⟩,⟨(R u93 Z1531 93),Z5242,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2394 45),Z6188,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R u64 (R Z3289 u56 56) 64),Z6834,(R u64 (R Z3289 u56 56) 64),(R u64 (R Z3289 u56 56) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3373,Z6861,(R u65 Z27 65)⟩,⟨(R u20 Z996 20),Z4384,Z7680,(R u20 Z996 20)⟩,⟨(R u93 Z1591 93),Z5295,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u80 Z2476 80),Z6242,(R u80 Z2476 80),(R u80 Z2476 80)⟩⟩,⟨⟨(R u65 Z221 65),Z3614,Z7087,(R u65 Z221 65)⟩,⟨Z1169,Z4649,Z1169,Z1169⟩,⟨Z1835,Z5537,Z1835,Z1835⟩,⟨(R u113 Z2613 113),Z6436,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z481 u12 12),Z3813,Z7312,(R Z481 u12 12)⟩,⟨Z1330,(R Z4828 u72 72),Z1330,Z1330⟩,⟨(R u120 (R u102 Z2068 102) 120),Z5751,(R u120 (R u102 Z2068 102) 120),(R u120 (R u102 Z2068 102) 120)⟩,⟨(R u49 Z2895 49),Z6588,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R Z695 u16 16),Z4122,Z7544,(R Z695 u16 16)⟩,⟨Z1446,Z5133,Z1446,Z1446⟩,⟨(R Z2264 u12 12),Z6066,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z3061,Z6752,Z3061,Z3061⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3452,Z6893,(R u1 Z45 1)⟩,⟨(R u20 Z1014 20),Z4442,Z7735,(R u20 Z1014 20)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5432,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2510 113),Z6276,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u102 Z283 102),Z3649,Z7105,(R u102 Z283 102)⟩,⟨Z1194,Z4698,Z1194,Z1194⟩,⟨(R Z1865 u108 108),Z5595,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2681,Z6474,Z2681,Z2681⟩⟩,⟨⟨Z510,Z3855,(R Z7370 u108 108),Z510⟩,⟨Z1358,(R Z4856 u72 72),Z1358,Z1358⟩,⟨Z2152,Z5854,Z2152,Z2152⟩,⟨Z2986,(R Z6634 u108 108),Z2986,Z2986⟩⟩,⟨⟨(R u80 Z806 80),Z4169,Z7575,(R u80 Z806 80)⟩,⟨(R u93 Z1486 93),Z5177,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2318 109),Z6120,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3093,Z6801,Z3093,Z3093⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3505,(R Z6975 u108 108),(R u1 Z92 1)⟩,⟨Z1111,Z4495,(R Z7779 u108 108),Z1111⟩,⟨Z1753,Z5458,Z1753,Z1753⟩,⟨(R u49 Z2528 49),Z6365,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z343,Z3716,Z7126,Z343⟩,⟨Z1215,(R Z4767 u72 72),Z1215,Z1215⟩,⟨(R u102 Z1966 102),Z5651,(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨(R u120 Z2773 120),Z6510,(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨(R u76 Z546 76),Z3885,Z7502,(R u76 Z546 76)⟩,⟨Z1388,Z5060,Z1388,Z1388⟩,⟨Z2189,Z5982,Z2189,Z2189⟩,⟨Z3022,Z6676,Z3022,Z3022⟩⟩,⟨⟨Z883,Z4210,Z7618,Z883⟩,⟨(R u29 Z1502 29),Z5221,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u62 (R u45 Z2339 45) 62),Z6148,(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩,⟨(R Z3258 u128 128),Z6821,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3563,Z7041,(R u65 Z130 65)⟩,⟨Z1140,Z4535,Z7835,Z1140⟩,⟨Z1819,Z5500,Z1819,Z1819⟩,⟨Z2575,Z6404,Z2575,Z2575⟩⟩,⟨⟨Z372,Z3756,Z7202,Z372⟩,⟨(R u93 Z1286 93),(R Z4806 u72 72),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u39 Z1987 39),Z5701,(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨(R u120 Z2869 120),Z6550,(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨(R u80 (R u76 Z603 76) 80),(R Z4007 u72 72),Z7520,(R u80 (R u76 Z603 76) 80)⟩,⟨Z1413,Z5104,Z1413,Z1413⟩,⟨(R Z2237 u108 108),Z6014,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3043,Z6723,Z3043,Z3043⟩⟩,⟨⟨Z962,Z4318,Z7650,Z962⟩,⟨Z1553,Z5252,Z1553,Z1553⟩,⟨(R u45 Z2398 45),Z6196,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3320,(R Z6841 u108 108),Z3320,Z3320⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3327,Z6846,(R u1 Z15 1)⟩,⟨(R Z983 u84 84),Z4345,Z7656,(R Z983 u84 84)⟩,⟨(R u29 Z1564 29),Z5261,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2421 109),(R Z6208 u108 108),(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z154,Z3574,Z7057,Z154⟩,⟨Z1145,Z4550,Z1145,Z1145⟩,⟨Z1824,Z5518,Z1824,Z1824⟩,⟨(R u49 Z2586 49),Z6414,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R Z379 u16 16),Z3763,Z7209,(R Z379 u16 16)⟩,⟨Z1307,(R Z4813 u72 72),Z1307,Z1307⟩,⟨(R u39 Z1999 39),Z5714,(R u39 Z1999 39),(R u39 Z1999 39)⟩,⟨(R u120 Z2878 120),Z6560,(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4026 u72 72),Z7531,(R u45 (R u29 Z628 29) 45)⟩,⟨Z1420,Z5114,Z1420,Z1420⟩,⟨Z2243,Z6024,Z2243,Z2243⟩,⟨Z3049,Z6734,Z3049,Z3049⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3395,(R Z6867 u108 108),(R u65 Z32 65)⟩,⟨(R u20 Z1001 20),Z4403,Z7703,(R u20 Z1001 20)⟩,⟨Z1604,Z5304,Z1604,Z1604⟩,⟨(R u49 Z2493 49),Z6252,(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨Z244,Z3619,Z7092,Z244⟩,⟨Z1175,Z4656,Z1175,Z1175⟩,⟨Z1843,Z5550,Z1843,Z1843⟩,⟨Z2626,Z6452,Z2626,Z2626⟩⟩,⟨⟨Z492,Z3823,Z7332,Z492⟩,⟨Z1344,(R Z4838 u72 72),Z1344,Z1344⟩,⟨(R u109 Z2110 109),Z5774,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u113 Z2934 113),(R Z6604 u108 108),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z741,Z4136,Z7554,Z741⟩,⟨(R u76 Z1458 76),Z5142,(R u76 Z1458 76),(R u76 Z1458 76)⟩,⟨(R u45 Z2298 45),Z6082,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3066,Z6771,Z3066,Z3066⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3460,Z6946,(R u65 Z66 65)⟩,⟨(R u93 Z1076 93),Z4458,Z7745,(R u93 Z1076 93)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5440,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2515 113),Z6286,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R Z294 u72 72),Z3682,(R Z7111 u108 108),(R Z294 u72 72)⟩,⟨Z1199,Z4707,Z1199,Z1199⟩,⟨(R Z1870 u108 108),Z5605,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u113 Z2719 113),Z6484,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z531,Z3866,Z7489,Z531⟩,⟨Z1368,(R Z4884 u72 72),Z1368,Z1368⟩,⟨Z2161,Z5956,Z2161,Z2161⟩,⟨(R Z2995 u126 126),(R Z6644 u108 108),(R Z2995 u126 126),(R Z2995 u126 126)⟩⟩,⟨⟨(R u80 (R u76 Z816 76) 80),Z4179,Z7582,(R u80 (R u76 Z816 76) 80)⟩,⟨(R u93 Z1491 93),Z5186,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2323 109),Z6128,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R (R Z3103 u108 108) u128 128),Z6809,(R (R Z3103 u108 108) u128 128),(R (R Z3103 u108 108) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3527,Z6989,(R u1 Z103 1)⟩,⟨Z1119,Z4510,Z7794,Z1119⟩,⟨Z1762,Z5467,Z1762,Z1762⟩,⟨(R u113 Z2549 113),(R Z6374 u108 108),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z3725,Z7143,(R (R Z351 u72 72) u103 103)⟩,⟨(R u120 Z1236 120),(R Z4773 u72 72),(R u120 Z1236 120),(R u120 Z1236 120)⟩,⟨(R u102 Z1972 102),Z5660,(R u102 Z1972 102),(R u102 Z1972 102)⟩,⟨(R u39 Z2807 39),Z6520,(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨Z555,(R Z3983 u72 72),Z7507,Z555⟩,⟨Z1400,Z5068,Z1400,Z1400⟩,⟨Z2209,Z5992,Z2209,Z2209⟩,⟨Z3028,Z6690,Z3028,Z3028⟩⟩,⟨⟨Z927,Z4231,Z7635,Z927⟩,⟨(R u62 (R u29 Z1507 29) 62),Z5228,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u109 (R u102 Z2364 102) 109),Z6160,(R u109 (R u102 Z2364 102) 109),(R u109 (R u102 Z2364 102) 109)⟩,⟨(R u64 (R u62 Z3265 62) 64),Z6826,(R u64 (R u62 Z3265 62) 64),(R u64 (R u62 Z3265 62) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3339,Z6851,(R u65 Z20 65)⟩,⟨Z988,Z4358,Z7661,Z988⟩,⟨(R u29 Z1568 29),Z5267,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨Z2440,Z6216,Z2440,Z2440⟩⟩,⟨⟨(R u76 Z182 76),Z3585,Z7062,(R u76 Z182 76)⟩,⟨Z1149,Z4565,Z1149,Z1149⟩,⟨Z1828,Z5526,Z1828,Z1828⟩,⟨(R u49 Z2590 49),(R Z6422 u108 108),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z455,Z3769,Z7249,Z455⟩,⟨Z1316,(R Z4819 u72 72),Z1316,Z1316⟩,⟨Z2030,Z5735,Z2030,Z2030⟩,⟨(R (R u120 Z2887 120) u128 128),Z6572,(R (R u120 Z2887 120) u128 128),(R (R u120 Z2887 120) u128 128)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4031 u72 72),Z7535,(R u109 (R u93 Z660 93) 109)⟩,⟨(R u20 Z1428 20),Z5121,(R u20 Z1428 20),(R u20 Z1428 20)⟩,⟨Z2248,Z6046,Z2248,Z2248⟩,⟨(R u64 Z3053 64),Z6738,(R u64 Z3053 64),(R u64 Z3053 64)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3413,Z6876,(R u1 Z37 1)⟩,⟨(R u20 Z1005 20),Z4412,(R Z7712 u108 108),(R u20 Z1005 20)⟩,⟨(R u80 Z1638 80),Z5419,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u49 Z2499 49),Z6260,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z255,Z3635,Z7097,Z255⟩,⟨Z1183,Z4671,Z1183,Z1183⟩,⟨Z1850,Z5574,Z1850,Z1850⟩,⟨(R Z2649 u56 56),Z6460,(R Z2649 u56 56),(R Z2649 u56 56)⟩⟩,⟨⟨(R u76 Z498 76),Z3843,Z7341,(R u76 Z498 76)⟩,⟨Z1351,(R Z4844 u72 72),Z1351,Z1351⟩,⟨(R u109 Z2122 109),Z5782,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u62 Z2958 62),Z6614,(R u62 Z2958 62),(R u62 Z2958 62)⟩⟩,⟨⟨(R Z748 u16 16),Z4147,Z7567,(R Z748 u16 16)⟩,⟨(R u29 Z1470 29),Z5150,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2310 45),Z6094,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u64 Z3070 64),Z6793,(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3465,Z6951,(R u65 Z70 65)⟩,⟨Z1091,Z4471,(R Z7769 u108 108),Z1091⟩,⟨(R Z1734 u38 38),Z5447,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u113 Z2521 113),Z6352,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u39 Z309 39),Z3688,Z7118,(R u39 Z309 39)⟩,⟨Z1203,Z4728,Z1203,Z1203⟩,⟨(R u102 Z1951 102),Z5616,(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R u62 Z2743 62),Z6496,(R u62 Z2743 62),(R u62 Z2743 62)⟩⟩,⟨⟨(R Z537 u12 12),Z3875,Z7493,(R Z537 u12 12)⟩,⟨Z1380,(R Z4891 u72 72),Z1380,Z1380⟩,⟨Z2182,Z5964,Z2182,Z2182⟩,⟨Z2999,Z6658,Z2999,Z2999⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4195,Z7586,(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1495 93),Z5210,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2328 109),Z6134,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6813,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3536,Z7004,(R u65 Z117 65)⟩,⟨Z1127,Z4516,(R Z7801 u108 108),Z1127⟩,⟨Z1800,Z5488,Z1800,Z1800⟩,⟨(R u113 Z2553 113),Z6384,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z357,Z3732,Z7150,Z357⟩,⟨(R u29 Z1255 29),(R Z4779 u72 72),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u102 Z1976 102),Z5669,(R u102 Z1976 102),(R u102 Z1976 102)⟩,⟨(R u120 Z2818 120),Z6536,(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨(R u80 (R u76 Z592 76) 80),(R Z3996 u72 72),Z7512,(R u80 (R u76 Z592 76) 80)⟩,⟨Z1406,Z5091,Z1406,Z1406⟩,⟨Z2214,Z6000,Z2214,Z2214⟩,⟨Z3032,Z6704,Z3032,Z3032⟩⟩,⟨⟨(R Z933 u84 84),Z4236,Z7640,(R Z933 u84 84)⟩,⟨(R u93 Z1527 93),Z5234,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2385 45),Z6182,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R u64 (R u62 Z3276 62) 64),Z6831,(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3355,(R Z6856 u108 108),(R u65 Z24 65)⟩,⟨(R u20 Z993 20),Z4374,(R Z7670 u108 108),(R u20 Z993 20)⟩,⟨(R u93 Z1582 93),Z5276,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u64 Z2452 64),Z6224,(R u64 Z2452 64),(R u64 Z2452 64)⟩⟩,⟨⟨(R u1 Z201 1),Z3594,Z7084,(R u1 Z201 1)⟩,⟨Z1160,Z4579,Z1160,Z1160⟩,⟨Z1832,Z5532,Z1832,Z1832⟩,⟨(R u113 Z2604 113),Z6430,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z477,Z3794,Z7308,Z477⟩,⟨Z1327,(R Z4825 u72 72),Z1327,Z1327⟩,⟨Z2048,Z5742,Z2048,Z2048⟩,⟨(R (R u120 Z2891 120) u128 128),Z6580,(R (R u120 Z2891 120) u128 128),(R (R u120 Z2891 120) u128 128)⟩⟩,⟨⟨Z688,(R Z4040 u72 72),Z7541,Z688⟩,⟨(R u76 Z1442 76),Z5127,(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨Z2256,Z6056,Z2256,Z2256⟩,⟨(R u64 Z3058 64),Z6742,(R u64 Z3058 64),(R u64 Z3058 64)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3427,Z6890,(R u1 Z41 1)⟩,⟨(R u20 Z1009 20),Z4422,Z7725,(R u20 Z1009 20)⟩,⟨(R u80 Z1649 80),Z5426,(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u113 Z2507 113),Z6270,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R Z273 u38 38),Z3642,Z7101,(R Z273 u38 38)⟩,⟨Z1191,Z4683,Z1191,Z1191⟩,⟨Z1857,Z5585,Z1857,Z1857⟩,⟨(R u120 Z2666 120),(R Z6468 u108 108),(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨Z502,Z3852,Z7351,Z502⟩,⟨Z1355,(R Z4852 u72 72),Z1355,Z1355⟩,⟨Z2145,Z5844,Z2145,Z2145⟩,⟨Z2970,Z6624,Z2970,Z2970⟩⟩,⟨⟨(R u80 Z758 80),Z4163,(R Z7571 u108 108),(R u80 Z758 80)⟩,⟨(R (R u29 Z1483 29) u61 61),Z5156,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u109 Z2315 109),Z6114,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3080,Z6798,Z3080,Z3080⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3498,Z6971,(R u1 Z89 1)⟩,⟨Z1105,Z4491,Z7774,Z1105⟩,⟨(R u102 Z1749 102),Z5453,(R u102 Z1749 102),(R u102 Z1749 102)⟩,⟨(R u49 Z2525 49),Z6358,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u39 Z320 39),Z3710,Z7122,(R u39 Z320 39)⟩,⟨Z1209,(R Z4757 u72 72),Z1209,Z1209⟩,⟨(R u102 Z1962 102),Z5640,(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨(R u120 Z2764 120),Z6504,(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨(R u76 Z543 76),Z3880,Z7498,(R u76 Z543 76)⟩,⟨Z1384,(R Z4902 u72 72),Z1384,Z1384⟩,⟨(R Z2186 u108 108),Z5976,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3018,Z6666,Z3018,Z3018⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4202,(R Z7605 u108 108),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1499 93),Z5216,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2333 45),(R Z6142 u108 108),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u64 Z3216 64),Z6818,(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3542,Z7029,(R u65 Z127 65)⟩,⟨Z1135,Z4532,(R Z7819 u108 108),Z1135⟩,⟨Z1815,Z5494,Z1815,Z1815⟩,⟨(R u113 Z2557 113),Z6394,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z365,Z3738,(R Z7156 u108 108),Z365⟩,⟨(R u29 Z1267 29),(R Z4800 u72 72),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u39 Z1983 39),Z5693,(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨Z2831,(R Z6544 u108 108),Z2831,Z2831⟩⟩,⟨⟨(R u80 (R u76 Z597 76) 80),(R Z4003 u72 72),Z7516,(R u80 (R u76 Z597 76) 80)⟩,⟨Z1410,Z5101,Z1410,Z1410⟩,⟨Z2234,Z6008,Z2234,Z2234⟩,⟨Z3037,Z6719,Z3037,Z3037⟩⟩,⟨⟨(R u20 Z942 20),Z4251,(R Z7645 u108 108),(R u20 Z942 20)⟩,⟨(R u93 Z1532 93),Z5244,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2395 45),Z6190,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3317,Z6836,Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3375,(R Z6863 u108 108),(R u65 Z28 65)⟩,⟨(R u20 Z997 20),Z4395,Z7689,(R u20 Z997 20)⟩,⟨(R u93 Z1592 93),Z5297,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R (R Z2482 u108 108) u128 128),Z6244,(R (R Z2482 u108 108) u128 128),(R (R Z2482 u108 108) u128 128)⟩⟩,⟨⟨(R u65 Z226 65),Z3615,(R Z7088 u108 108),(R u65 Z226 65)⟩,⟨Z1170,Z4650,Z1170,Z1170⟩,⟨Z1836,Z5539,Z1836,Z1836⟩,⟨(R u113 Z2614 113),Z6438,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z483 u12 12),Z3814,Z7314,(R Z483 u12 12)⟩,⟨Z1332,(R Z4831 u72 72),Z1332,Z1332⟩,⟨(R u120 (R u102 Z2070 102) 120),Z5768,(R u120 (R u102 Z2070 102) 120),(R u120 (R u102 Z2070 102) 120)⟩,⟨(R u113 Z2921 113),Z6590,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z696,Z4123,(R Z7546 u108 108),Z696⟩,⟨(R u76 Z1449 76),Z5135,(R u76 Z1449 76),(R u76 Z1449 76)⟩,⟨(R Z2265 u12 12),Z6068,(R Z2265 u12 12),(R Z2265 u12 12)⟩,⟨Z3062,Z6756,Z3062,Z3062⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3454,(R Z6894 u108 108),(R u65 Z62 65)⟩,⟨(R u20 Z1015 20),Z4444,Z7738,(R u20 Z1015 20)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5433,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2511 113),Z6278,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z290,Z3651,Z7107,Z290⟩,⟨Z1195,Z4699,Z1195,Z1195⟩,⟨(R Z1866 u108 108),Z5598,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u49 Z2682 49),Z6476,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z512,Z3856,Z7375,Z512⟩,⟨Z1359,(R Z4858 u72 72),Z1359,Z1359⟩,⟨Z2154,Z5856,Z2154,Z2154⟩,⟨Z2987,(R Z6636 u108 108),Z2987,Z2987⟩⟩,⟨⟨(R u80 Z807 80),Z4170,Z7576,(R u80 Z807 80)⟩,⟨(R u93 Z1487 93),Z5178,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2319 109),Z6121,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R (R Z3099 u108 108) u128 128),Z6803,(R (R Z3099 u108 108) u128 128),(R (R Z3099 u108 108) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3506,Z6978,(R u1 Z99 1)⟩,⟨Z1114,Z4496,(R Z7780 u108 108),Z1114⟩,⟨Z1754,Z5459,Z1754,Z1754⟩,⟨(R u49 Z2529 49),Z6366,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R Z347 u72 72),Z3718,Z7129,(R Z347 u72 72)⟩,⟨(R u20 Z1218 20),(R Z4769 u72 72),(R u20 Z1218 20),(R u20 Z1218 20)⟩,⟨(R u102 Z1967 102),Z5653,(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u120 (R u102 Z2776 102) 120),Z6512,(R u120 (R u102 Z2776 102) 120),(R u120 (R u102 Z2776 102) 120)⟩⟩,⟨⟨(R u76 Z547 76),Z3888,Z7503,(R u76 Z547 76)⟩,⟨Z1391,Z5061,Z1391,Z1391⟩,⟨Z2193,Z5984,Z2193,Z2193⟩,⟨Z3023,Z6678,Z3023,Z3023⟩⟩,⟨⟨(R u20 Z894 20),Z4211,Z7620,(R u20 Z894 20)⟩,⟨(R u29 Z1503 29),Z5222,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2356 109),Z6150,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R Z3259 u128 128),(R Z6822 u108 108),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩⟩,⟨⟨⟨Z139,Z3564,Z7042,Z139⟩,⟨Z1141,Z4536,Z7844,Z1141⟩,⟨Z1820,Z5502,Z1820,Z1820⟩,⟨(R u49 Z2576 49),Z6406,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R Z374 u16 16),Z3758,Z7203,(R Z374 u16 16)⟩,⟨(R u93 Z1287 93),(R Z4807 u72 72),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u39 Z1989 39),Z5706,(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨(R u120 Z2870 120),Z6552,(R u120 Z2870 120),(R u120 Z2870 120)⟩⟩,⟨⟨(R u76 Z605 76),(R Z4010 u72 72),Z7522,(R u76 Z605 76)⟩,⟨Z1414,Z5108,Z1414,Z1414⟩,⟨(R Z2238 u108 108),Z6016,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3044,(R Z6724 u108 108),Z3044,Z3044⟩⟩,⟨⟨Z979,Z4322,Z7652,Z979⟩,⟨(R u29 Z1554 29),Z5253,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2409 109),Z6198,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3323,Z6842,Z3323,Z3323⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p42234 ok42234)

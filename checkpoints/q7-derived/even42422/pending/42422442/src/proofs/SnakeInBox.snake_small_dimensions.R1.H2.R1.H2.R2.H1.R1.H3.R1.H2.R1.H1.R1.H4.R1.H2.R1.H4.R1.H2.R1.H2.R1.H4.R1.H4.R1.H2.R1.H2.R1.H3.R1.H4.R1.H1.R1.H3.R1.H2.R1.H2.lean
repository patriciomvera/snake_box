import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2_R1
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
private def s25458 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1144031961552699459) (lf 57349) (lf 57349)) (node (lf 91277957943850287122169870) (lf 1144046258962284656) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 6241820749) (lf 738665111048454152) (lf 6241820749) (lf 6241820749)) (node (lf 3522845) (lf 1062977068696698950) (lf 3522845) (lf 3522845))) (node (node (lf 1006739467) (lf 1135006072748081182) (lf 1006739467) (lf 1006739467)) (node (lf 12953559213) (lf 1130494775062216712) (lf 12953559213) (lf 12953559213)) (node (lf 16443580645) (lf 1071975467966119948) (lf 16443580645) (lf 16443580645)) (lf 3490139)) (node (node (lf 2080563219) (lf 1144026466813460556) (lf 2080563219) (lf 2080563219)) (node (lf 15772262603) (lf 118757658886164) (lf 15772262603) (lf 15772262603)) (node (lf 9298226494919463764140) (lf 6125057705276382412822) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 131952670957680)) (node (node (lf 99517413531813) (lf 8855401021365870575662) (lf 99517413531813) (lf 99517413531813)) (node (lf 134704738771093) (lf 14496784452) (lf 134704738771093) (lf 134704738771093)) (node (lf 140204310323383) (lf 118758396264486) (lf 140204310323383) (lf 140204310323383)) (lf 109964048269379))) (node (node (node (lf 1335443) (lf 918826693429919772) (lf 1335443) (lf 1335443)) (node (lf 1378164161560985618) (lf 1144026468424073292) (lf 1378164161560985618) (lf 1378164161560985618)) (node (lf 9298167940976408625308) (lf 891787498379329544) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 3457325) (lf 130857454731374) (lf 3457325) (lf 3457325))) (node (node (lf 13758472325) (lf 1144019869072605214) (lf 13758472325) (lf 13758472325)) (node (lf 12819292319) (lf 135250333204488) (lf 12819292319) (lf 12819292319)) (node (lf 16577781959) (lf 747675608838094862) (lf 16577781959) (lf 16577781959)) (lf 3187075)) (node (node (lf 188425) (lf 1135007173199233068) (lf 188425) (lf 188425)) (node (lf 120960038027404) (lf 137998776270870) (lf 120960038027404) (lf 120960038027404)) (node (lf 140203773485231) (lf 891795194960723990) (lf 140203773485231) (lf 140203773485231)) (lf 1080971124496269356)) (node (node (lf 96218610196615) (lf 138551351476348) (lf 96218610196615) (lf 96218610196615)) (node (lf 122610110881991) (lf 1062958374113345606) (lf 122610110881991) (lf 122610110881991)) (node (lf 1139548161054703836) (lf 15569813552) (lf 1139548161054703836) (lf 1139548161054703836)) (lf 131954483134576))) (node (node (node (lf 11074117765) (lf 1080963976596946972) (lf 11074117765) (lf 11074117765)) (node (lf 135801968418967) (lf 1135030264285593696) (lf 135801968418967) (lf 135801968418967)) (node (lf 17114587295) (lf 6051171644292049518604) (lf 17114587295) (lf 17114587295)) (lf 3342661)) (node (node (lf 10671480971) (lf 94569274916908) (lf 10671480971) (lf 10671480971)) (node (lf 97926090784102505085681668) (lf 1062934733606715404) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1080992018976014504) (lf 1062927584633421838) (lf 1080992018976014504) (lf 1080992018976014504)) (lf 918820090991370268)) (node (node (lf 8117414155484147122316) (lf 9298122878036193493036) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 62127843434573) (lf 91269867536422) (lf 62127843434573) (lf 62127843434573)) (node (lf 7584194609) (lf 7305658340891777351716) (lf 7584194609) (lf 7584194609)) (lf 12886376611)) (node (node (lf 1044928033423917192) (lf 1135030263480287328) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1008925627905638600) (lf 16510050384) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 8523751521) (lf 135255768793136) (lf 8523751521) (lf 8523751521)) (lf 1144024269602144328))) (node (node (node (lf 13355786375) (lf 963856087936253980) (lf 13355786375) (lf 13355786375)) (node (lf 2056381) (lf 1135039055815114830) (lf 2056381) (lf 2056381)) (node (lf 1876131) (lf 891789696731316236) (lf 1876131) (lf 1876131)) (lf 3211601)) (node (node (lf 7748434236364146507923) (lf 12886278222) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1646665) (lf 1130512367651176462) (lf 1646665) (lf 1646665)) (node (lf 132507057873069) (lf 118757188468756) (lf 132507057873069) (lf 132507057873069)) (lf 918821190502998046)) (node (node (lf 1581213) (lf 900825490267897902) (lf 1581213) (lf 1581213)) (node (lf 16309199059) (lf 138001997414448) (lf 16309199059) (lf 16309199059)) (node (lf 139104664576213) (lf 891802891542118436) (lf 139104664576213) (lf 139104664576213)) (lf 12886392995)) (node (node (lf 59926403915789) (lf 1144024268729729096) (lf 59926403915789) (lf 59926403915789)) (node (lf 1810587) (lf 8707493781512778776584) (lf 1810587) (lf 1810587)) (node (lf 3293449) (lf 16376332356) (lf 3293449) (lf 3293449)) (lf 131948912164899)))) (node (node (node (node (lf 1106053) (lf 1144037459110920259) (lf 1106053) (lf 1106053)) (node (lf 855780147877691534) (lf 954873085050912840) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 6241755165) (lf 74771354484744) (lf 6241755165) (lf 6241755165)) (node (lf 3473695) (lf 15571026000) (lf 3473695) (lf 3473695))) (node (node (lf 11476787339) (lf 100066161967134) (lf 11476787339) (lf 11476787339)) (node (lf 16980091061) (lf 891797947497889800) (lf 16980091061) (lf 16980091061)) (node (lf 16443547813) (lf 6051207674188580175886) (lf 16443547813) (lf 16443547813)) (lf 3408225)) (node (node (lf 118209782145171) (lf 864786797509853228) (lf 118209782145171) (lf 118209782145171)) (node (lf 1679437) (lf 1062934734143586324) (lf 1679437) (lf 1679437)) (node (lf 69826572574799) (lf 738672807629848598) (lf 69826572574799) (lf 69826572574799)) (lf 139649252352126)) (node (node (lf 125906229469349) (lf 12886393012) (lf 125906229469349) (lf 125906229469349)) (node (lf 1098997070630109332) (lf 129752774836292) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 1144050111280365750) (lf 891803991053746214) (lf 1144050111280365750) (lf 1144050111280365750)) (lf 12886237262))) (node (node (node (lf 872488965) (lf 8264916049926136627228) (lf 872488965) (lf 872488965)) (node (lf 12282388627) (lf 131954281152590) (lf 12282388627) (lf 12282388627)) (node (lf 6510338079) (lf 1098987169856929800) (lf 6510338079) (lf 6510338079)) (node (lf 3211569) (lf 135255903895662) (lf 3211569) (lf 3211569))) (node (node (lf 95118293049477) (lf 1134993975838097438) (lf 95118293049477) (lf 95118293049477)) (node (lf 17114325151) (lf 698140415009931276) (lf 17114325151) (lf 17114325151)) (node (lf 132506789404873) (lf 118756785651726) (lf 132506789404873) (lf 132506789404873)) (lf 3506557)) (node (node (lf 253979) (lf 105564659630124) (lf 253979) (lf 253979)) (node (lf 129757137707148) (lf 1130534358420930582) (lf 129757137707148) (lf 129757137707148)) (node (lf 1080995317913796782) (lf 118757322784790) (lf 1080995317913796782) (lf 1080995317913796782)) (lf 107214464729134)) (node (node (lf 100617059360903) (lf 954875283268862028) (lf 100617059360903) (lf 100617059360903)) (node (lf 135804250415255) (lf 134153707413574) (lf 135804250415255) (lf 135804250415255)) (node (lf 9335178535360133824700) (lf 127556636950576) (lf 9335178535360133824700) (lf 9335178535360133824700)) (lf 139650862964862))) (node (node (node (lf 1006706695) (lf 918839887569453084) (lf 1006706695) (lf 1006706695)) (node (lf 1107989974220161190) (lf 1144052856703139964) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1585320401457348688) (lf 6051207673089068548108) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3293511)) (node (node (lf 11745353871) (lf 918829992770109486) (lf 11745353871) (lf 11745353871)) (node (lf 1630279) (lf 138005219213324) (lf 1630279) (lf 1630279)) (node (lf 15906726059) (lf 1071975468100337678) (lf 15906726059) (lf 15906726059)) (lf 954848888547205148)) (node (node (lf 10551960982613777399830) (lf 105565197287470) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 53331750395977) (lf 137999850012710) (lf 53331750395977) (lf 53331750395977)) (node (lf 132507124990184) (lf 90164517273636) (lf 132507124990184) (lf 132507124990184)) (lf 112163273736268)) (node (node (lf 3154485291) (lf 1144052855897833596) (lf 3154485291) (lf 3154485291)) (node (lf 123159866671304) (lf 129757942603884) (lf 123159866671304) (lf 123159866671304)) (node (lf 925793) (lf 1062958370958917700) (lf 925793) (lf 925793)) (lf 963882476215304259))) (node (node (node (lf 11208417415) (lf 9298239962830412316700) (lf 11208417415) (lf 11208417415)) (node (lf 2056383) (lf 9372026969911710318676) (lf 2056383) (lf 2056383)) (node (lf 1892515) (lf 76971183210508) (lf 1892515) (lf 1892515)) (lf 3391829)) (node (node (lf 5704491029) (lf 131954281611376) (lf 5704491029) (lf 5704491029)) (node (lf 44535120437257) (lf 138004279705614) (lf 44535120437257) (lf 44535120437257)) (node (lf 132507057823949) (lf 135249862885396) (lf 132507057823949) (lf 132507057823949)) (lf 963857187447791646)) (node (node (lf 123158188507292) (lf 963875885051199534) (lf 123158188507292) (lf 123158188507292)) (node (lf 8929188018558074372242) (lf 15570526256) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 139104664461493) (lf 8781541981979301953572) (lf 139104664461493) (lf 139104664461493)) (lf 13087719502)) (node (node (lf 130303739076749) (lf 1144026467752984652) (lf 130303739076749) (lf 130303739076749)) (node (lf 1826971) (lf 8707502788712033533960) (lf 1826971) (lf 1826971)) (node (lf 3244301) (lf 16510681156) (lf 3244301) (lf 3244301)) (lf 138551552344142)))) (node (node (node (node (lf 1597573) (lf 1144046259834699888) (lf 1597573) (lf 1597573)) (node (lf 1071961176664227982) (lf 1135017070146060360) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 16980386013) (lf 1062924286098276360) (lf 16980386013) (lf 16980386013)) (node (lf 3195173) (lf 16510550096) (lf 3195173) (lf 3195173))) (node (node (lf 24740957888523) (lf 900825489194156062) (lf 24740957888523) (lf 24740957888523)) (node (lf 1564735) (lf 118757658787848) (lf 1564735) (lf 1564735)) (node (lf 6912794663) (lf 738668408778031118) (lf 6912794663) (lf 6912794663)) (lf 3195245)) (node (node (lf 118209782145159) (lf 105565197271084) (lf 118209782145159) (lf 118209782145159)) (node (lf 59928820162573) (lf 138005085061140) (lf 59928820162573) (lf 59928820162573)) (node (lf 110620845065368920025317422) (lf 1044926383081701398) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 98967590559788)) (node (node (lf 8412490009117514285188) (lf 139650192015486) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1540282755446358086) (lf 16510050372) (lf 1540282755446358086) (lf 1540282755446358086)) (node (lf 1024123) (lf 1062940778772955174) (lf 1024123) (lf 1024123)) (lf 116561320345684))) (node (node (node (lf 2483134469) (lf 8855220867485170778140) (lf 2483134469) (lf 2483134469)) (node (lf 134702322458773) (lf 1080980471687282772) (lf 134702322458773) (lf 134702322458773)) (node (lf 8523604047) (lf 1062924286098538504) (lf 8523604047) (lf 8523604047)) (node (lf 3326259) (lf 1108016366055440492) (lf 3326259) (lf 3326259))) (node (node (lf 25840603750411) (lf 8855401012569777553438) (lf 25840603750411) (lf 25840603750411)) (node (lf 581699) (lf 85221546950668) (lf 581699) (lf 581699)) (node (lf 132506789388457) (lf 1062927584633323534) (lf 132506789388457) (lf 132506789388457)) (lf 3506559)) (node (node (lf 1269899) (lf 1080969475228827692) (lf 1269899) (lf 1269899)) (node (lf 43435743043599) (lf 891802896575283236) (lf 43435743043599) (lf 43435743043599)) (node (lf 1974385) (lf 127557845565462) (lf 1974385) (lf 1974385)) (lf 918829992434565166)) (node (node (lf 8486322021408760414342) (lf 138550545711182) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 9076798002144061571270) (lf 16846094416) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1148555360443678910) (lf 15569911856) (lf 1148555360443678910) (lf 1148555360443678910)) (lf 918844280247222339))) (node (node (node (lf 1543626759) (lf 1008911880117026844) (lf 1543626759) (lf 1543626759)) (node (lf 9076653868811560468630) (lf 1135019264605536332) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 843877) (lf 7305649320498383061004) (lf 843877) (lf 843877)) (lf 3375437)) (node (node (lf 1171593) (lf 123157383282784) (lf 1171593) (lf 1171593)) (node (lf 98531217821732469624815622) (lf 738675560569667598) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1941613) (lf 972859992816402452) (lf 1941613) (lf 1941613)) (lf 1080971123422527516)) (node (node (lf 14966579351) (lf 1135006073821823022) (lf 14966579351) (lf 14966579351)) (node (lf 12396716465226540220488) (lf 138004279902246) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 16175186152) (lf 127554355068964) (lf 16175186152) (lf 16175186152)) (lf 123157382692931)) (node (node (lf 11745452171) (lf 116561118937172) (lf 11745452171) (lf 11745452171)) (node (lf 778323) (lf 16846323944) (lf 778323) (lf 778323)) (node (lf 3227907) (lf 15569911876) (lf 3227907) (lf 3227907)) (lf 1135019264605519939))) (node (node (node (lf 1122313) (lf 900812295054622750) (lf 1122313) (lf 1122313)) (node (lf 1400987) (lf 9372081014206750490710) (lf 1400987) (lf 1400987)) (node (lf 1990851) (lf 8707754992490189996044) (lf 1990851) (lf 1990851)) (lf 3408215)) (node (node (lf 117108525670533) (lf 109962437705800) (lf 117108525670533) (lf 117108525670533)) (node (lf 128106595147913) (lf 138005219229710) (lf 128106595147913) (lf 128106595147913)) (node (lf 132507057627309) (lf 118757188567060) (lf 132507057627309) (lf 132507057627309)) (lf 1134993975838007326)) (node (node (lf 1351843) (lf 1144019870146347054) (lf 1351843) (lf 1351843)) (node (lf 12544200348022960848916) (lf 138004682096688) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 1135041812513980596) (lf 1062939679261327396) (lf 1135041812513980596) (lf 1135041812513980596)) (lf 123158390030432)) (node (node (lf 1062952877763674252) (lf 139650191573070) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 2056395) (lf 972858892499451912) (lf 2056395) (lf 2056395)) (node (lf 3211535) (lf 1062958370958999622) (lf 3211535) (lf 3211535)) (lf 1080980471888609364)))) (node (node (node (node (lf 1597575) (lf 864778000342958108) (lf 1597575) (lf 1597575)) (node (lf 1369155862660497452) (lf 963882483328925772) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 14832803997) (lf 1062924286098440200) (lf 14832803997) (lf 14832803997)) (node (lf 3211559) (lf 16510681168) (lf 3211559) (lf 3211559))) (node (node (lf 9887797121270128132100) (lf 963875883977457694) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 12953575607) (lf 1062934733338279944) (lf 12953575607) (lf 12953575607)) (node (lf 15638257831) (lf 1044925283033186318) (lf 15638257831) (lf 15638257831)) (lf 3244399)) (node (node (lf 963870385950048390) (lf 1144013272942362668) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 100344827939109294114947084) (lf 1130494776001740822) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 132507192090799) (lf 118757322686486) (lf 132507192090799) (lf 132507192090799)) (lf 107215270019116)) (node (node (lf 1324083581831888902) (lf 116561118920788) (lf 1324083581831888902) (lf 1324083581831888902)) (node (lf 1540282755446259734) (lf 118760544624710) (lf 1540282755446259734) (lf 1540282755446259734)) (node (lf 2056435) (lf 1108015261846175782) (lf 2056435) (lf 2056435)) (lf 123158187999299))) (node (node (node (lf 9463472261) (lf 1135006072613863452) (lf 9463472261) (lf 9463472261)) (node (lf 1098977826827436180) (lf 1080981571198910550) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 17114603743) (lf 127557845450760) (lf 17114603743) (lf 17114603743)) (lf 3178821)) (node (node (lf 9961593097067773902854) (lf 9372080983420424912926) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 1663171) (lf 85221547048972) (lf 1663171) (lf 1663171)) (node (lf 1080992019110461608) (lf 972886380693209102) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 100066027659292)) (node (node (lf 10478164998020038606868) (lf 918828887218683948) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 100949364644900102929465358) (lf 1062939682415673380) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7584211025) (lf 135255500701718) (lf 7584211025) (lf 7584211025)) (lf 1080959575597277230)) (node (node (lf 128104447402121) (lf 1080981570393604182) (lf 128104447402121) (lf 128104447402121)) (node (lf 123709622509781) (lf 138004547862608) (lf 123709622509781) (lf 123709622509781)) (node (lf 1040509) (lf 129756868476976) (lf 1040509) (lf 1040509)) (lf 1080973869248479299))) (node (node (node (lf 4765048839) (lf 7527172387765978988572) (lf 4765048839) (lf 4765048839)) (node (lf 1564861) (lf 1080980466318344270) (lf 1564861) (lf 1564861)) (node (lf 1892581) (lf 1098968478427414540) (lf 1892581) (lf 1892581)) (lf 3359055)) (node (node (lf 1543675923) (lf 123157517500512) (lf 1543675923) (lf 1543675923)) (node (lf 963880284776317062) (lf 137998239137806) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 68726792233005) (lf 81369229557780) (lf 68726792233005) (lf 68726792233005)) (lf 1144021518205829148)) (node (node (lf 15100797085) (lf 100067235708974) (lf 15100797085) (lf 15100797085)) (node (lf 1728595) (lf 138005219426342) (lf 1728595) (lf 1728595)) (node (lf 16443662515) (lf 118758262210596) (lf 16443662515) (lf 16443662515)) (lf 138550546030716)) (node (node (lf 1417261) (lf 138551351492732) (lf 1417261) (lf 1417261)) (node (lf 1827037) (lf 138005219999852) (lf 1827037) (lf 1827037)) (node (lf 3547567) (lf 16509435972) (lf 3547567) (lf 3547567)) (lf 1144026468625399884))) (node (node (node (lf 11342520453) (lf 8855220868584682405918) (lf 11342520453) (lf 11342520453)) (node (lf 4094009373) (lf 698139315229851656) (lf 4094009373) (lf 4094009373)) (node (lf 7315693637) (lf 1062926485121794060) (lf 7315693637) (lf 7315693637)) (lf 3359067)) (node (node (lf 954862087519248530) (lf 1144024267790205000) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 127556839325832) (lf 85222083821588) (lf 127556839325832) (lf 127556839325832)) (node (lf 9298240007368016167116) (lf 134154915315732) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 12886278211)) (node (node (lf 1351717) (lf 8855355985369596788782) (lf 1351717) (lf 1351717)) (node (lf 134704738771155) (lf 108862053597252) (lf 134704738771155) (lf 134704738771155)) (node (lf 140204310421719) (lf 1062968270321975332) (lf 140204310421719) (lf 140204310421719)) (lf 138551552819324)) (node (node (lf 26941189316623) (lf 1080987068085960800) (lf 26941189316623) (lf 26941189316623)) (node (lf 6510321749) (lf 675614716265152520) (lf 6510321749) (lf 6510321749)) (node (lf 3375389) (lf 127557845958726) (lf 3375389) (lf 3375389)) (lf 1008923970718318659))))) (node (node (node (node (node (lf 90119) (lf 1135030262339436640) (lf 90119) (lf 90119)) (node (lf 131403384971431) (lf 1144052856032051324) (lf 131403384971431) (lf 131403384971431)) (node (lf 8389369941) (lf 8707601867903835865096) (lf 8389369941) (lf 8389369941)) (node (lf 3359007) (lf 134155989467206) (lf 3359007) (lf 3359007))) (node (node (lf 9597722763) (lf 1144013272002838558) (lf 9597722763) (lf 9597722763)) (node (lf 16980123837) (lf 85221278351368) (lf 16980123837) (lf 16980123837)) (node (lf 15638241445) (lf 135255500619788) (lf 15638241445) (lf 15638241445)) (lf 3539291)) (node (node (lf 5838725143) (lf 138549740404814) (lf 5838725143) (lf 5838725143)) (node (lf 13758980235) (lf 118757188919316) (lf 13758980235) (lf 13758980235)) (node (lf 9298240007367613317292) (lf 738672805482364950) (lf 9298240007367613317292) (lf 9298240007367613317292)) (lf 131954482937968)) (node (node (lf 95119098552453) (lf 9298239972726016966702) (lf 95119098552453) (lf 95119098552453)) (node (lf 1098999269854716114) (lf 16846094404) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 140204310192311) (lf 91264834371622) (lf 140204310192311) (lf 140204310192311)) (lf 109964250579016))) (node (node (node (lf 1597587) (lf 864785696924467228) (lf 1597587) (lf 1597587)) (node (lf 12282405043) (lf 116561118134350) (lf 12282405043) (lf 12282405043)) (node (lf 6510338135) (lf 972886380290555912) (lf 6510338135) (lf 6510338135)) (node (lf 3506479) (lf 16376463576) (lf 3506479) (lf 3506479))) (node (node (lf 11611119757) (lf 8855355976573503766558) (lf 11611119757) (lf 11611119757)) (node (lf 17114325175) (lf 138005219180552) (lf 17114325175) (lf 17114325175)) (node (lf 16577781927) (lf 972868788506902542) (lf 16577781927) (lf 16577781927)) (lf 3219847)) (node (node (lf 172041) (lf 1144014372453990444) (lf 172041) (lf 172041)) (node (lf 129756131049612) (lf 138004279771158) (lf 129756131049612) (lf 129756131049612)) (node (lf 140203773452463) (lf 972886381230080022) (lf 140203773452463) (lf 140203773452463)) (lf 1135014320024813612)) (node (node (lf 127005338443943) (lf 139650863104126) (lf 127005338443943) (lf 127005338443943)) (node (lf 122610110881943) (lf 1130533262130511942) (lf 122610110881943) (lf 122610110881943)) (node (lf 1139548161054703804) (lf 129749620391984) (lf 1139548161054703804) (lf 1139548161054703804)) (lf 138551351337084))) (node (node (node (lf 11074183301) (lf 1135007172125491228) (lf 11074183301) (lf 11074183301)) (node (lf 135802505322647) (lf 1144037463540351072) (lf 135802505322647) (lf 135802505322647)) (node (lf 1144037465621446814) (lf 639588118269378572) (lf 1144037465621446814) (lf 1144037465621446814)) (lf 3162439)) (node (node (lf 11745222795) (lf 954857690277511212) (lf 11745222795) (lf 11745222795)) (node (lf 97926681079912863791333380) (lf 1071941932861472780) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7449976939) (lf 1071934784022380558) (lf 7449976939) (lf 7449976939)) (lf 918841536836894748)) (node (node (lf 1302559) (lf 9298239971626505338924) (lf 1302559) (lf 1302559)) (node (lf 53331750412361) (lf 137999849914406) (lf 53331750412361) (lf 53331750412361)) (node (lf 62129722499121) (lf 747687703466000420) (lf 62129722499121) (lf 62129722499121)) (lf 12886376515)) (node (node (lf 1044928033423917192) (lf 1144037462735044704) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 123159866687700) (lf 16846340176) (lf 123159866687700) (lf 123159866687700)) (node (lf 1024113) (lf 108857020432452) (lf 1024113) (lf 1024113)) (lf 112161125417036))) (node (node (node (lf 10134610055) (lf 1080949679992717340) (lf 10134610055) (lf 10134610055)) (node (lf 1564851) (lf 1144052852273938510) (lf 1564851) (lf 1564851)) (node (lf 1925351) (lf 76971183046668) (lf 1925351) (lf 1925351)) (lf 3244369)) (node (node (lf 1220629) (lf 116561118822484) (lf 1220629) (lf 1220629)) (node (lf 44535120453701) (lf 85221681266702) (lf 44535120453701) (lf 44535120453701)) (node (lf 139104127639757) (lf 127553281490964) (lf 139104127639757) (lf 139104127639757)) (lf 918841536971112478)) (node (node (lf 1843357) (lf 918839888777412654) (lf 1843357) (lf 1843357)) (node (lf 14295916691) (lf 10402529328) (lf 14295916691) (lf 14295916691)) (node (lf 139104664576181) (lf 972886382169604132) (lf 139104664576181) (lf 139104664576181)) (lf 12886392899)) (node (node (lf 90673421238057828838834188) (lf 963882482657837132) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1827027) (lf 639585918440816648) (lf 1827027) (lf 1827027)) (node (lf 3326217) (lf 16510550084) (lf 3326217) (lf 3326217)) (lf 131948912164931)))) (node (node (node (node (lf 1138821) (lf 1135039055815114819) (lf 1138821) (lf 1138821)) (node (lf 1071961176664260774) (lf 963880284305670216) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 8389369885) (lf 891787497708060680) (lf 8389369885) (lf 8389369885)) (node (lf 3490079) (lf 129756868477008) (lf 3490079) (lf 3490079))) (node (node (lf 13624270987) (lf 1008906382693105694) (lf 13624270987) (lf 13624270987)) (node (lf 12684992669) (lf 1130512367248523272) (lf 12684992669) (lf 12684992669)) (node (lf 1892455) (lf 675618014800035854) (lf 1892455) (lf 1892455)) (lf 3440993)) (node (node (lf 100615985488007) (lf 7527055302971760164908) (lf 100615985488007) (lf 100615985488007)) (node (lf 44535388921925) (lf 1130533258775068692) (lf 44535388921925) (lf 44535388921925)) (node (lf 69826572574767) (lf 972867689532129302) (lf 69826572574767) (lf 69826572574767)) (lf 139651064332414)) (node (node (lf 99517413499013) (lf 123157517598816) (lf 99517413499013) (lf 99517413499013)) (node (lf 1098999269653364884) (lf 138004547862596) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 1144050111280234678) (lf 972886382303821862) (lf 1144050111280234678) (lf 1144050111280234678)) (lf 12885540931))) (node (node (node (lf 2483101701) (lf 819750800162406428) (lf 2483101701) (lf 2483101701)) (node (lf 16308953267) (lf 138551351017550) (lf 16308953267) (lf 16308953267)) (node (lf 6376054863) (lf 1107994369111670792) (lf 6376054863) (lf 6376054863)) (node (lf 3244337) (lf 135255769809004) (lf 3244337) (lf 3244337))) (node (node (lf 112711552835717) (lf 1144001175227056158) (lf 112711552835717) (lf 112711552835717)) (node (lf 9371810785588483047582) (lf 738675560435449868) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 132506789404841) (lf 891790796243107854) (lf 132506789404841) (lf 132506789404841)) (lf 3539325)) (node (node (lf 1286299) (lf 954868685662224428) (lf 1286299) (lf 1286299)) (node (lf 61028331806791) (lf 747687708499165220) (lf 61028331806791) (lf 61028331806791)) (node (lf 1144046262788374702) (lf 127553415806998) (lf 1144046262788374702) (lf 1144046262788374702)) (lf 105564794544174)) (node (node (lf 127005875364007) (lf 1008918478797406284) (lf 127005875364007) (lf 127005875364007)) (node (lf 118211661586583) (lf 135253219041350) (lf 118211661586583) (lf 118211661586583)) (node (lf 2089087) (lf 1062958370958917680) (lf 2089087) (lf 2089087)) (lf 139650862661699))) (node (node (node (lf 1543577607) (lf 105563585888284) (lf 1543577607) (lf 1543577607)) (node (lf 1107989974220161174) (lf 918844280381472840) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 15101321433) (lf 972859992279531532) (lf 15101321433) (lf 15101321433)) (lf 3342663)) (node (node (lf 783713206178758790) (lf 95668786544686) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 47834058006599) (lf 698139315632504846) (lf 47834058006599) (lf 47834058006599)) (node (lf 16040943819) (lf 134154915266574) (lf 16040943819) (lf 16040943819)) (lf 963856087936163868)) (node (node (lf 10551960982613777399822) (lf 98967724081198) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 62127843418185) (lf 118758397141030) (lf 62127843418185) (lf 62127843418185)) (node (lf 132507124990184) (lf 891802890870849572) (lf 132507124990184) (lf 132507124990184)) (lf 12080234563)) (node (node (lf 11745468587) (lf 109964049170504) (lf 11745468587) (lf 11745468587)) (node (lf 778333) (lf 138004548878444) (lf 778333) (lf 778333)) (node (lf 3162371) (lf 134153706717252) (lf 3162371) (lf 3162371)) (lf 963882483530252364))) (node (node (node (lf 13355901063) (lf 9372026939125384740892) (lf 13355901063) (lf 13355901063)) (node (lf 1466539) (lf 9372081013107238862932) (lf 1466539) (lf 1466539)) (node (lf 1990891) (lf 118756651597836) (lf 1990891) (lf 1990891)) (lf 3424597)) (node (node (lf 99516339626131) (lf 138551351378044) (lf 99516339626131) (lf 99516339626131)) (node (lf 1477224663142154308) (lf 1062934733740933134) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 132507057823917) (lf 891794095449096212) (lf 132507057823917) (lf 132507057823917)) (lf 1008893184392585246)) (node (node (lf 303139) (lf 1008911881324986414) (lf 303139) (lf 303139)) (node (lf 1744981) (lf 16846225456) (lf 1744981) (lf 1744981)) (node (lf 139104664330421) (lf 1107994370990719012) (lf 139104664330421) (lf 139104664330421)) (lf 116560447045699)) (node (node (lf 846771849111306380) (lf 117659958689870) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1728715) (lf 666607516205088776) (lf 1728715) (lf 1728715)) (node (lf 3293453) (lf 135255768793156) (lf 3293453) (lf 3293453)) (lf 139646433083459)))) (node (node (node (node (lf 1138823) (lf 1144052854756982908) (lf 1138823) (lf 1138823)) (node (lf 8781505959233624260750) (lf 1144024269400817736) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 15101304989) (lf 74772159954952) (lf 15101304989) (lf 15101304989)) (node (lf 3227941) (lf 129757942218832) (lf 3227941) (lf 3227941))) (node (node (lf 42333143932939) (lf 918839887703670814) (lf 42333143932939) (lf 42333143932939)) (node (lf 4228243487) (lf 138003205914632) (lf 4228243487) (lf 4228243487)) (node (lf 16040927463) (lf 7305649321597894688782) (lf 16040927463) (lf 16040927463)) (lf 3244397)) (node (node (lf 819742003734659206) (lf 918833291573428268) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 59928551661581) (lf 138005219278868) (lf 59928551661581) (lf 59928551661581)) (node (lf 110621361578709332567638062) (lf 118757322522646) (lf 110621361578709332567638062) (lf 110621361578709332567638062)) (lf 107214464712748)) (node (node (lf 8412526037914533249156) (lf 109964049154120) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 12617996332616565440534) (lf 16846340164) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 1040507) (lf 1071947978161913894) (lf 1040507) (lf 1040507)) (lf 117660629778499))) (node (node (node (lf 4630618117) (lf 105565197139996) (lf 4630618117) (lf 4630618117)) (node (lf 846776247694688404) (lf 1135023667215827028) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 6375989279) (lf 1071931485487497224) (lf 6375989279) (lf 6375989279)) (node (lf 3359035) (lf 135256306712684) (lf 3359035) (lf 3359035))) (node (node (lf 25840603750407) (lf 9371909846634584522782) (lf 25840603750407) (lf 25840603750407)) (node (lf 614467) (lf 137998105083916) (lf 614467) (lf 614467)) (node (lf 128108474212521) (lf 1071934784022282254) (lf 128108474212521) (lf 128108474212521)) (lf 711654507528044572)) (node (node (lf 1286173) (lf 1135012670757371948) (lf 1286173) (lf 1286173)) (node (lf 61028197523471) (lf 1130512369127571492) (lf 61028197523471) (lf 61028197523471)) (node (lf 7584211053) (lf 1062968269382451222) (lf 7584211053) (lf 7584211053)) (lf 918841538044854318)) (node (node (lf 8486322024707295297670) (lf 139650057355342) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8191327264458147414166) (lf 15570526288) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1148555360443547838) (lf 129749620490288) (lf 1148555360443547838) (lf 1148555360443547838)) (lf 918844288233209928))) (node (node (node (lf 2617368583) (lf 1080969474155085852) (lf 2617368583) (lf 2617368583)) (node (lf 516157) (lf 8855401037858544992332) (lf 516157) (lf 516157)) (node (lf 876645) (lf 738667310071709708) (lf 876645) (lf 876645)) (lf 3391821)) (node (node (lf 1155209) (lf 138550546071676) (lf 1155209) (lf 1155209)) (node (lf 98531217821735768159698950) (lf 747682759824424974) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 68727060930637) (lf 8707538824106122330132) (lf 68727060930637) (lf 68727060930637)) (lf 1134992876326379548)) (node (node (lf 8191210140077751713934) (lf 1144013273076580398) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12396716473473078771788) (lf 1062940781927301158) (lf 12396716473473078771788) (lf 12396716473473078771788)) (node (lf 16175169768) (lf 134151424835620) (lf 16175169768) (lf 16175169768)) (lf 123158390014048)) (node (node (lf 15772016811) (lf 117660630564950) (lf 15772016811) (lf 15772016811)) (node (lf 680011) (lf 16846340328) (lf 680011) (lf 680011)) (node (lf 3293443) (lf 129749620490308) (lf 3293443) (lf 3293443)) (lf 1135019269370642508))) (node (node (node (lf 1188989884648439812) (lf 7527046288075924013086) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 2056363) (lf 9372081028500401651824) (lf 2056363) (lf 2056363)) (node (lf 1990819) (lf 1098987170125365260) (lf 1990819) (lf 1990819)) (lf 3424599)) (node (node (lf 117110136348821) (lf 963880282695057480) (lf 117110136348821) (lf 117110136348821)) (node (lf 128107668906121) (lf 698140415546802196) (lf 128107668906121) (lf 128107668906121)) (node (lf 139104127590605) (lf 127553281589268) (lf 139104127590605) (lf 139104127590605)) (lf 1135014319085289502)) (node (node (lf 1368227) (lf 7527172397661583638574) (lf 1368227) (lf 1368227)) (node (lf 1531274456545771540) (lf 16375832624) (lf 1531274456545771540) (lf 1531274456545771540)) (node (lf 1135041812513849524) (lf 134151425097764) (lf 1135041812513849524) (lf 1135041812513849524)) (lf 131953610063939)) (node (node (lf 8707709974640019669132) (lf 1144030865799495764) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1663131) (lf 8707529810309797806088) (lf 1663131) (lf 1663131)) (node (lf 3244303) (lf 1071965570347958342) (lf 3244303) (lf 3244303)) (lf 1135023662652096579)))) (node (node (node (node (lf 1204363) (lf 9297870667660967264284) (lf 1204363) (lf 1204363)) (node (lf 1369155862660497452) (lf 1008918479602712652) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 16980353229) (lf 1071931485487398920) (lf 16980353229) (lf 16980353229)) (node (lf 3227943) (lf 1071986461069115472) (lf 3227943) (lf 3227943))) (node (node (lf 11610988683) (lf 1008911880251244574) (lf 11610988683) (lf 11610988683)) (node (lf 12953575599) (lf 1130533257969762312) (lf 12953575599) (lf 12953575599)) (node (lf 16577847527) (lf 8707601871202370748430) (lf 16577847527) (lf 16577847527)) (lf 3482023)) (node (node (lf 963870386419851398) (lf 105565331488812) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 100344827939107644646129676) (lf 85222217875478) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 140203907735783) (lf 127553415708694) (lf 140203907735783) (lf 140203907735783)) (lf 918828892922937388)) (node (node (lf 10847144907794593103878) (lf 117660630548566) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 119311441748167) (lf 138003206422598) (lf 119311441748167) (lf 119311441748167)) (node (lf 2056427) (lf 108856349327408) (lf 2056427) (lf 2056427)) (lf 123158390112352))) (node (node (node (lf 10000343173) (lf 1144013271868620828) (lf 10000343173) (lf 10000343173)) (node (lf 9002857884217955877012) (lf 1135024766727454806) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 15101321375) (lf 1062977064535949320) (lf 15101321375) (lf 15101321375)) (lf 3195205)) (node (node (lf 9961593105863866925062) (lf 783720904437121068) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 1728707) (lf 118757658820620) (lf 1728707) (lf 1728707)) (node (lf 8855486620552901755048) (lf 1107994369514323982) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 105564056289308)) (node (node (lf 10478164998020038606860) (lf 8855355984270085161004) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 100949364644899552838074382) (lf 1071946881670430756) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 7584210993) (lf 1108015260772433942) (lf 7584210993) (lf 7584210993)) (lf 1080971124630487086)) (node (node (lf 128104447385737) (lf 1135024765922148438) (lf 128104447385737) (lf 128104447385737)) (node (lf 119311441764553) (lf 130852286480464) (lf 119311441764553) (lf 119311441764553)) (node (lf 8523849825) (lf 130856380121136) (lf 8523849825) (lf 8523849825)) (lf 1080973874818842696))) (node (node (node (lf 9597689991) (lf 8265042150715703230492) (lf 9597689991) (lf 9597689991)) (node (lf 1548467) (lf 1144030862041055310) (lf 1548467) (lf 1548467)) (node (lf 1925349) (lf 1107975677682155532) (lf 1925349) (lf 1925349)) (lf 3457359)) (node (node (lf 10134659219) (lf 139650191917182) (lf 10134659219) (lf 10134659219)) (node (lf 1035937878814244998) (lf 85221681168398) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 110016382146554406048989228) (lf 1062930883168043028) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 105564056305694)) (node (node (lf 1581215) (lf 1008906383766847534) (lf 1581215) (lf 1581215)) (node (lf 5839167571) (lf 10402431024) (lf 5839167571) (lf 5839167571)) (node (lf 16577880275) (lf 127554355232804) (lf 16577880275) (lf 16577880275)) (lf 138551552802940)) (node (node (lf 26941055082509) (lf 139650863120510) (lf 26941055082509) (lf 26941055082509)) (node (lf 1810643) (lf 134156391768174) (lf 1810643) (lf 1810643)) (node (lf 3178761) (lf 15571025988) (lf 3178761) (lf 3178761)) (lf 116553870327875))) (node (node (node (lf 13490004101) (lf 105565197156382) (lf 13490004101) (lf 13490004101)) (node (lf 8389107757) (lf 698140414741495816) (lf 8389107757) (lf 8389107757)) (node (lf 7315693605) (lf 135249326112780) (lf 7315693605) (lf 7315693605)) (lf 3391835)) (node (node (lf 954862087049461892) (lf 112161460961356) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1044953874296258696) (lf 891797948303196180) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 9298240007368016167084) (lf 134155989057556) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 112163273637964)) (node (node (lf 1315075282931302404) (lf 963865983540903982) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 119311307530389) (lf 138001997414468) (lf 119311307530389) (lf 119311307530389)) (node (lf 140204310421687) (lf 135255500816420) (lf 140204310421687) (lf 140204310421687)) (lf 139650191876222)) (node (node (lf 61026184060967) (lf 1135030263614505056) (lf 61026184060967) (lf 61026184060967)) (node (lf 6510321741) (lf 972859992011096072) (lf 6510321741) (lf 6510321741)) (node (lf 3391773) (lf 1062968272603676742) (lf 3391773) (lf 3391773)) (lf 1080981565829988419))))) (node (node (node (node (node (lf 548871) (lf 1135030259721961539) (lf 548871) (lf 548871)) (node (lf 131403384971407) (lf 918844288031883336) (lf 131403384971407) (lf 131403384971407)) (node (lf 6241820701) (lf 747672310303211528) (lf 6241820701) (lf 6241820701)) (node (lf 3408159) (lf 135255501094982) (lf 3408159) (lf 3408159))) (node (node (lf 11476770955) (lf 105565331374110) (lf 11476770955) (lf 11476770955)) (node (lf 12685058221) (lf 85221278515208) (lf 12685058221) (lf 12685058221)) (node (lf 16443613413) (lf 1108015260101345292) (lf 16443613413) (lf 16443613413)) (lf 3318163)) (node (node (lf 100615985488019) (lf 139649252048974) (lf 100615985488019) (lf 100615985488019)) (node (lf 15772246155) (lf 127553751908372) (lf 15772246155) (lf 15772246155)) (node (lf 1957999) (lf 738672806824542230) (lf 1957999) (lf 1957999)) (lf 138549740724348)) (node (node (lf 125905692598437) (lf 9372026949020989390894) (lf 125905692598437) (lf 125905692598437)) (node (lf 990910679573217428) (lf 15570526276) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 135805189939383) (lf 118758396428326) (lf 135805189939383) (lf 135805189939383)) (lf 112163071557699))) (node (node (node (lf 7158066364012550996100) (lf 7527046286976412385308) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12148170899) (lf 117660629778510) (lf 12148170899) (lf 12148170899)) (node (lf 6510338127) (lf 1044943974328483848) (lf 6510338127) (lf 6510338127)) (node (lf 3522863) (lf 16510681304) (lf 3522863) (lf 3522863))) (node (node (lf 13758603405) (lf 9298077834343338311710) (lf 13758603405) (lf 13758603405)) (node (lf 12819226783) (lf 698136016963354636) (lf 12819226783) (lf 12819226783)) (node (lf 15503777959) (lf 8781397854696597929998) (lf 15503777959) (lf 15503777959)) (lf 3391869)) (node (node (lf 153933104447496) (lf 900825490133680172) (lf 153933104447496) (lf 153933104447496)) (node (lf 1062970472097464460) (lf 1062934734277804054) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 1144046262788374758) (lf 1044943975268007958) (lf 1144046262788374758) (lf 1144046262788374758)) (lf 1144008871808360492)) (node (node (lf 100616656707719) (lf 918844287226576968) (lf 100616656707719) (lf 100616656707719)) (node (lf 135804250415303) (lf 1071965573368102982) (lf 135804250415303) (lf 135804250415303)) (node (lf 1139548161054572732) (lf 108857020432432) (lf 1139548161054572732) (lf 1139548161054572732)) (lf 138551351017539))) (node (node (node (lf 738671712145571973) (lf 1144014371380248604) (lf 738671712145571973) (lf 738671712145571973)) (node (lf 135801968320663) (lf 1135039060378615920) (lf 135801968320663) (lf 135801968320663)) (node (lf 1843297) (lf 666609716033650700) (lf 1843297) (lf 1843297)) (lf 3211591)) (node (node (lf 10671480967) (lf 100067236446254) (lf 10671480967) (lf 10671480967)) (node (lf 97926681115941660810297348) (lf 1130534357749841932) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16040960235) (lf 135249460330510) (lf 16040960235) (lf 16040960235)) (lf 85767142006812)) (node (node (lf 34636696838159) (lf 9372026947921477763116) (lf 34636696838159) (lf 34636696838159)) (node (lf 62127843434569) (lf 891803996086911014) (lf 62127843434569) (lf 62127843434569)) (node (lf 7583965233) (lf 972868789983297572) (lf 7583965233) (lf 7583965233)) (lf 13087801524)) (node (node (lf 127554691580040) (lf 1135039059573309552) (lf 127554691580040) (lf 127554691580040)) (node (lf 119311374647496) (lf 16846225624) (lf 119311374647496) (lf 119311374647496)) (node (lf 1024097) (lf 118760543928388) (lf 1024097) (lf 1024097)) (lf 112163272900684))) (node (node (node (lf 11208351879) (lf 8855401011470265925660) (lf 11208351879) (lf 11208351879)) (node (lf 1564843) (lf 8855401042256591503444) (lf 1564843) (lf 1564843)) (node (lf 1990887) (lf 118756651433996) (lf 1990887) (lf 1990887)) (lf 3342673)) (node (node (lf 1946329107) (lf 117660630450262) (lf 1946329107) (lf 1946329107)) (node (lf 40136939708425) (lf 137998239399950) (lf 40136939708425) (lf 40136939708425)) (node (lf 139104127639725) (lf 1062930883168206868) (lf 139104127639725) (lf 139104127639725)) (lf 86866653634590)) (node (node (lf 15101075613) (lf 105564793847854) (lf 15101075613) (lf 15101075613)) (node (lf 16309215443) (lf 16844980272) (lf 16309215443) (lf 16309215443)) (node (lf 134706483601589) (lf 1044943976207532068) (lf 134706483601589) (lf 134706483601589)) (lf 109964250497096)) (node (node (lf 130303739125925) (lf 1080976072969683020) (lf 130303739125925) (lf 130303739125925)) (node (lf 1827019) (lf 7305550239107557474312) (lf 1827019) (lf 1827019)) (node (lf 3178765) (lf 129757942218820) (lf 3178765) (lf 3178765)) (lf 131954482479182)))) (node (node (node (node (lf 1204357) (lf 1135039060579942512) (lf 1204357) (lf 1204357)) (node (lf 1071952929991475342) (lf 1008916280579457096) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 15101305045) (lf 74772159791112) (lf 15101305045) (lf 15101305045)) (node (lf 3522847) (lf 130856380121168) (lf 3522847) (lf 3522847))) (node (node (lf 7453250302387237781643) (lf 1135007172259708958) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 16980091053) (lf 85221278613512) (lf 16980091053) (lf 16980091053)) (node (lf 7449927751) (lf 6125057700878335901710) (lf 7449927751) (lf 7449927751)) (lf 3473761)) (node (node (lf 118208171532423) (lf 783720898397323308) (lf 118208171532423) (lf 118208171532423)) (node (lf 59928820162629) (lf 1071941933398343700) (lf 59928820162629) (lf 59928820162629)) (node (lf 62129856700463) (lf 1044925283570057238) (lf 62129856700463) (lf 62129856700463)) (lf 783720904101576748)) (node (node (lf 125906229502117) (lf 131953610621040) (lf 125906229502117) (lf 125906229502117)) (node (lf 1098999269854716052) (lf 130852286480452) (lf 1098999269854716052) (lf 1098999269854716052)) (node (lf 1112522164304265398) (lf 118758396526630) (lf 1112522164304265398) (lf 1112522164304265398)) (lf 13087801422))) (node (node (node (lf 4630585349) (lf 864786796436111388) (lf 4630585349) (lf 4630585349)) (node (lf 16308920467) (lf 139650862661710) (lf 16308920467) (lf 16308920467)) (node (lf 8523604055) (lf 118756383260680) (lf 8523604055) (lf 8523604055)) (node (lf 3309873) (lf 135255904026734) (lf 3309873) (lf 3309873))) (node (node (lf 7527046286980775231620) (lf 8265096195010743402526) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 12953567420) (lf 747682759690207244) (lf 12953567420) (lf 12953567420)) (node (lf 128108608430249) (lf 78070694838286) (lf 128108608430249) (lf 128108608430249)) (lf 3359103)) (node (node (lf 1302683) (lf 963875884916981804) (lf 1302683) (lf 1302683)) (node (lf 44535523106831) (lf 90170355744804) (lf 44535523106831) (lf 44535523106831)) (node (lf 1144046262788341934) (lf 1062931982679932950) (lf 1144046262788341934) (lf 1144046262788341934)) (lf 105564793757742)) (node (node (lf 127005338427527) (lf 1135019268364009548) (lf 127005338427527) (lf 127005338427527)) (node (lf 135804116164759) (lf 138005219688518) (lf 135804116164759) (lf 135804116164759)) (node (lf 14093884496544365527102) (lf 134153706717232) (lf 14093884496544365527102) (lf 14093884496544365527102)) (lf 139651064529022))) (node (node (node (lf 2617319431) (lf 954868684588482588) (lf 2617319431) (lf 2617319431)) (node (lf 1107986125593821334) (lf 9372081006510169096264) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 15101305049) (lf 6125057699778824273932) (lf 15101305049) (lf 15101305049)) (lf 3375433)) (node (node (lf 9597722761) (lf 12886376616) (lf 9597722761) (lf 9597722761)) (node (lf 98530627489893313900199942) (lf 698140415144149006) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16040943787) (lf 1108015260235563022) (lf 16040943787) (lf 16040943787)) (lf 1008892084880957468)) (node (node (lf 86441664369572064459407374) (lf 1008905284255219758) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 62128917192781) (lf 138003206160422) (lf 62128917192781) (lf 62128917192781)) (node (lf 132507124990184) (lf 90165322580004) (lf 132507124990184) (lf 132507124990184)) (lf 117659824472131)) (node (node (lf 11611234443) (lf 112163072426060) (lf 11611234443) (lf 11611234443)) (node (lf 761939) (lf 130857454231662) (lf 761939) (lf 761939)) (node (lf 3195139) (lf 135253218345028) (lf 3195139) (lf 3195139)) (lf 1080976068271767619))) (node (node (node (lf 13356032135) (lf 9372080982320913285148) (lf 13356032135) (lf 13356032135)) (node (lf 1466523) (lf 9298239994716249522262) (lf 1466523) (lf 1466523)) (node (lf 1925315) (lf 891789697402585100) (lf 1925315) (lf 1925315)) (lf 3539285)) (node (node (lf 117110136283283) (lf 139650863005822) (lf 117110136283283) (lf 117110136283283)) (node (lf 128107668906183) (lf 1071941932995690510) (lf 128107668906183) (lf 128107668906183)) (node (lf 139104396091597) (lf 972886381095862292) (lf 139104396091597) (lf 139104396091597)) (lf 1080950779504255006)) (node (node (lf 319523) (lf 1080969475363045422) (lf 319523) (lf 319523)) (node (lf 46734814781461) (lf 129752774836272) (lf 46734814781461) (lf 46734814781461)) (node (lf 134705544077493) (lf 118758262308900) (lf 134705544077493) (lf 134705544077493)) (lf 123157517459552)) (node (node (lf 1062952877763674276) (lf 123157516910670) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 2056403) (lf 7305577260705321746440) (lf 2056403) (lf 2056403)) (node (lf 3326221) (lf 118760544010310) (lf 3326221) (lf 3326221)) (lf 139651063988302)))) (node (node (node (node (lf 1204359) (lf 1144052852273938499) (lf 1204359) (lf 1204359)) (node (lf 62125695688749) (lf 112163071574092) (lf 62125695688749) (lf 62125695688749)) (node (lf 14832804045) (lf 118756383162376) (lf 14832804045) (lf 14832804045)) (node (lf 3309861) (lf 130857453862992) (lf 3309861) (lf 3309861))) (node (node (lf 42333143932933) (lf 105563720106014) (lf 42333143932933) (lf 42333143932933)) (node (lf 8523341871) (lf 127553751810056) (lf 8523341871) (lf 8523341871)) (node (lf 16577798375) (lf 738668409583337486) (lf 16577798375) (lf 16577798375)) (lf 3342701)) (node (node (lf 963857191810515078) (lf 1008905284121002028) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 100344827939109294114947140) (lf 738675561106538518) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 110621361578709332299202606) (lf 891795194289618966) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (lf 105564660326444)) (node (node (lf 8412526040113556504708) (lf 112163072409676) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1540282755446358038) (lf 108862053679174) (lf 1540282755446358038) (lf 1540282755446358038)) (node (lf 2072827) (lf 127557845696550) (lf 2072827) (lf 2072827)) (lf 117660831973462))) (node (node (node (lf 4630683653) (lf 918833290499686428) (lf 4630683653) (lf 4630683653)) (node (lf 1098981675319574692) (lf 1144030866470584404) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 8523603999) (lf 134149546049544) (lf 8523603999) (lf 8523603999)) (lf 3350935)) (node (node (lf 43433863667727) (lf 9298239963929923944478) (lf 43433863667727) (lf 43433863667727)) (node (lf 680003) (lf 891797947766325260) (lf 680003) (lf 680003)) (node (lf 132506789159081) (lf 135249460232206) (lf 132506789159081) (lf 132506789159081)) (lf 783715955829489692)) (node (node (lf 10478020865789331144716) (lf 1144019870012129324) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 100949364644900102929465414) (lf 118758262923300) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 62129856946257) (lf 135254426959894) (lf 62129856946257) (lf 62129856946257)) (lf 95668451000366)) (node (node (lf 92919941079177) (lf 1135023666410520660) (lf 92919941079177) (lf 92919941079177)) (node (lf 9076798002144061571222) (lf 16846225488) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1148555359906676926) (lf 130849266335792) (lf 1148555359906676926) (lf 1148555359906676926)) (lf 109964249645128))) (node (node (node (lf 4764852231) (lf 1135012669683630108) (lf 4764852231) (lf 4764852231)) (node (lf 1007679) (lf 8855446073854818779212) (lf 1007679) (lf 1007679)) (node (lf 827427) (lf 972867688861040652) (lf 827427) (lf 827427)) (lf 3440973)) (node (node (lf 9530605704) (lf 12886393000) (lf 9530605704) (lf 9530605704)) (node (lf 118210990497927) (lf 1130494775464869902) (lf 118210990497927) (lf 118210990497927)) (node (lf 68727060930605) (lf 7305649324896429572116) (lf 68727060930605) (lf 68727060930605)) (lf 1135014318951071772)) (node (node (lf 1302685) (lf 105565331505198) (lf 1302685) (lf 1302685)) (node (lf 12396716473473078771784) (lf 1071947981182058534) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 16577896691) (lf 891802890871013412) (lf 16577896691) (lf 16577896691)) (lf 131953475846211)) (node (node (lf 15771984011) (lf 123158188703840) (lf 15771984011) (lf 15771984011)) (node (lf 1007699) (lf 138005085782124) (lf 1007699) (lf 1007699)) (node (lf 3449251) (lf 130849266335812) (lf 3449251) (lf 3449251)) (lf 1144026466477916236))) (node (node (node (lf 11342520455) (lf 9371720695450234617886) (lf 11342520455) (lf 11342520455)) (node (lf 9224227824150015983770) (lf 698134917183275016) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 8929278100447367282850) (lf 118756651696140) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3473751)) (node (node (lf 810733704834072708) (lf 1008916278968844360) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 127557845983430) (lf 747682760227078164) (lf 127557845983430) (lf 127557845983430)) (node (lf 139104127590573) (lf 1062930883168305172) (lf 139104127590573) (lf 139104127590573)) (lf 95668787241006)) (node (node (lf 1400995) (lf 900815588220796974) (lf 1400995) (lf 1400995)) (node (lf 1531270608053633044) (lf 16510050352) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 1103514964915290292) (lf 135250936725540) (lf 1103514964915290292) (lf 1103514964915290292)) (lf 131954483052656)) (node (node (lf 1062952877763625100) (lf 1135024766056366166) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 9224371956932425629850) (lf 675614715459846152) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3326223) (lf 134153706799174) (lf 3326223) (lf 3326223)) (lf 1135023667417153620)))) (node (node (node (node (lf 1335435) (lf 9371657643955939688476) (lf 1335435) (lf 1335435)) (node (lf 167133284016174) (lf 1080976073640771660) (lf 167133284016174) (lf 167133284016174)) (node (lf 14832738461) (lf 134149545951240) (lf 14832738461) (lf 14832738461)) (node (lf 3309863) (lf 134156257165392) (lf 3309863) (lf 3309863))) (node (node (lf 13758472331) (lf 1080969474289303582) (lf 13758472331) (lf 13758472331)) (node (lf 17114341567) (lf 1071941932593037320) (lf 17114341567) (lf 17114341567)) (node (lf 16040911047) (lf 8781388847497343172622) (lf 16040911047) (lf 16040911047)) (lf 3252619)) (node (node (lf 1543675913) (lf 1008906383632629804) (lf 1543675913) (lf 1543675913)) (node (lf 130305886871693) (lf 137998776008726) (lf 130305886871693) (lf 130305886871693)) (node (lf 132507192058031) (lf 1062931982679834646) (lf 132507192058031) (lf 132507192058031)) (lf 918841537910636588)) (node (node (lf 1324114368157466630) (lf 123158188687456) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 135804250415315) (lf 127556637646918) (lf 135804250415315) (lf 135804250415315)) (node (lf 14020088513050138345532) (lf 5369266224) (lf 14020088513050138345532) (lf 14020088513050138345532)) (lf 131954281570416))) (node (node (node (lf 11074084997) (lf 105565331357724) (lf 11074084997) (lf 11074084997)) (node (lf 1098981675319459988) (lf 1144031965982212182) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 17114587351) (lf 135255500587016) (lf 17114587351) (lf 17114587351)) (lf 3227973)) (node (node (lf 9961593105864873598986) (lf 105564660367404) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 46734412161093) (lf 127553751842828) (lf 46734412161093) (lf 46734412161093)) (node (lf 1049465172316979368) (lf 118756785913870) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 105563585798172)) (node (node (lf 85837127663780156267462668) (lf 9371864818334892130348) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 44535523156041) (lf 91269867372582) (lf 44535523156041) (lf 44535523156041)) (node (lf 62129856716849) (lf 747687701318516772) (lf 62129856716849) (lf 62129856716849)) (lf 1135002771931029550)) (node (node (lf 92919873962120) (lf 1144031965176905814) (lf 92919873962120) (lf 92919873962120)) (node (lf 123709622509769) (lf 138004682096720) (lf 123709622509769) (lf 123709622509769)) (node (lf 1040497) (lf 129757942218800) (lf 1040497) (lf 1040497)) (lf 1135017065582231619))) (node (node (node (lf 10134560903) (lf 9298077833243826683932) (lf 10134560903) (lf 10134560903)) (node (lf 1548459) (lf 1080981565829988430) (lf 1548459) (lf 1548459)) (node (lf 1990885) (lf 747674509326467084) (lf 1990885) (lf 1990885)) (lf 3539279)) (node (node (lf 14161191059) (lf 109964049055816) (lf 14161191059) (lf 14161191059)) (node (lf 8486466154191170060422) (lf 137998239301646) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 139104396091627) (lf 891794094777991188) (lf 139104396091627) (lf 139104396091627)) (lf 105563720015902)) (node (node (lf 1843359) (lf 1135007173333450798) (lf 1843359) (lf 1843359)) (node (lf 7718215763) (lf 16844881968) (lf 7718215763) (lf 7718215763)) (node (lf 16577880243) (lf 134151424999460) (lf 16577880243) (lf 16577880243)) (lf 139650057355331)) (node (node (lf 59926672416805) (lf 1008916279908368456) (lf 59926672416805) (lf 59926672416805)) (node (lf 1810635) (lf 138005085798510) (lf 1810635) (lf 1810635)) (node (lf 3211529) (lf 129756868476996) (lf 3211529) (lf 3211529)) (lf 117653516173379))) (node (node (node (lf 13490266249) (lf 98966650339358) (lf 13490266249) (lf 13490266249)) (node (lf 8389107741) (lf 738675560167014408) (lf 8389107741) (lf 8389107741)) (node (lf 6778560549) (lf 127557845483532) (lf 6778560549) (lf 6778560549)) (lf 3440987)) (node (node (lf 954862087519248516) (lf 1080976072030158924) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 127557845983368) (lf 85222083919892) (lf 127557845983368) (lf 127557845983368)) (node (lf 8855504637150434525356) (lf 135255500685332) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 13087604814)) (node (node (lf 10773348923200854310916) (lf 1080959575597367342) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 134704470319253) (lf 10402529348) (lf 134704470319253) (lf 134704470319253)) (node (lf 135805995245751) (lf 1108015261711958052) (lf 135805995245751) (lf 135805995245751)) (lf 139651064447102)) (node (node (lf 61026184060943) (lf 1144037462869262432) (lf 61026184060943) (lf 61026184060943)) (node (lf 8389402717) (lf 8707538817509052563464) (lf 8389402717) (lf 8389402717)) (node (lf 3440925) (lf 1071975471858434118) (lf 3440925) (lf 3440925)) (lf 1080981571400237142))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 1144037461594194016) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 131403384938639) (lf 109964048318536) (lf 131403384938639) (lf 131403384938639)) (node (lf 8389369933) (lf 972868788104249352) (lf 8389369933) (lf 8389369933)) (node (lf 3440927) (lf 1108015263993659462) (lf 3440927) (lf 3440927))) (node (node (lf 13624254603) (lf 918834390145531934) (lf 13624254603) (lf 13624254603)) (node (lf 12685058205) (lf 137997836648456) (lf 12685058205) (lf 12685058205)) (node (lf 15906676901) (lf 6051198666989325418510) (lf 15906676901) (lf 15906676901)) (lf 3375457)) (node (node (lf 118208171532435) (lf 819750801236148268) (lf 118208171532435) (lf 118208171532435)) (node (lf 1053954476615417994) (lf 138004279754772) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 69826572574823) (lf 7305649325995941199894) (lf 69826572574823) (lf 69826572574823)) (lf 138551552704636)) (node (node (lf 99517145063557) (lf 9372080992216517935150) (lf 99517145063557) (lf 99517145063557)) (node (lf 9003002018649834406036) (lf 16846225476) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1144050111280365782) (lf 135251070844966) (lf 1144050111280365782) (lf 1144050111280365782)) (lf 112163273834572))) (node (node (node (lf 1089541) (lf 7895981168451274506268) (lf 1089541) (lf 1089541)) (node (lf 16308936883) (lf 123158187999310) (lf 16308936883) (lf 16308936883)) (node (lf 8523620447) (lf 8707754990291166740488) (lf 8523620447) (lf 8523620447)) (node (lf 3178801) (lf 135255769677932) (lf 3178801) (lf 3178801))) (node (node (lf 13758734477) (lf 963857187447881758) (lf 13758734477) (lf 13758734477)) (node (lf 17114325167) (lf 1130484879725854732) (lf 17114325167) (lf 17114325167)) (node (lf 9076870068535266164902) (lf 78070694674446) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3416479)) (node (node (lf 237595) (lf 918839888643194924) (lf 237595) (lf 237595)) (node (lf 1062970472097464460) (lf 1071941933532561430) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 9372026984762366017710) (lf 1107994370051194902) (lf 9372026984762366017710) (lf 9372026984762366017710)) (lf 1144021519279570988)) (node (node (lf 127005875314855) (lf 1008916279774150728) (lf 127005875314855) (lf 127005875314855)) (node (lf 119311441649815) (lf 1130534361642156102) (lf 119311441649815) (lf 119311441649815)) (node (lf 1139548160517701820) (lf 118760543928368) (lf 1139548160517701820) (lf 1139548160517701820)) (lf 138551552901244))) (node (node (node (lf 1105927) (lf 900825489059938332) (lf 1105927) (lf 1105927)) (node (lf 855784546461073558) (lf 1144046259633373296) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 6510321745) (lf 972858892767887372) (lf 6510321745) (lf 6510321745)) (lf 3227975)) (node (node (lf 11745222791) (lf 900815594260594734) (lf 11745222791) (lf 11745222791)) (node (lf 97926681115943859833552900) (lf 138005084995596) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15906726091) (lf 127557845499918) (lf 15906726091) (lf 15906726091)) (lf 107212853329948)) (node (node (lf 10551960965571011592206) (lf 9372080991117006307372) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 62128917192783) (lf 91269867634726) (lf 62128917192783) (lf 62128917192783)) (node (lf 132507192107241) (lf 1044926384021225508) (lf 132507192107241) (lf 132507192107241)) (lf 112162266251331)) (node (node (lf 127554691563656) (lf 1144046258828066928) (lf 127554691563656) (lf 127554691563656)) (node (lf 123159866687688) (lf 130856380489838) (lf 123159866687688) (lf 123159866687688)) (node (lf 8389533793) (lf 127556636950596) (lf 8389533793) (lf 8389533793)) (lf 954875284275494988))) (node (node (node (lf 13355835527) (lf 9298122869240100470812) (lf 13355835527) (lf 13355835527)) (node (lf 1564827) (lf 9298239993616737894484) (lf 1564827) (lf 1564827)) (node (lf 1892547) (lf 134149814222860) (lf 1892547) (lf 1892547)) (lf 3375445)) (node (node (lf 46731190509587) (lf 123158188589152) (lf 46731190509587) (lf 46731190509587)) (node (lf 44535120453641) (lf 127553751859214) (lf 44535120453641) (lf 44535120453641)) (node (lf 139104396091621) (lf 134150351257620) (lf 139104396091621) (lf 139104396091621)) (lf 107212987547678)) (node (node (lf 1843393) (lf 954868685796442158) (lf 1843393) (lf 1843393)) (node (lf 14430134419) (lf 14496784432) (lf 14430134419) (lf 14430134419)) (node (lf 139104664461525) (lf 8707755005684329529380) (lf 139104664461525) (lf 139104664461525)) (lf 12214452291)) (node (node (lf 130304812884133) (lf 1135019268498227276) (lf 130304812884133) (lf 130304812884133)) (node (lf 2056415) (lf 639585919246123016) (lf 2056415) (lf 2056415)) (node (lf 3195149) (lf 16376463428) (lf 3195149) (lf 3195149)) (lf 138546787237955)))) (node (node (node (node (lf 1335429) (lf 1144046255204073539) (lf 1335429) (lf 1335429)) (node (lf 1071961176664260750) (lf 1080973874617516104) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 15101305037) (lf 118756382998536) (lf 15101305037) (lf 15101305037)) (node (lf 3178789) (lf 16376332368) (lf 3178789) (lf 3178789))) (node (node (lf 1155085) (lf 1144014371514466334) (lf 1155085) (lf 1155085)) (node (lf 16980091037) (lf 137997836746760) (lf 16980091037) (lf 16980091037)) (node (lf 7449927719) (lf 738668407435853838) (lf 7449927719) (lf 7449927719)) (lf 3514795)) (node (node (lf 118209782210711) (lf 8855220876281263800364) (lf 118209782210711) (lf 118209782210711)) (node (lf 44535388872717) (lf 1130534358286712852) (lf 44535388872717) (lf 44535388872717)) (node (lf 69826438094895) (lf 1107975678353244182) (lf 69826438094895) (lf 69826438094895)) (lf 878297596391964716)) (node (node (lf 8412526040113757855906) (lf 138550680387708) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1761367) (lf 138004682096708) (lf 1761367) (lf 1761367)) (node (lf 1144050110474928310) (lf 127554489548838) (lf 1144050110474928310) (lf 1144050110474928310)) (lf 116561118134339))) (node (node (node (lf 1409392645) (lf 783712102304301084) (lf 1409392645) (lf 1409392645)) (node (lf 134702322573477) (lf 1008922877649223764) (lf 134702322573477) (lf 134702322573477)) (node (lf 6376054815) (lf 127552476282888) (lf 6376054815) (lf 6376054815)) (node (lf 3309875) (lf 16510779624) (lf 3309875) (lf 3309875))) (node (node (lf 1171471) (lf 9371900839435329765406) (lf 1171471) (lf 1171471)) (node (lf 565315) (lf 85221546786828) (lf 565315) (lf 565315)) (node (lf 132506789388489) (lf 118756785815566) (lf 132506789388489) (lf 132506789388489)) (lf 3383707)) (node (node (lf 1269907) (lf 1008911881190768684) (lf 1269907) (lf 1269907)) (node (lf 61028331806735) (lf 90170355908644) (lf 61028331806735) (lf 61028331806735)) (node (lf 1144045712696983726) (lf 1071939182068891670) (lf 1144045712696983726) (lf 1144045712696983726)) (lf 107215270035502)) (node (node (lf 8486285992611741450374) (lf 1144026467618766924) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 135804116066455) (lf 14496784464) (lf 135804116066455) (lf 135804116066455)) (node (lf 1148555360443678942) (lf 14496170032) (lf 1148555360443678942) (lf 1148555360443678942)) (lf 918844280247222307))) (node (node (node (lf 4764803079) (lf 963875883843239964) (lf 4764803079) (lf 4764803079)) (node (lf 1107989974220062870) (lf 1080976068271784012) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 123709958095064) (lf 738667307924226060) (lf 123709958095064) (lf 123709958095064)) (lf 3457353)) (node (node (lf 1171597) (lf 112162267005004) (lf 1171597) (lf 1171597)) (node (lf 98531217785703672605851654) (lf 1130485979371716622) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 9224444023324234301610) (lf 675621313334919188) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 1080949679992627228)) (node (node (lf 10671546511) (lf 1080962878293278766) (lf 10671546511) (lf 10671546511)) (node (lf 62128917192777) (lf 127554490163238) (lf 62128917192777) (lf 62128917192777)) (node (lf 16175186156) (lf 118758262046756) (lf 16175186156) (lf 16175186156)) (lf 123157383241824)) (node (node (lf 15772000427) (lf 12886392910) (lf 15772000427) (lf 15772000427)) (node (lf 761931) (lf 138004683096174) (lf 761931) (lf 761931)) (node (lf 3219847) (lf 14496170052) (lf 3219847) (lf 3219847)) (lf 1080976073842098252))) (node (node (node (lf 7305658333200028598407) (lf 105564391850014) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 2056371) (lf 9372026971011221946454) (lf 2056371) (lf 2056371)) (node (lf 1925283) (lf 972886380558991372) (lf 1925283) (lf 1925283)) (lf 3359063)) (node (node (lf 99516339626117) (lf 918844286421270600) (lf 99516339626117) (lf 99516339626117)) (node (lf 119310502125705) (lf 1130534357884059662) (lf 119310502125705) (lf 119310502125705)) (node (lf 139104396091565) (lf 1044943975133790228) (lf 139104396091565) (lf 139104396091565)) (lf 1080971123556745246)) (node (node (lf 417827) (lf 1135012670891589678) (lf 417827) (lf 417827)) (node (lf 1531274456545771588) (lf 130852286480432) (lf 1531274456545771588) (lf 1531274456545771588)) (node (lf 1135041812513980628) (lf 127554355331108) (lf 1135041812513980628) (lf 1135041812513980628)) (lf 123157516910659)) (node (node (lf 1062944631225090188) (lf 138550679928910) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1728667) (lf 666607517010395144) (lf 1728667) (lf 1728667)) (node (lf 3162383) (lf 127556637032518) (lf 3162383) (lf 3162383)) (lf 963886874261880899)))) (node (node (node (node (lf 1335431) (lf 1144052856904466556) (lf 1335431) (lf 1335431)) (node (lf 167129056133164) (lf 954875284074168396) (lf 167129056133164) (lf 167129056133164)) (node (lf 16980353237) (lf 127552476184584) (lf 16980353237) (lf 16980353237)) (node (lf 3162407) (lf 16376463440) (lf 3162407) (lf 3162407))) (node (node (lf 42334217805837) (lf 954868684722700318) (lf 42334217805837) (lf 42334217805837)) (node (lf 8523341855) (lf 138004279656456) (lf 8523341855) (lf 8523341855)) (node (lf 15638257863) (lf 972867688995258382) (lf 15638257863) (lf 15638257863)) (lf 3162479)) (node (node (lf 963870386419851410) (lf 1135006073687605292) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 100344237589254090412032012) (lf 747682760361295894) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 140203907735787) (lf 82468741349398) (lf 140203907735787) (lf 140203907735787)) (lf 105564659540012)) (node (node (lf 1368103) (lf 12886376526) (lf 1368103) (lf 1368103)) (node (lf 1540278906820018198) (lf 138001997496390) (lf 1540278906820018198) (lf 1540278906820018198)) (node (lf 2089211) (lf 1071975469710950438) (lf 2089211) (lf 2089211)) (lf 123158188548192))) (node (node (node (lf 4630814725) (lf 1008905283047260188) (lf 4630814725) (lf 4630814725)) (node (lf 1098981675319574676) (lf 1008923977160851542) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 15101321431) (lf 135249057677320) (lf 15101321431) (lf 15101321431)) (lf 3547567)) (node (node (lf 9961448981879698046982) (lf 9372026940224896368670) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 1630403) (lf 1130512367516958732) (lf 1630403) (lf 1630403)) (node (lf 1080992019110461640) (lf 891790796914212878) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 107214464581660)) (node (node (lf 10478164980977407000588) (lf 7527172396562072010796) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 100948774286038799349235726) (lf 127554355945508) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 62129856946225) (lf 134155989073942) (lf 62129856946225) (lf 62129856946225)) (lf 107214061289518)) (node (node (lf 128104447402149) (lf 1008923976355545174) (lf 128104447402149) (lf 128104447402149)) (node (lf 9076798001593970114710) (lf 129752774836304) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9408965512754617893054) (lf 16375218224) (lf 9408965512754617893054) (lf 9408965512754617893054)) (lf 963880277192015907))) (node (node (node (lf 4764917767) (lf 1144019868938387484) (lf 4764917767) (lf 4764917767)) (node (lf 94905178124558540946620442) (lf 9372081008709192351820) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 876647) (lf 1044925282898968588) (lf 876647) (lf 876647)) (lf 3457357)) (node (node (lf 1204243) (lf 109963377967176) (lf 1204243) (lf 1204243)) (node (lf 1035945575462789314) (lf 85221681004558) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 62129722466349) (lf 738671708118220820) (lf 62129722466349) (lf 62129722466349)) (lf 1144000075715338268)) (node (node (lf 12953313437) (lf 918834391219273774) (lf 12953313437) (lf 12953313437)) (node (lf 12396716473473078755400) (lf 1130534359494672422) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 16443662547) (lf 90165322743844) (lf 16443662547) (lf 16443662547)) (lf 131954483036272)) (node (node (lf 8633859947400709554314) (lf 131954281726064) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 104576584825608356753915930) (lf 135255769178220) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3482023) (lf 16375218244) (lf 3482023) (lf 3482023)) (lf 1144026463994478659))) (node (node (node (lf 13490004103) (lf 783713201815928862) (lf 13490004103) (lf 13490004103)) (node (lf 1548349) (lf 698136016694919176) (lf 1548349) (lf 1548349)) (node (lf 1876069) (lf 127552744718348) (lf 1876069) (lf 1876069)) (lf 3539287)) (node (node (lf 954848892909928580) (lf 1135017068535447624) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 118760746303624) (lf 85222083657748) (lf 118760746303624) (lf 118760746303624)) (node (lf 139104127393965) (lf 1071975468502990868) (lf 139104127393965) (lf 139104127393965)) (lf 12886278307)) (node (node (lf 1466531) (lf 918829986730311726) (lf 1466531) (lf 1466531)) (node (lf 1531274456545656852) (lf 16846340144) (lf 1531274456545656852) (lf 1531274456545656852)) (node (lf 1135041811574325428) (lf 127557845680164) (lf 1135041811574325428) (lf 1135041811574325428)) (lf 138550679928899)) (node (node (lf 1433647) (lf 1144031965311123542) (lf 1433647) (lf 1433647)) (node (lf 1810525) (lf 7305586267904576503816) (lf 1810525) (lf 1810525)) (node (lf 3424537) (lf 135253218426950) (lf 3424537) (lf 3424537)) (lf 1144030862041055299)))) (node (node (node (node (lf 1597579) (lf 900812294920405020) (lf 1597579) (lf 1597579)) (node (lf 167133284016172) (lf 1135019269169315916) (lf 167133284016172) (lf 167133284016172)) (node (lf 16980353181) (lf 135249057579016) (lf 16980353181) (lf 16980353181)) (node (lf 3326247) (lf 135255768793168) (lf 3326247) (lf 3326247))) (node (node (lf 11610988677) (lf 1135012669817847838) (lf 11610988677) (lf 11610988677)) (node (lf 12819292335) (lf 134150821576712) (lf 12819292335) (lf 12819292335)) (node (lf 16040911015) (lf 1098968478561632270) (lf 16040911015) (lf 16040911015)) (lf 3449251)) (node (node (lf 188437) (lf 1080963977670688812) (lf 188437) (lf 188437)) (node (lf 129757137707210) (lf 85222218039318) (lf 129757137707210) (lf 129757137707210)) (node (lf 140203907735727) (lf 135249997103126) (lf 140203907735727) (lf 140203907735727)) (lf 1080958476085649452)) (node (node (lf 100617059377319) (lf 131954281709680) (lf 100617059377319) (lf 100617059377319)) (node (lf 119311441748119) (lf 138004280164422) (lf 119311441748119) (lf 119311441748119)) (node (lf 139104664527037) (lf 14496071728) (lf 139104664527037) (lf 139104664527037)) (lf 131954281152579))) (node (node (node (lf 10000375941) (lf 1008906382558887964) (lf 10000375941) (lf 10000375941)) (node (lf 135801968418983) (lf 1080987068757049440) (lf 135801968418983) (lf 135801968418983)) (node (lf 14967038111) (lf 1108015259832909832) (lf 14967038111) (lf 14967038111)) (lf 3293509)) (node (node (lf 9961593105864873598982) (lf 918828893258481708) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 46734143692805) (lf 138004279689228) (lf 46734143692805) (lf 46734143692805)) (node (lf 1080992019110232232) (lf 127552878936078) (lf 1080992019110232232) (lf 1080992019110232232)) (lf 107215269888028)) (node (node (lf 10537312397) (lf 8855401020266358947884) (lf 10537312397) (lf 10537312397)) (node (lf 53331750412365) (lf 137999849750566) (lf 53331750412365) (lf 53331750412365)) (node (lf 7584194641) (lf 747687702660694052) (lf 7584194641) (lf 7584194641)) (lf 1144021519413788718)) (node (node (lf 127554691580068) (lf 1080987067951743072) (lf 127554691580068) (lf 127554691580068)) (node (lf 123709622493385) (lf 16846323792) (lf 123709622493385) (lf 123709622493385)) (node (lf 1040481) (lf 16510681136) (lf 1040481) (lf 1040481)) (lf 1135017070347386952))) (node (node (node (lf 11208302727) (lf 9371864809538799108124) (lf 11208302727) (lf 11208302727)) (node (lf 1548443) (lf 1135024762163740750) (lf 1548443) (lf 1548443)) (node (lf 1876163) (lf 76970377740300) (lf 1876163) (lf 1876163)) (lf 3178833)) (node (node (lf 14161207443) (lf 112163072311372) (lf 14161207443) (lf 14161207443)) (node (lf 1035945575395639430) (lf 891797947900542990) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 132507057873101) (lf 81369229721620) (lf 132507057873101) (lf 132507057873101)) (lf 107215269904414)) (node (node (lf 15101075615) (lf 1144014372588208174) (lf 15101075615) (lf 15101075615)) (node (lf 14430150867) (lf 108862053597232) (lf 14430150867) (lf 14430150867)) (node (lf 9224480056519836713138) (lf 135250936627236) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 139651064430718)) (node (node (lf 59926672416781) (lf 1080973873946427464) (lf 59926672416781) (lf 59926672416781)) (node (lf 2056413) (lf 138005220016238) (lf 2056413) (lf 2056413)) (node (lf 3227913) (lf 130856380121156) (lf 3227913) (lf 3227913)) (lf 117660831105102))) (node (node (node (lf 900812293645844612) (lf 1008905283181477918) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 12953559221) (lf 747682759421771784) (lf 12953559221) (lf 12953559221)) (node (lf 15906709733) (lf 1062968268711362572) (lf 15906709733) (lf 15906709733)) (lf 3473755)) (node (node (lf 1237015) (lf 1135019267558703180) (lf 1237015) (lf 1237015)) (node (lf 5302231115) (lf 137998642053140) (lf 5302231115) (lf 5302231115)) (node (lf 9298240007368015970476) (lf 1108015260638216212) (lf 9298240007368015970476) (lf 9298240007368015970476)) (lf 123156577935456)) (node (node (lf 1315106069256880132) (lf 8855392014166615818286) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 134705007239381) (lf 16844980292) (lf 134705007239381) (lf 134705007239381)) (node (lf 140204310323415) (lf 91264834207782) (lf 140204310323415) (lf 140204310323415)) (lf 109964049014856)) (node (node (lf 61026049777679) (lf 1135039059707527280) (lf 61026049777679) (lf 61026049777679)) (node (lf 6510321693) (lf 1107967980832210952) (lf 6510321693) (lf 6510321693)) (node (lf 3473693) (lf 134154915725382) (lf 3473693) (lf 3473693)) (lf 1135024762163740739))))))
set_option maxRecDepth 524288 in
private def p25458 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x6c466b80751801335e66b8d608d231a8c34845ef8d4217ba34cc69d0d3135ce0ef847906263cd26abcecb043134260b68f36836306c46b04633807601fa0d8cd6f1ae606c20a7c14f022906c66ba81b11a8601646a68f110c2e1a84313802f05c235bc24a84b70c6632540fc8f248c6718cc66bcd57005d06c60d88d091ade00bc1708121180206e403f803b023e335a0d8c1b11ae918ce0688c0084af1abc3198256836335bc24c8173005e09140d881b91802355e1728d568bd307dc792402f9ade00bc2f480191ada0bb424b85771ae917a601785e91add3c560b68f149e1b15542c34d73890235ca2f4cf0d1ada017c02e82f300ea17a2786cd611802011c78e80691a863c3479ec0731deb1784342861d1e213bc623f84c50a8e13f2746c48d06660b3a629c46b0a5100be7468c011ade00bc2e6c2b7092e0bc416d400582e600121c6cef101750e261c483db07190b0e14081ea805f3a346008d6f1ac2173401782f31ad900be03f803b0072335c629811f1a1203446a68c95058600bc6a142c389320b0c23b84bc8b9b06e46a18d4d1dea342406985cd18a53bd6248805905623c4430f80d301a218d46298c950c96020477a810305a13cee1678f39817617cc32348d788b614a22e6cf39005f124402c816d056207e4040819b1dea186430f81430d4618d42e6864b05a20e3c771811519ae035c01780068bd3350c0688d4d192a07e446b88c71dce0a7c13582088587355c0198499056212f423f8d7106260b0c31e869d0bd235340ef809901023ce60688c949e6f066c10e8ecb9d96185a79ac4c309b53bbe24b82b705da3bba799c46708d20092783cf070c913a5e15b849505da3a5a798c55904e93cbe2a38f289e5b05cc0d84f21803602b2746cd6f1e423a32795c4c509f93ca626285289e4f151c24985289e4b14c410e4e8d9d1a358278dc5470a513a360278f0d00e61784342861d1e3635b46ba8f250242048c6848cd707523a32792c2451e393c8e2fd86049d9b074c13a463b9d9a18ea790cd6d1e3f125c15b82ed05b53c760908d089e373c446a14f198d4e1a242244f178a82087278ac1f903353c4e0cf852a9e2305b4248819c9e1f07dc0654f0d805a355a785c6491e0e066a784c13f007e3ad2322ce590c893c1e342861c9e0b0f9418f4f0388d6149a1d1c46b0a5d0e7e1d1839f07e93c060fd819a9dff11ac2b74e7980da39e277ec35f076905460a88ee29df71a142f04ef980ba01fa127c4a100c20b72126c24d04c6093a77bc48109793bd60b681f903363bce05b8ef18c3617ce34e85f29ddf0e9c16e4eed801a00240894eeb8012045216bc2b705ad08f603382da847308f412d8238800b01b40024577874a0b5a08dc3df07b20a8c2d941178236005408b457381b603d2281c57708ba15ca27fc50308b613fa310c69b0c413ba612281be9dcf0a7c1234ee588e60092771c0db022905f60b5803103c205f2770c0f3046d163e26285008b17162c232858e8367128c0d94edf86c2157a76ec175039a0092321c04f0c853b6e00b84749db31244167c2b1059d3b5e158805905a13b5611182749da705cc24f84749da314b42ed4ecf81be0e7c1b4461180e61844766c6a30bb918ae34e862a9d971a84313464385620b3c03986430d42176a335c69f0cd53b2624984b89d8f0abc1614ec58d42190a761c3e107e60c82760c16b02f93afe10485289d7b124c25b4eb98b323ae275dce650c253ae62ab83f49d6f15ac2d24eb581b603da2dac441055216d2759c41506413ac62cb843d0b0616ca757c129052602d40a54ead8ace158423a45a78b2e0a7421c85b309360a0c20885a7098a03f2755c4391d53165c14e85b49d4f10bc0948103028e3a961ca8ea38baa181a750c41b0b4d03f62ca85a50b4e1554242847481f303e400680fc8b9f001c2e785cc9d3f132c18342df80d60b7a2fbc69f0bed0b7e15b83af09420b7a74ec2a70b6d3a6e24181b709753a6615185b09d2f0e9416e4e87848a3a1a74ac48109713a4e11582749d2310541924e8f84460922746c0db023116de2cb85b68d2f1a8434b4e8b95de2bb41fa463f8d0a18fa744c6a30c213a1e2aa858c9d0b125c7404e83808608c407d408d8262023216cc2b705b13a0615b82da9cf30adc73c49478b8a251a739c29b0559180e7398602866f0cdc304c5d70c1139fe2cb85b49cfb13142924e7b8b2e06cc24f84a30b6d39e625282da9cef128c0d84e7582e606ca739c6af0d0d39c60e5820e9cdf10541c24e6d856e0b7a735c2b7094a0b7a734c173094a06ca733c63d1ccb1a742f446598d5e1962349c69d0d25398e2aa856e9cc3103c1904e5f882239761448e5b8b2a169a72cc6a30c75001625281b080030014000847909b60b0c349869d0c79395e343866f8d5e19ba32dc5fb0d11175e2eb865a8bab17543394e558c7e1a1430a45b18b2e16c2260c495096d12fe25f84590981394e22c845b0a4939460ba817704e9393e0e581f0842702bc1094e4d86060fd2725c25d041517ee35385fa9c93060414281ea9c8f0ae415d83f49c8b0d6c1b94e4386b60e52720c2231c7f072c14282749c7b049c20581388c4b183c296c6a10c2d14ae29584630a5917662ec86249c77036c01246a58d4e1a9271cc6af0c05182e347860a8d5b1abc3564e37850a07b271ac301063d) (q (ReplayFast.packedGroup 6 0x2e46868d77078e059c0ae8a0b02062242626c0ed01c11ede05e87b71912325c1e2811f190e0e0464f40b7820202da3dbcc91017a00bc05c8d0105620cb402a8d611db234f40698c4d010234fc6a480330a8a324c1a88101020619843db85ce9a03207c6838d4100a2340a648cc91193133560ce8f0705a1324659980b9005e3adc6b28ed91a8d23ce040866490e323cc0818870989f06e403f40b9817200bc64c881f1ae502e605e802f0172017c34d8c4f037212643198ef71922323c1718d5c991f047c66a4c4f8172017c34d8c8e8be712443324007800e02ea1a9c353017502e6599802f017235041718d3e817300bc05e8b331a020144681832d005e02f468080511a063c2c30e86490c3617cc24882d301a63b2c0288c4f0102040c05c4d039a9a352a680cd071a02340c02a8eca991f323c017466583f20e322fac49509790d4e1a985f50cc9358602a8d011ac2340a6bdc3e3089d357e24a8f0c993711447634c919a0e0b8c68240078be6001a646c3eb0641316e331863c98830cbc1968d689667018416c481f80c21a3a323c44102a5185e21c844e8be32cc459983f4817f174c30e40bd805e017430b800d004e00e401d8c9b1d5604540a18d7b017a055405f8c411922321c18785f11e063234248881f033a03a430c8e59058117c624c8ef7193d02fe19680551cf6324c6b78499035e07dc05f85f10be6396432382cf08a2357c62d8c9d861e3b1a649c055065a313469f8d49010202e431cc5f10be6396432383c19d8e114416740bd9af6185c006805d022a050c7558c9b0d1e00e4013802f192631446aa8081061e352c0ae8c9d093206bc0fb83c1058218e431e85ef1cca02f404c832f03be35a46b3847f0a8e12ea1e0c36b0782358a64ecc9d19253aae02e8c9b0d1e185c006802f0d3a3aac08a4c9d98a235046a5808100a607e464e4d7399260b8c6484c9b993635cc0178c991d6f0cb46b24d739af600bc6b988f09cf7015478b86470be602e405f808103f2313a6bdc0790c2d3526626830f1a7d326e02e82d8991f39ec6b246a7893a0b7230bc05d005e0b6430b8d7b1df206e40698d491d6e3cdc19686a7191e151478e8c41191e283c2a381ef1936077c4924f37940e3c760b383c69db33b6478ccf071e153ade6498d411a96014c6a6c1f90a8a3ada6a4c05d05b23be40dc80d31a9a0b8c78c8d489d9715147654f1980ba0b640dc80d31a9a0b8c7818c910372151469f8ecb892207e46844d4d992635046a58d4d00a607e41a28eb7843a3b2c0cc4d7b8c2e017416c807f01a606e40178d631e06325c6a78c551a8a0cb40fc808109220e3264ecc9d016d185e02e807f1aee35ec77486169d5705741e34d739ae639ee1718d5a9ae7017416c8d649ac312440fc86a38d463b626a6cd4b1926350462881f900a6020405d8c9d8be6186c0cc46af9e2e12440fc86a28d4f0cb41958c9c8d47192c30f819a8d43127c0d7469d9ac60b8c6ac438d871a066a34dc4a505b91a3e24b82dc8d0b126c6b04683891a3532340c1731cf519fe29b8d728c6f013478a46358b2a3ada2d3c5a71d5504e60938138829704a40a5459d8b2216720bdc16b02f505fe0b5817e8277049c09d413d824e04f209ac127026904de093813685830abc16042c7855e0b1a0a6c129029905260948148828f04a40a3419982da0662168c2b105a1066e0b6819a8b5b164c2d642cd85620b32169c2b105a5183631b860c8c0318dc30046318d1e18c22e8c6350ba117d631a85f48bdb18d42f645e38c6a178a2e9c6850ba5192634286488bd71a142f546578d36195a327c69b0c9d18be353862e8ca71a9c32946798d5e19e2331c69d0cc5179e35185e68b971a842e543d78d060f5a33ec67d07ad19ee33f83d68cf319e41eb46318d020f5a317c67b07ad088631782208ba318c411040078ba2001a2e5c5cb000d174e2e980069e2f124402c832d059d3c4624e82d69d1b01547464f0b80b23c4211ec2b704793b7e2cc8ede82fb11ec0be4ecf85763b3a76cc0591db13a7e15c8e9e9d4316547504eaf88663aba74dc4991d35038609780e08abf16642af41d782ea075a2d7c5970b5d16ce2cb85b2835f05cc0d7430785720c1a0a0c12b028106560b88194832705c40c9418f82e2063a0c8c1710321133e2cd84ce8b4b16542d245a38b2a168a2d0c5950b410b7615b82dc86d30aec1b44153825a054a2d4c5950b5135be0348d6e85b7128416d4eb185463ac22dac5970b6939a60368e689e07015402c8c8c9e03081c29543b186be0ec20fac4530a210306060802483df07bc12e81f49ddf12847404e7780c23a02720c49d1d01093e17782b7074a093a6bac4c509f135c614f8e408c3f18d430f4d6f82e6091473b4d6d85fa3a022bbc4a10aed19a635386689ac33c0c2c342c5855e0b120cec16d033935360b68e8d03fe3c2a0d9c06902e609140d94d43881a113a66bc16d1e011a7e73c824c8ce70e441eb86730d3e19f264ac0671cd9300678c86688c2f0f1c0ae81168bc31a142f08072875f01ac77741b1892e0adc0d8402f805e35d216dc2b700d60ebc16e41b185c20b6a017c02f1ade35b40d88497056e0b842bb41b19ade06c424a8d74836335340d88cd71802017c6a18d6100b6325402381f91e22185c35086271e3a00bc1708d6f097a11fc78b8d709e3b) (ReplayFast.packedGroup 6 0x676178881e829f0b141948c3f1a761454289819d029e33fc6e0419d9c62053e6be8507058a321431c8e071c56053c0db8d990922144c69d8329187e37ac1728d07033a176a70fc0631c7535a6248819a990b37041948c3f1a760b846f5802d1ad235f423e8e271c3e3212713c6111ab935a66f58e271c0e0ca461f802d1c56053c1708d3b036e341c77a8d98833b14b40ce4d3b9c560ca461f804b009e34ec6b48e069db3358413a464b80ca192a764c3811d053a7e02580729c4f0b140338507093a39b41948c3f0242389c1d38d3a829f370428a8329187e141c162862d1b3201340a78d7d005601cc2ee8e891c3e32147188d5c9c670aa422085b29c6311f46f54e1f819e0b1267fc0730bba3a246ae80cf19092f5e21c85b28c73019c720414f8a0e0ca461f8639029e0b847208ed8829f053c67f8c571c65053e31c814f1c0e141c24e8e6d065230fc71383a71c61053e1948c3f1d92141c31c82c50c5a36645eb80db09220ca461f804d058a053c66ac38f19a933362f0861c8c730b140318bd68c5b019431c42c58a2a0ca461f8ccd009237ac01680730bba396478e8bd70c5a11441628ec706d63c24642830f1c3d18b628a8329187e33340248deb005a01cc2ed852d0c5a3a7c6cc4bd786522f5c61f4c5388ca314a78ec329187e3b260918cfe9d3f3c546e04e7b874e39b2316c329187e2f5c1948c3f1b8218b46be802b1c5633340248f1d0bba3a2471981231c4e33fc1c08deb1e1211f46ae8c848c5b38ac3168507090606dc7644e31823a34ea62bc043091208c40c9462d999a315c3164d73810e3a7a62bc329187e012471581b71afa00ac78e85dd1d1237ac5ecc47d02fd18b62988ccd1b8238ac1948c3f009218b40348bd7824234ea316c329187e141c24f8bd917ae06bc0fb821d0c5a3bec78e80270056315a6b5c62b0431358626681d6874311ac22d857487370e841cd83f48a0f141c7154d3f86123b1a683c32900e630fa289c3290a2630fa283c329187e141c7038d071bd638c42838e07091a0ca461f802d0c860cac70f4507865230fc283804b1ad5141e2838d7319fd141e70f8329187e39ec2898dc11c62141c70f8067065230fc03985dd0bb639642968cd71b32358469f8c849ac335840218d7d193a37aa6b0cbd917ae37ac64e8c579afa06dc62b4cd7891e335a69fc0cf0a0f141c66645159bd60ca461f82e91c3d141e1948c3f0a0e144e0168dea8a0f0ca461f8dc11c6207f40248f1d0bb63b1434b85151c0e3cdc283853b0a25145669f8e8c8a0f370471881fd065230fc0248f1d0bb6177c315821d0a2a14b42838f151ac2366228ac2ed1c4d144e28984570a293cde718832f1c3d3c761948c3f00e604847138d3b075e3b666838e069da301ac7424ecb86123ade23e8ec69ceb123c0148e74993b11f464e4d77891a00a46bb4eab8602133a743c6410bc601ca73dc329187e0ba46f54e7583fe39ae0398e679da2066a6bbc32b0c8535ce1948c3f023a35ae69d8d69875e389a6b2c499097935860368e849a7f0ca461f8d0785ce387a194ce1f1c4e38ac17983291b8203446668d3f1ac206e46cc80530cca02046834d6181a2333470f8e271c560bcc0698c851ac234ec1d78e071bd60c8c171830f11dd358664280811c56387c71382f31a7e370419480510cca366402f8633023e33fa479c05311e50ca67158e2705e6122c1948d9903723bdc71943299c4e0bcc24883289abb00c40ed8ec0806b00d40bf4d5b85e600f40dd8ef89aab12240c94d51807a01fa6a6c2851c9d352605383229a8f017c03f4d458906064269fc32d0651341e0698c8498af12642418f2d035e064c6b881908b9b01842e643299c0e0184742432386460f741944c41892201640fd832b0d45192e103849f1ce9030606d80c11dc518e610386a08c3f0a8412540bb89463a1a05cc64b0c3e315c0dc805f01a612640d781f701720bcc170802f01760cb402a8d5918aa020418780330c7102ee30f8c570372017c06980b905e20b840178d5518a20c3c05d8d07188102ee1788d550372034c628802f061e0b8405d8d079a9634146488d66992f15141a840bb8372017c0698c51005e0c3c0408499035e07dc6b48c971a0e014405d85ef0cbe0d4429e8d4a992f06e46b78d6a98af00bc05c82e1192e356c02a832d1a7e0f0462b4d4185320ab21e0c033061e0d44330865f1cb23b141e04d3f805e15146a84d3d80aa3a340fe8f389a1b088c1194d0384563b7a64bcc971ac932660e98474988339ac62046458c8a3a3264bc61f00be39aa042c4cd010a075a30fc61f0c9702e464b82f31931187e05c861f1a8a0bcc6a3461f9a06015405c82e1005e3c5c325861f09223c5405c8d0d05e6353a686c0b905c2340c01786af1aa1315e0698c569a0b11e4040803303be02647338ec69a0702e46818d6505e6358a681c2ef05e235da680c143193f11140b44c939ca63b22648c49308fe151c25c4c8f881e113a644c2a304e9321e20885a09893127473647b78cf217e2357c0530d5d02f609f80f8817302f43db805f01723224624807f0076047c6434c498372326205cc7b700be1a6c05c80bd005e32440dc849900fe06bc0138039007607dc6248c93065a323a649c0b90f6e32440dc88f09893341c6828c49065a0154040830f0c7318e405d4c91817a))) (q (q (ReplayFast.packedGroup 6 0xc44017469984be09c40f881df04be099c15688bc8d230c4c682467f80e2035210dc1f7043508f6068820e800309c434c81f71e1e097c0f88001004e08f429b867f14ea00f45588f8d155611e410c8ec10c533a24314467f8a6e077c10c86290d223a2433f817d150a00f4597423d87e60f845618a9d03be0c9c7d18b8c80031a640fb8f0f004e00047c6887308f63b04309862b0a820862000c27104ce1a64105820f1e1e097c0f883f307c20c9c02181f7004e00047c78537047a2c540ef82190c521a4433f8fa0962b2ac41728b34847b14dc03985dd0bbe39643158b14800308f40004b158432077c261cab108f23e4c76340018096013c097812d162a000408a84c31f4b048c57d44c3809600041d381231601000629b84c315522c7c0ef831300012c560918b0c847b013c1708b35162a08f45d24b3585c208f455a4b158a6e077c10c86290d2219fc5bc823d894a08f2439cf8d15562cec29b82190c521a4433f8b2e8d331a647d28fa914fa097c13881f11e1e21cc29b8f8d026204b47d681c7162a177c3158fa71f552c5601383f307d20f841f78faf00e6013c02585f1162a0ebc59a4faf82422cd458a83af165e0b945984fad826204b445d81fd1f57032c5684fa99f52097c13881f11e1e1a6443984c31f1a14dc23d817d0c261a4c26d83110c563e9c098812d01962b8a7d4c25f04e207c4787869910e63e347d44fa584be09c40f88f0f0d3221cc7c68fa51f532aac23d85370986009c7d48ec09f4b0f841f98f0f064e097c13881f10d3221cc29b84c31f1a3e9423d817d1f53184c3498f9309b53e9e0fe82189f4b2cbc7d1c313121701e445f48739f1a2cec561802707e60f840be86131cca0c945dd831107e60fa41f083ef026204b44858873013202c47cfc0cb1d151a66787825f04e207c41f983e1064e1a647c7cb8d15860c4c0ef88bf030e244a49ec499035d1a661f083f3064e3c3c01e825f04e207c426185371f1e24f453a8699155a06bc24c8abc927b04c409681df1f3e0c4c485893d01963e7249ec90b07d2099c0d784a30b6e24f428789389f3f077c7cf8b41035e12645c24f9f83f622ea7c7c043007a061c7c78f9f150a3e860918af89f3f077c18989129f1f14dc261803d14ea1a647c78aac8d3304c409681fb091e01340cd861b0d3214440658aa5065e2ae27c6cf9f1f1a2b027cfc1db03be2ce27cecf9d03fa07e45aa4f9d87e60fa41f083ef15a607ec7454f97826204b40654f9581962b5a787c25f04e207c41f983e11e1e2db45578f95064a2cb40f0871b06222d8a7cacaaf16da097c13881f107e604bc1f0813102e23e44012832716b60adc189847900662d7c7cb87b31d8e01f43208a830bc63e527cbc2e516d206ec5414f91825e04c47cb4f0f9e1e097c13881f107e604bc1f081311f2207740ef8aab02e200941938ab1056e117c55a81911f262ae42a182e30f9e1ecc7cdc07d096a0be27ccc131025a032c0fb8e6a9f2f06440b8845f00493e4612f827103e23c3c1f083f3064e3e4c38dc12f02621c6c38e80249e1f04bc0988f0f004a2e2412f827103e205c459c8ac103b60fcc1f083271f2e1c6a787c25f04e207c47c88b53158204c409682b717122e84019849100b23e6459c81db08fa3b04787860e9f332d4c15b8ba100b212445c4803308be04c40968191179206ec54c82e500e6176c787c52d1e2a066c7878aea9f230fcc09783e1026205cc012845f064e3e445608f99167206440db8bc89f332e240ed871d1f2f0c3c5db4f95809e01ca7c8c3e107e60c9c7c883e107e60c9c0ee871d1f273e4c558830d15713e4622f8f9103be1c747c9c31306222df27c8caab03223e3e0db8abc8e1f04bc098870f0e1a00927c6c1dd1555051e08181468c6b105c14486349f17025c09d4f898a3a3a027c3c4df09d211d27c2c33f07f6025c09d85151ef13e0e2cd84cb07e93e060ba817304113dfe083810d00493df61188f689ef70ae418f4f7987f60c627bbc4e709ba11d27bac5630ad211d27b9c46508b215d27b8c2fd05ee125c7364c2f9ba230bc1728dee9edf067c1064f6d898e0c1a7b5c28f0b493d261ce83f49c77107c7a441a184ba09640d08e3a9ed312240ca4f67834206f2185c3d306160dc2108c43d0b650836108826504193d96276831e9ec70d6c33c4f618a3e3d6a7afc48303293d7621c8f5b854e39fa7acc4111cb529362df85c514993d5e1b380e09eab0a0c72d4f5387b60ed27a8c2db0d3609222ecc43d1d51080605a82010bb20ce27a7c55b06d1188e100860b0c453d360cf820a9e97137407e440789b2101c2ce4f49851e396a18cc2ff06313cae2428f2a9e8f06a47734f4589d6138423a4ef588220a3421c82a31cb616cc73f84e51de93c761468f1c9e7f027c79f4f43830208ca7a0c499096d3cfe04d80249e7306040de46a9844608da318c6310d513cde20885a49e3b10446e04ef5893603f271dc0c7041138c6300866c829b10cc05a814c9c57060411a4e0785fe0ce26f5c065004937062778e5a9b3313c405381f09afb182419c4d3b8936161a683c4a105ad33fe75c8574847708ec13581ec990b09940f64c3f8cd60dba40fc37907e9197616583988bb3176432e45158cae17fa289c30707e9141e0cf8208831f120c0c7432980d60b62178c47d1ab90b16241803d0321) (ReplayFast.packedGroup 6 0x5c445f86fb004a062c46745cf809e0fcc1f08321012200a402281b1058200040398d770bba177c2f3862b030e18dc0c1c1b702e204bc09885cf1de2060c0c08749004918de000804503620b0423f8131025a035441280cb03ee086429884b88b9f0fcc13883e904ce0f841f78131025a082c7cf40e78a7a0cac1a840918b9e176c29685dd008a076c0ec8029000206c4160863701ce35dc048845582fa2cea048cd77056239640ec802907e604ac1f483e107de0c847788b8d1d8e114422a864317b60cb47728e8b161a3e645aa81b70121039e72c81db03b20fcc09583e116620c845bc8ef1055e3b1c5d2845519ae2ea45a28ee5036e2bec048c8210122039a31bc045036218dc16045cf808a076c0ec81b10582173c31bc04f009a2d1459881b71f22010c7d245cf805201ca160c3f3025e04ac1f08131157a2a545d98b9d00520b9c158804f0c6e26940ed8b3702e20c8417c8b8510b21ebc3d98091004a010c58280e70bba01ca073ce590b9e039c16049a5957a2a545d98b9d0c6e0b9c1f9812f07c204c45e38b3702e20c8417c89370f6600940c589a4978f18dc02782e7005204c40968d7700e6389c5e685dd08a2179c0c38ae71f32032c1038b4e8c6f0c3c5c241b1808a18dc54a81b1170a04c409782b702e600940138abd176625e459b804315eb048c582497985d232724b9cb8105d22eba31bce8505da097c13382ad07c20fa4227812b025a05a20d8c63703622bd431b8497056e0fcc1f08973064234141768a9092e72bd453f8a8d0c6e0114138826704162a740fd853d151a29d41f983e106422a1418788c912e612d44bc4af5808a18dc000847f056e0fcc138812f04be0f840988af5155a01347c783211e6601cc2ed852d19ae2f1c5614f8f95ea2ae41748ab095eb18dc0d88af49a0b000423f8271025e097c09884c50a8e13f425d81eb030605c40124af5808a18dc000847f056e0fcc138812f04be0f84098832115ea2f1e262854709fa07ac0b88b4b804a060c6484af580522bd402680730bb614b466b8f1f178d2bd66828131025e0adc0b8802500862bd408e8b17075e2d2a682c0291a0a2d1c5a08b2b193b0bc472a8c9c9a0b00a402680730bba176c744852d19ae2cec1788b8c8c6f011455e8a9517662d3c5c2804d00520c3c17480730bba176c72c852d1d8e114431b819b1a0a2b9a7c6caad16aa2d1459a8ad29efb082c7cb4f33805200b45584ebb9d760262787c4991a793b960218f7c9d3f14b431b8ae69ceb060c25c4d3d836e12e2682c1f71f2d2f262358500966b02041998d3c85a3013c1684b2d808603da584c4c51da501160228b6895ef062c0f547d5825e04c42388ee4808b0fcc09783e1026201143ea802516c60c845578b5b061e097c13382ad0f0d1f5612f827102e207ac2378173000211fc55783f307d2099c1f08b6316b60c8418784fd0a8e2dbc1058e7f0e621f5428787c2957704bc0988f32904b09c41338131025a124c24c863f8416032a2f1c4630a0101165b38b5b155e09c413380450926126424b8b6f167a082c5af85e315060bcc5b18ec3061e0b8c03c88ee8bc70164098812d05ca39d47ca404596b6009c0008aaf04e2097c022803b00862a0c0f58b2d02fa2dbc5b182e91aee32745af8641075e178c74f8b1a89870b841768b5f1aee2d8a0bec47f07e60f842a384c5064213f2022cb5b000211fc557817d0a8e131426182f316c63b0c022830f09fa062c0c188ce82fb2bdc5ad8aaf16de18fc01e8a8316c60ba46bb817d16bd18fe02282f3000211fc03c84bc898711fc193c547096d05f61d7811d163500060008b5b00022abc5b68f0f02fa07841938b2c82fb0004787817d064f00f40218a830437048c57b417d87c20fcc1938001155e2db418984791e1e009c12f827103e2086c5418b2d062611e40be88bf0c2a071c31f8ec705c20b947428b5e84372cb4013803b15ee04ac76086150c7e086c16340019e1e097c13881f107e60f840008ac1064e2e244128a99007a3e34261807b17422edc18782e3126d130e0008bc900023c3c4128a99007a2ce45c48ac1004e130a412c0011e1e2e245608027104a2ce402181231611244e79284b8904b0bc430a8efb1792130c5d0804f05ca01ca261c2f10c2a18fc0d88c9d176d086e0748824830f020404c400184be09c40f88f0f0002061c261802707e60f844898325151a035454281df062204b42a1813108f22aec1708ec70c7a18ac10d80ca957724dc31c82e31511244e26183f307c20c9c0ef8f931215130e1f9825f07c209b453a803d00760c9c7c68f930466244a0c3c187157a00040c384c3156a127474082ed1575130e0c38f0f09860b9c55c44c3804e013c03985dd1cb2009c2614b15809e04c409680cb040e2ab4439c4911f31061e1f983e1064a061c0ef825f04e207c47c98bb30a86154c49d418780023c3c013818708f621cc0278e2705ca2aae1738b7c90e721cc038802715560b8406a863917512aae23d8d5d0c2639940ef8e2700063e4c04c487388f63574309862b1cca077c0138f930132000c71382e10902124c0ef84b70d3314c410f41878002077c787825f04e207c434c8873030e0f841f983271f26244a439c1df00e2097c13881f107e60f844398325005e03542a1893b096a18e449b82e7166122f67438ec690e7)) (q (ReplayFast.packedGroup 6 0xc94575808f0e1d07d6097813103e90c96047873315320c941968ba100c20002192c73516a602bc1f983e1011e0c94138825f0256099c0f88b6d041207e44178977012e243239ac7331532023c02f80008e6702bc047867e8e630ba45c4438d83fe123c197838c833314b40cc471b886a052a387c05b00011c3603280ca8deb2d8c5dd86b599ae2d1a34cc3e90ccb099c73f466196c60cac5af465f8c7e0cbc1968ba48c7f0fcc1f483e107de2b8c745832b15bd08f60908b2482fb0114138825f150605f453b806700ca2a2453f823d03e23c2c30d862b0c7e29d454c81df07e60f8454683250a860c4449d463f94ea2a640ef8698847b2a0c31f823d0a762a7231fc04502fa29dc0338a8900ca29fc2488047047a29fc5418a9d0c5b07ec684423d952a0f04170823c8be307ec6ab8cd6878311fc2498326847b2a3454a804502fa29dc0328a7f00ce2a245418c4115422a7424a8547098a031c294417d815e03520bcc47f097502461998736808b0244000817902fa01145d981b919210116048817902e601140978131047a0f040dc81b50be20adc32f45f1970a2cdc5ce830f0066076c23e8ec105c6395476343c1800205e41f983e1012205cc190817d192218b4022823d04e204bc12f8131170a0c3c1e082b7004a00f40f58b3703b6242a1e0cae7170a04bc0988b9d05c60cb43e283c1149508f60be8001047a324455e423d812205e40dc8abc82fb0fcc048817907c205cc190823d02fa097c13881b503d6000403c863e82fb08f40be8bb2840f35ac309417d812205e4138826702fa00f455d820682fb01140488179047a17c41f983e102e60c84000827104be07ac31f817d094a01ec740417d87e60f8419088c102fa1984187807b126e0b8c5ce466196f20cac5c6463f825e04c4012845f08da154427e45f183b217c401e8f908be3199455e43c180f6009211ec09102f209c413381b90932081e11e81ae80070cac187800282f3081c13880450002099c10481791f3a173c0d8c4c51e4d05e6330826704e2082412f85f103d604ac0bc870d0d6a025c761873082f305e4133827104120f0404883f3025e0f840988321036218fc012466583b62cda330c26704e208241e081790122011455a8aad154a07e415b812f026218fc55d80251d0201f437a463f87e60f84190807b00f2232c463833d11910f060bc8091008a09c4097826702620f0410382090c7e2ab4552832d03f2232c39a865f80f2009231fc26704e2081c10483f30782097c2f881eb02f2024402283e10cbe0c8431f830f0cc219940ed807b126d19965958f0315a21244196808103f23cea330c12f0262009438d87c303b60cb4568465f85c618fe5978adb1682076c19681f9121918de1718b8488ab09c41338f7c8783081c12f82710be207ac00083f307c20c840bc804504ce08241e084551f3a3bc42e745f182f20244022800107e609c4097826707c204c40b8803d06422aec01281b1040e08241e084551f3a3ca42a385cf969e07e457344558e661cdc187832d15b50f065568aa505830cb40fc8736840f034404841b1856e02440228ab516f20c3c06882b7168a09c4133820915be07e43994179812204bc0988179172a0adc0d881f582e200f401241b1968e2ae4048804504e2097c13381eb005e076c068820915c607e445d80790e1d05e65a3809102f22ae4022800109220164098812d01962b8c0fc80811e2a199430d83330c562eec2628f250a52124c5d9417984e2099c0688208812309c41338131025a07d42f88091151a06c45ca804f1e66011455c8207005e05e4713847d16f9081e02281b1058202445468b951e661264027800108fe06dc5be81af05ca07dc03985df0c56244a0fac1f50002131402281b10582151c249852901222a345ca804f1e6609c41338207041221cc5a342078002131402281b10582151c2498529040e03520fac1b101222e54546817985ca2df2073c4910c8502460738f33012201140d882c1000205e419e8183061e2ad42e7817c83072de4027832b065a2e3456d84c50a8e124c294820710e62d020bec637156905e607381b102f22ad41738643091a2b0c58a80d482f3039c0488309008a06c41608001061e2de41738455008a06c41608091061e05e40738b7905ce00040be8547030505f612f827103d605c4000804503620b0423f812f02621f9406a8025104a39d20bcc5450089039e0488a75061e2a12048c001008a06c416083f307c2024453a817914fa0c84542817d01cd000e171803306a20f0433080030bce02620becef10a8e05c409781310a8a1f3c5a540e795120b8c0198131025a2a7429e832b091a2cd40738a770cc2197c0658e590d2e07dc0fa8ec682f3097c138817903d6024453a804503b600040d882c102fa2a2454e832b1d8624e22f8c63f01a902460d8809105ce0ba45bc4091836202442f88ab48c6f0cac56145f1809e01147998ab100e617742ef8e590cc63b1c07384511586190c2e7c32d162a2a92048c04503620b0400083f304e2097c1f08029012205e44bc81eb06422de422acef1030735dc5c64091808a06c4160800107e609c412f83e907c20fbc04881eb0be235dc22a4091812200a4022800103620b041f983e10642173c31b81b7168a013403985dd0bb6179c296818719ae060a31bc131025e) (ReplayFast.packedGroup 6 0x13e20c1c0010cfe039c016821b07822df45a086af019e2b6a073c18301ce013c164821b015619fc00082170782033c03985db1d8a2094261863f0cbe3a345dd44c3809e01cc2ee8e59025604c432189a5091a076405683091d6e2e321e0c1b70e65085e06783270592190c31f865f126e2d1a0c1c0e7000219fc23f84c50a8e060c27c80a709f5060e33f84930002151c26280e7009e086c055847f04e204ac1338131042e0f0403985dd1cb214a40fb80cf0412130c0568f0f0612060c75b8ec715a200bc22889388307013c03985df0cc6000423f84c509260f041648b7d0306325a261c04f0002039c03985df0c56086c0ec81e90432086c33f84c30a8a00ba261c04f00e6177474482c900023b04160845116fa060c32143c180323b6a10bc4930a8e1314238847310e5039e000867f008a006400b80e7098a151c2498873042d0b3626288ba842f000433f80e708fe124c2628547009e01cc2ef862b043613ec0ec852903ee085a073c04f00e6176c29680450436039c1668069078212340908b2687830fcc1f483e107de190c1e08e8b065a2eea1e0c32b06662b8a073c04f00e6176c296804500ca039c1e0832b0d690f0602780730bb60114032852d1e162d52193c48d09222d52166c2c90e6a3e746b440e781ce190c2468b548437000433f847f04362dbc24982cd064d086e417821b16be0f042468660859b19fc166849516e90b3633f8b5b005a086c5af83c116ea0b342618ad700ca2cf424885e1002e0064000847f098a11d42aa8b728987005c00c802d16c6000410d8b5f0782013c33f847f04be0f8419680730c861774228848d1cb23b1c5b78309098a151c42c42cd8cfe2dd42618b5b005a2d8c00080ab04362d7c1e0804f04e204bc13381310faa184403985db0a5a3b147858b3d02e600940678ad71d1a0cb45b786fd059a151c294838f0a0e16322f0c66116dd130e33f85e1000211fc0228aaf0032005c2618b6f098a124c23a8b730aaa2dd22f0c21b00e20bda1e0c2e716c5086e1e0821b16b50f063e18067056e02ac0fa8b3d009a19fc0008b6705da0f045b787af0c3a20bc2f047c38cfe2d9c74b8b7484370ba45b140ab8012011401f821b0012011401f87c30156244c4bc8fa502460024022803f004e2c34565848d104126962ee85db1d123b141678451091a3b0459d4979801225de0678044815719fc4bb849900120114000847f098a151c055497792ee1f0c0048045000219fc23f897900122d045a282e5004e2d5422a848d10422b4a4bbc7c300120114000867f08fe244c4bb8979898a151c24980ab92f202aa351c4910d4525e6262800f002221ce12f83e110e614924bbc197004e002422a893715be2b8c6208aec926f01340cb80730bb614b47628cd70dea3c5c5d2491392260b941748b9492272aac5bc490d88fe097c1368555046615d2055c4f9015613ea3e1c1230f8500d623e80348f8719fc0048045007e2c040048f1e8cff19fc5c282e9176519fe5b48b85005a244c5a78937173a19fc248804d00e61f0c74f85da8cff244c5a7804d0cfe01c4000890d166e0714399493792262d3c026867f16d22e140168001025604c449b800900ce24345738073166e17742ed81e91cb214b40568f150612326a49bc2b70cfe04bc0988937166e24ee0b88041004924de4898b4f009a2e1401680730bba3a245ec49138cfe24dc15b891303e924de5c2802d000204ac0988b9d009e24dc59b81e9008202b418480731766177472c8ec7019e11445738939865a190a49bc04f121a244e01f8af4921b2e14485c47d005a04ac0988073058217740ec8e591a7e02b2467c049019e2b7a417c02d16b51f0e0268009004e3e62330c6610c8519fe022867f00c61f0c014812115511f0e02280470f8619fc0328b9d105e3cf45a748bb84be0f84439c0fd07d2099c2d9485981fa13e2417c2e7176520965688e8d1675208619986428f87011403887368f5f123c66b819b03fe2b5a39bc06701a91cd67c68b3c8e67010439946378c6e2eca399c48703d20642398c0cd00891c3e0ff833312b118de31b8b9c8c2304bc098846d08de0092192c0d3008908f624d8528800300045db41f5825e04c40b9806d004905fe01f80ac800307d459c8b8908fa00dc1f083f3063e08f4575800115820c9454c82e9009201cc2ee8e8902fd0c96138825f025604c401c81ed01590b0623e80370c223b020fac001158204bc0988171008207d45a983250e1e00945c482b71742016424882c1019a2a640168f98858300045608131008204bc3878b6d02e2009415b8ba103ea2d4c138826715d60824160470f8e1e2c943998b6c8e1f1c3c5d0832503ea2d4c07f823d15d61cc45b647338e1e2e8419281f516a6018c3578aea8e6309c413380af065a07e4037820900ee25d2387c047064a07d45a9806100ce2a645758b89005a2db40fc80730332176a192c733064a0184398432580022b040208171025e04c439a802483eb0c943878a9900be07d439ac2b70e632e241718ba08e1f1cc4192c32500be01a4592812115310c960008ac1008205c40978131004a0adc5d0823d15d60cb43da8325036a06dc17c4325826204bc0b880011582010401282b717422bac19686fc847b00040678ac080031c3c54c832515d6023c000806304791cce3988a988e1f)))) (q (q (ReplayFast.packedGroup 6 0x165471985b50882126c3254ad18b7a290a566cc8505592b2e0748e449587119c2368524953f0a140c58a9e9583004401180f68a4f127c2934abd850a15a427a85a2957709f471e4ab98932071a55ac35b0a212ac621e8f5a955f088c1234aad857a373a555c6ab0b392aa613581ea954303a45504aa586d20fd2550ce311c892a7e01c81ea953b017c7964973854e25ca54cc10f0495231620c88c4826b038c09a406588820aa403240db844a036c1194a958b0616da548c28914f904d60478134951313bc1f74a858a0a16b2541c18103dd25ce291852112e529fe2778e3a8c97391c07e406580ca192c4634a7d89da3a824bac17712e929ee2cd81cf04e929e609782251c7d29de2e18a3e94eb0ea41e140ef8ade08da075c0eb01de0092340c2871dc101960d9868100ca07d246bc45911ad192e325868100d2054a4d2c08f06a124de135825d04e224da4bcc26b04ba08d22afc2270abd25d6112802492e70a1471f8e51044e11d2311ceaf0526188a439c58110e524ee143812b044624e615385970b0215ec49bce51193209d2489c22704e9243622e84590b19242e0c681ee920b006c08c490385fa0bd40308e6c919f0d841c548cb8112075a463c441055216da462c0f3028122ee291847490e715ec23a48718a423aaa42cc2a104e920be0c083ef046520961f5831e904306240e347d5831211d230fc2230c3d1f0e0e581ec8a33146428e84748be701642f944c38536130a1c6c05307190c2e1e7830a8f5f09e47c2473787f20dca39ac33f1ef1051e21781468e630a1471546f580a63c52110c16f044117460b785d08cc309e4330435184fa0d4235ac0371d6d1a8e02c8d688d370174771440784f6101a2bbc2b70aed02ae24380aa8d2f0a0c7ac4683883e3daa162c1bb058919fe036869a8cc310247c540f181e20502324c40301d209f409c4647833e3b9a2f0c439054616ca2e7c51f0b69144675281488a0f099412c81ec89ef10bc08181488987392c1564455853e141a229c2ff08020f5a1f7c26b04b606040f640838416083c0418dea86a3102c09d421b89ee3a8210bc2a70a3e16c20fac2a90c8d02ae02081e9032901de0978131127500a601480ab152201dc02d873080ef01dc1928061015605fe5cc8b8105c62eba03bc0ab064a09c41f4826707de04b4030807700be017403a82090766231c4388b1b162e07e456640ab82fe02ac030832482ff00a40bf80ab05da2a520bfc02901560adc2bb8aa0815702ac5ce8029152a2da4138826717660c9402f805b15ce08242e7832d00ea232a0bec0590d4502ee02c8682815700a4000825f07d2099c1f080ab05e62a0c5448a8d0176151c25484b51cfe2a7410b832b02e61bf448285b915423d2c48140bb805202ac1798a83000202ec10b84c5092607d401482f3019e05f205dc02901560bcc5468a89150605f4000847f025604c40b984990782086c54f855506a22a7429e832b0fca11d405d856f121a138c272817e81770eec1c080bb14f2047c53d43518aaa13147698a8304be099c15685450f41086e1798029154102ae000847f01563d04055800108fe3af410d42cd81a606f210dc0ab000211fc01482cd04360d4403a84be86a300a410b4327806e11f4760421b8052086a166c27104ce082c5418b5f167a0c9c166804500722aec25b42cd96be01645b7812d00b6017456b87af16360ccc0ff861d10ee192408182d2815700a4000827104ce09b42a380ab09321254255820b059a01140be805b00ba09444628f9d16e90b3605584990002151c01482cc815700042a3802901560d4410dc45504362d7c5b18b6f167a2d6c56b805905c61a0a10dc21b00890d461a8804504e2099c06681b9041e06ba1a8c25f04ce2a245468a9d150a0cac17182ad140d02ae0008547005209c413380ab059a017c0328a8315122a3454e8a8514ee083c32f82e303fa25d2166c21b01a62a0a10dc0d3042f2a245468a9d150a29fc1718c408157000423f802902fa01d425e4029805202ac489418386662e52073c3330a7625f2055c2b700520b844b9857717820ba45c840298306039c000867f0052085c1e08b3101562de4467890a842f086c0738183172a000433f847f04be099c5a2804d042e05c45bc802d00e6176c2968cd7174a2eac5d484c50a8e124c2aa854508ea0ab43d042178306039c5a2804d043600a4000867f166200ac03985db0a5a335c5d284c50a8e124c06781f584e2099c75f41838052033c15b80ab03ea060c026804915a5060e13382b7015607d41388209043604c40978217004a05c430880290cfe000424b8f1b0305085e014867f00020adc05581f5043609c409582670262011c03580670412085c7ce818303d202b418482cd005a01cc2ee85db1cb214b434b8ec70dea11440cd8ad316aa114c2a2832f0a210b360908b1e842f125c7974183842e060c5be86f5005a333210bc12b02622cec5c6802b058201cc0ec85dd015a39647654183825604c429e818303b202b4184821719ae186c30e86631df60d44039832f005a2b6a10bcb2b168200ac7438eb6830717c459582c1168100a603880450e6e086c07380451d86011c00b8019000219fc23f8071156a00a403985db0a5a03540328b4519ae2e9426285470926085a073c0e71e66039c015802d03062cba10bc525059a) (q (ReplayFast.packedGroup 6 0x93a24fc59b0b2e127c29785e90a491d962cc85970947128c2c3473f85d22ed237ac2e7176905f610e817d0389093e10e86f500e505f610e826904de05f42558495095a0924127859713c216f44ef42d1941e170c508424f82e2120c3df8b8282fb05c424187bf1502093c10e859b0b3211d40be85990b2e2eb42c383a9173505f616882e5152609cc134859716ee2d643ba84b50eca082c5ef81fb02fa1cfc284873a8eeb16542cb877495270b4417285990b2e161c1c783a9169a3c6476b42d18b32165c5a184911726161c1c783a915263c2c78382d09503093c10e8171152e120c540849515452a063df8a8b150216642cb8aa3170a2a4c1d48586970b124402c85990b2e33542c347bf8b36166415b8b848eeb1efc2dc87c08ecb165c561424f84de09a4123821d04e616542cb81c5049e1d94249820b16b22ddc5ef81fb12ba16e44af476582e209bc1348247043a0714241824f0b36166423a81c5056e1dd43b28b8395462eb41728b928eeb09bc1348247096a2ddc5e185450ee91d961378269048e1d92549ca9317360b945c1424f8b32165c24a8588843b06d40dd824f043a3c6a30dc32b1769087678f8b51173e3c2c30d862b16d609a41378249178a126c5e781fb176a14f410e4bc58b32165c2c383a917893c7e5cf8b6b16a209cc1348bb501a2082457481f9065a256278dc1bb036a2d44134827304de091c068820916d62ba40fc8261055a255278bcb4900b22e5a127c1bb17a6093c5e2417d83f605f237acb9f170e0b9454b462589221bd431283269e2b07747604c5583ba3152314c629043d3c3e249849f0381323620a8c8d07150a5621a82951d5e143c3058b269c7f13c42a747d5816a1f524b9c59712e517ae1428e3f14f614a20c3c03103b6061c73285eb08a218546ae4e658dea061c732861a9e0702941914eff809a01ca76bc4911dad0b1e01b82c69dfb0b2c51542db84b2096c16d867f048d3bee132825d055906be02f81ae96cf00545b34acd85022b3272ac29d04fe0ab2163ce55058d3b8609b865b8cb6112276dc27f1d1a0ab276cc2830b4530061fc842318023912766cabb1e460522765c28314f93aae15385b09b03125c16b4d7d89c63aaa69fc0b51af921c60e98870968b09c401484d104be07c2015c02b005d020e5a28082833301440cc40c180c60302682c06b1ea132a676580ac994734146518cc903f632a2682cd3f1a0a3602765c01b01ed3b0e13c813a9d7f09641254e6984f239a275bc013001202b2752c661123522ce2138429084622ca16ec06b05b93a7e252847483ab07542674e8b9d1630e274bc2890b513a3613182590469037606e80f69ceb05c473a4e6984fa24ca626ce690389231614388c4903f0d8c6264227844e207a42cc12d10b134260fd8d089d17376c1728df89ceb05d40f64e4b890e140271ec4d1005135566aa8db29c5707740ed8c789bd7121477f85009a13123c6844dbb8526257a6cbc2891eea16a2552c22515492f2622e8bc8954b09bc1138aa49ac305c46b04d77814200926b5c2230546091a626c2251899178e22c85e29ad315b411a485d87fa0ffc1fd885c903f159476f437f86fe207a6b0c173037908ee142823a973b0a8c2bd8b9c9aaf180c0a44c898b2e088c6444d5598c60c4c6ce4d4f87fa0fec50f4d3f83fa07e46cb4d0583fe36ea666c46508b215ba632cc6503c2353a64ec2370aaa03be57a80ee8723108c1c849058026241264dc18101b5326623884670b19325e238845f0ae903c615480f0990b0a4c27b4bdb8d063cac71d4bd9882e3ab42d24bcd8256107c3254b37890e0652598c01b04523b62145c2a90256165c1478b3681e304b42cb8e51166102a620c828b015203c25e3c42d06b6114c5134bc1887e3bf21d1c46507452ede14682749767121c27c4ba981160c1a5d2c4e509ea21ca569c2a90b2e04b47288e5b09ca2b4a5d0c4150715010602085a2973b08ac1244b9989a2167210dc28d04352e5629686a2972313b42d040bf856202fa5c6c4b50aa52e2614185a4952b0a8c54a4b85892e11d2580c2a116012e062de89c2817f016405f86a2840b0a5c21a829b033e081430586b1055a0974542820a840b0a5c21a871b029202bc07f845504d6191a044c20501112df6114827496f313442a94b75890607ba5b9c4810ae12aae205827d15560d42020c1f103da01046aa4b6f9e46198245dc52111752db625a81c696d3042c0fa4b67801203da5afc435052e05225adc2890ad6105c2d4471b852e1c6a5aac2e10d692d4e241848104712d3e23584630b192d2e1dd835f1cdd2d1e24284fa968b05d40b9820a968306a47a3806304192cf624384fa8347068c1064b3b8b363b3259cc27f1ce5244e2cc891294ef29dc520408981123582597cb2f14812cde728841f025638ec56984c50b692cc620d8ea109c62b4a597c5b914852cae1b383f495eb08cc244823690b3088c42c47d583922bd2340c0f30d0208e411387d4956b10bc55a4b278d6216b2592c2bd06de0f4c18a4b1f883613b42d44b1b821e2aba58bc4b503892c5621f81529533088c54c4b05880a03a41bb4b01887e043c0a94af58a1a188a576c4a30b112aae3008aaa95d70a741564ae7890a12042a44ae387da0f7c1c24adf8882391a288c42f0a212b6e20280e902712b5e5688a3e95a7) (ReplayFast.packedGroup 6 0xadc6e286f51ac614d46f68da701a6061c1878c6e8deb0adc31e8535037637e231ec2e108be119c15b863d097a37e2357cdaf05c6367a34ec2b70d3a00ba31ec63d0d211a4e0ed8c7e8d2338241718dda8c7b0b84233845f097918ee70682e31bbd186e22f8467096d17a61408e728bbf3c1c1694535856e14d460a8c2305c630b229ac2b70a6a0b9c1748dc48a6b0adc6e782e51bd9127e2078f7a830f034c0688c6f030e32e223cc0d318d511de11182851e850fb615b8f9a84d309a43e2834d0fc909a619f83470f9d093e226821d8b2e10e4723420b8872323a0bec0d318ea00bc0ed8dae80b7116423184fc809710445c44005865a0cac57740038006016c025800500da12940be821d00e209a41378e791cda0bf41d383a50495016e105800302fa087430d805b170e2d440168479061a18ec763420b800605f45e5820b000605f430d804b0e66093c1878abe849f11dc001420b8006093c025827304d205c41f68b8b0dea121c28285e916ba082c3578b4287db000c0be82b7043a093c02d859902e200b45e5848707da177c7a285e916d6122c24e8b51179e07ec026400380062e7c10e800316f600b430d824f00b605c4241873f174611e41868ec70c7a1a4c34881d90a6a127c5d345358a6a3cd2348c0030906012c2cd859902e23514008870e843b186c127800300b6166c139859904c205c4348848302fa2dec54582c50e0e1cfc5d181f1061a127c5d3821d019a1c0a24fc59b0b32124c23a85950b2e127a39fc00302fa2dec241861b049e012c2cd85990b2a165c0b88733156e0c3c24f870f88ea12545d6470780061a440be8b610c36093c298854307da2e8a348c69100062e7a381c32f15c11bd615b859b0b3205c45c58b8f090e127423a46918d220adc30d824f0096166c139859904d205c45e58b870e66121c55f85e908ea2dac1878b51093a2f3c10586af83f62322348c05b152e2e1c0688ae901a62dac3488abe8c7718ec77f404d809a39aa30dc003172e05f45da45df8b36165472544f98f4e16e43d6449f8fb216e43e943ed8b3616545d943e78fd216e43f6421d949e292c3e284a908e9000e0018b7f049e0b2402d804b0b3616540b883ed17161ccc24384f915662d741f3821d05f2177c5c78b35093d177e2cc85950c3616e438385de8c3716642cb870b0bbf2c245a186af093f034456e43e78b2a165c1f343ed80062e1c001824f00b6012c2cd85990b2a05c4241821d1726125423a87070df6134c3814003849e016c025859b0b3205c400183ed0906127c18688ef0df611d42498495095223f429a8bde893f0fb4241849f01c6012c5df85df15c6048c54782f30bea2f0a2efc5990b2a15ba1f6c3ed09122f421f6c003049e012c2cd859902e20fb45da830d0df623f423a8535179e126c5e943ed96f2000e127805b0096166c2ca817100062ee424384f9176a08762cd85990b2a165c1f384a908ea1c1c2dc870a8007000c10e824f0bbd000e127800307da177e2ef804b061e2f5430d8c9117a10fb62cc8595091215ba001c49f01c6093c02d804b07be0fb41c5800307760ee447788f5067e23c2001c48900b6012c2cd85950dea1ccc27c85010a6207643878bd3159232440018bde8e1f16642cb8d5f0eca161c5b58b51093631045e746f58b2e2f2c6af814e8bbf012c5ea8733158d127e025849f18ae2efc025849f18ae093c2cd826104d216542ef830d061e1bd42418bd50e6613e42a38ac5055a0cac47046f5861e0c340258c57158e012c3998bca8c372f7419588fa8bbf012c127859511fe165c2dc8900893f127c57f861b049e016c02583df07da0e2c57185df160d186e025830d061e2c2c3998aa68bbf165c47783bb1abe2c4a24fc49f0b3216542b78b10893f122458843f19cae112210ec489009616642ca8c5704390f9e47c85b911ed0876571856e80b7016c10e83e705ce0b945bf43e7951e0b8c543421d80b608745458b7b05d22e5a127c04b07e20f7c1908733063d016e10e82e10096016c5cf84830bea2eb202dc24f043a017402f805b0032012c2cd859902e2177c162848303b211d41f3853108b209a4139820905c209bc123849f05c62e1c2fa84930c350f9e13482730412165c29582e107ce2c6458e8b21159e2ca4196853d03f225f21f3c26904e608242cb852b04de0f9c5b58ad9167e2dc424a82510e1d0f9e2cb852b07ce2d2456a8b57065a14f40fe897c87cf0f9c2cb852b04d2054c37a8ae515de14f40fd832b12f91bd62cb852b04d209bc0fc86f5179e2ef424a832d04a2256237ac1f907ce0fb4199887712fa040c29e897b176a17d41db461b95e22d643878bde8bbf2e1c1718bb4849f0b84127449f976a2d945a48f17092617c45de40bf82da02fa10ec21d08ef05f45c3424f8096354210ec04b02fa1cfc54b82e100c235420bec17109061efa025c17d00960b8473c824e809705f402581b71769012e24f817d036e08740b885df049e17a423b861b170e2c8c016830d009622f230dc06d094a39ec252806d1ad9093e127817d036e2e7a2f4c59b0b320adc74f45df849e05f40db859b0b3205c45cf8bcb056e12942438474893f05f40db821d152d093e0be81b7043a2a5c0be81b70dea05f40db8b6b009e0b245c3802d049e176c2ef8ec50c56127c5e7848d0c360b3a127c17d036e))) (q (q (ReplayFast.packedGroup 6 0x33c32fc011003e197c06a469d82fe154232fc1610159093e0b387530b2a165c127463f84e61bf229cce190a7238b2002c63f000a2ef41998ae48c7f05fc15b8ba70e062e5a0c1c17f056e197c31f81831775127e280854e82ff1a743a981630dde05fc36f869d0ea6127c38e840f09a200a410e84f88dbf1b7c377c69d0e891b7e35f869d0ea605fc389851f0e5e1e340ae86df1d5e18142fd87191e3a1e9c4d286ee8e271eb42dc87130f4d1d26316844d019e00640228e4704c209cc00181ea8e271a743a9862d089611340bf80190022007c2ca8f1d1c8e02b402246fb85e60f12377c6fb0c590c2e1ad80e9061619e234ec5bf0d390d2637787c506921ed2377c33f06861eca34ec17f0d3a0aec361824f1db23d5420b8c970d8e1df234ec17f0d3a1b8e15d86c28d3b05fc15d869d0fb21b8c0bf82bb0d3a058436c87d90dde025c38987268ddf05fc34e82bb0022007c37780ad0e2713bc12746ef82fe151c63b46e3867e1fb2363c27f1a811b0e2df87ac8d3b1a740bf45358a6a1eb234ec71d0c6f0aec127c5bf0b8a205a0bfcac302fe1d4c127869108e30a0c575424f8e9205fe3898ac30d3a093c0bf86d10d860d04363424f881e127c71e821c82ff11c4561869d0e2605fc0118019049e18dc1df83bd158204542268167043a1e341a086e30f2a1f2c0818af28c6f05fc561871308e2093c31b834506961f1231bc17f15861c4c238824f0f660d043da424f8f9e1bbc3dd824f08ce117c15b840d096e18dc10e424f8d3a1fc456080e9057a2be412746ef8dde1a740118019077e0ef456087f1022a1ff4074810315e6093a238cac308e205fa38cc6bf0e3219843c344fb88da117c27d84fc8e471724390463b8c76203439184d70fa51d2639487528e8b059c3a947298b8a172440647138e521d4c2e487128e531c4c561817f089a08745b1854100511c4e56187130ea611b42338529054e171440686af0f411c4e0b387a08df710e42cb8019008a1bea238c44d08e11bf600181ec8df7113472346f384f2077c09d46af85060ab20bfc6af02fd1b9e2e487528d5f119c22f82b705ee1abc17a44fb883613ea0bfc62d0ea605fc2e487ba8d6f048c668468d8dde0d1c373463d856e30ba1e4c2e1079115be153877087930f240bf4471825a23fa19cc5fb15b50aee19c82bb088a2bac141847107863ac437e44718576117c238833915d60a0c2b786fb1c1d0aee19c816102b6256437d845f0046004423882bb0c7a1a3407a838b11e215c4765890108921a242fd87490e26198435b468d9caa0ce231ec33902b61bec1ec83f7082e3d8472a895908921a1c71c86f30e520a4c757876909ee3ac43ef43398e8a1b7c37d878d15021d6c09688ff0c7a109422285c50f4e1c742da8e330f0e141417f8783015e0ce42ebc5d70d1a11223c1ca7503e91d6e09689df11fd1d163ad8a810e8a1bec222863505121e0c3e38a4e8f070adc0bf863d0f06396c17b82f509de0b140be871895030ff41fd87a70e3a1e1a527c78d084a1bec7b0872f1497180c75749e184ba2baa4efc4170eb525ee14e8ea90b6210f464c4959884a10a437346038c0611223bcc12b083a391a37ec5c50ef11bee37d871d0eb6395437e475b8b8a1e9a37ec5c50eb51bce2e286f28df71bf43e283430f660fb437d46fd86920cfc3da83ed0df924061ff83fb0d8523fe2cb8ade8f3713b471d47538ea61e6a47ec0f5071523ee14684ef0b4523e61468dc08e3b106c38e4623839202d431148f7814a0c8218cc341063123d605288c491e3117c23885710aea23be20b88c989de3d523b8c51f041d1d4e3a9827f1a821dc245ec41d014a050243bc28f02811f1e21e83c28f7f1654095841f1c8d0fbe1f787308f2b03a43e3477581d23b82348c5c90f4118f6316879b0c7a1afc20c841f083a1e1c348833f0f191a4622f84710ade383a31ec62d0f3617143d3841b082e1e1c3c8813302fe1e0c15b82f7158203a46788ce101a60c3c623462d88be11c40b181670d7e18b4208840d15821e442b780e919f118b60b18167057218f415b869105ee034c73087870032011435f821d0f5a18b430285fb0cc21c6478e85b90f4d18b60b3815d0dbe006431e82b705ee034c022821d0f5a0a5c3c68431029213dc07f862d0f291c7615c8f64832706ec0c946918d22119c22f82b70e3a12da3b2c76506660cac65047659b260cb4652473f88ce117c15b871d85ee1abe03e84b88d3b04ac209821c8d230adc17a863d82fe059c3c146178822185a31dc63b0f9e1364390463b89a6135438e462d856e0aec21b83b28b1336ac6a581e118c114d62dd87a6830f11ec78a417f830e1a4431e862d0a6a06ec34e86af056e05fc6f185891bc21cfc3b2863b0b3e0a346ee81dd0e311d9622f84710f4e15bc2e2879b081a087231dc5890c7618b46e78a7d0f0e0cf43c6473f88ce11c43d685870b7216fc3d3879b0e671044383c437089d16260c386910c5a378c23384711bc21c1c5758d410b111c1e141827f16e518ee0c3869105c2186a316c1870d220b84233845f096e061c17187071c1614d431e86910372363424880590d5e14c42a3862d0c751c1e0c385350c7a1a440dc82e31b1a06ec34e86af0e0e034465e470f83ba0c9a383c1dd0c49061e29a82b70c7a061c6c581b91bf11bd60698c6e830f) (ReplayFast.packedGroup 6 0x15c4192c175002e05dc19282748ae309fc38e872101a6118423981710ae21c8c0f081df1aa51c8e62c81dd18cd1c860148e5104fe1d640b385c50e9d1c760b98171037a1c1638281670b8a1bfa38cc17502ee0a0473a8e3d04e911be23784690b6616bc15385288e271034383470b825616541478e508b0f11a40b9847302ee091c12682a30b0d1c0e21c8f608dfb17143d146ef89ba1bbc73f83d907ca396c12e84ce8ddf09641328e5b07ba133a373c4751d3119962bf86648dc70d0470345b78a3e16da36fc49719291b660cf8e8e8dab1b545fc8123199d1b5608f812117dd1b46107845f04111b0e2c884030c5d0f4e20480e902fe0af42ff85fd0cae19ac18b83d306e1191632285f883a7074c6be46bf82c2275a34ec40116491a462408e628d1b18dc2d946818afe15e41344049839639c41048e4f009207aa332c43d0b5d195614485a48c8b38e47574643887210442d986371cfd18f669f8eae83cf040c55a41e583ca079c13a463b887214aa04cc1df013118de24d8e5b098a03f2316c06705b10ec621b83b08c3710a46ab84488bbb16346448586810f131c0438306800b001470f45db800a365a2d3c00512e914de0028bd881d700140754535800a2e9228cc005117513ee002868089f300144b9448d800a24da23ac00510e511b6002893888cf001449d4083800a020a22fc0051611110e0028f44882b001428c43ed800a3dfa1f3c0051eed0f260028f86878300147ba4349800a3cfa197c0051de9030600280c0863f001476e42bb800a3b4a15cc0051d590ade00285a681fb001407e4269800a11d2012c0050049093e7408463060d087610e8cc9065a37f210ec32b065e32e20c9c03d032506de02f81b90c65064624c81b91539060e22c858682ff03a409b407784d60974119404f800a02746bb4049800a121c5844037800a01dc0224023801a3baa00fc5bf1441006600c801f18ea0c34635401f86220c4c6e740199c1631fc1878ddc802319ac32a4005800a05740db4005800a008c3a9862d089a112c10e4005800a007c008801907721b0c3a94019803e18b40274011803e00dc008801f0032113422584f90b2a391c4bb81830f1900de00f862d00231d4c0b484430021008e00f8036800b01240028753003e1b8a008c7bf0a690016024817f08da117c15c862d089a112c10e80111c8e16541f38005019e153c3a483210a0100160bf8004802318b4226844b02c6008c00880f7003e0adc3c886bf0f1a03a40c88afb06562bf210ec17f043901260bf8049036e18b4226844b043b199410e41b7803e013e01b87528093013c3168163089a112c024419182fe0642024c023002203dc00f817f0f221afc02480e903232c345878e46819b10e42d740bb8c6a0f0a024c01f0f421eb4284878c806f1b8c348402d854639fa00fc1b7003e059c3a9802d003e00dc3638756803f059c3a98049003e05fc277854e8123038c09c407384f22b6a027c02d0ea5013614b84f6809318dc394402d8b9200b201bc17f12f500ae14e85b0803f007c0b38753009a00ac0b387230ea500ae00f81670ea60ae401583210322106c31b402d8b7e2042015c08f0056059c3a9816101221b443f283ff084a3b0c2fc85fb1c721a2401687e502ce1d4c0bf815b019e1a34757873b05363bec107402d82ce11243a9402b8056059c3a983470b8e1fa414185c115d61fb2015c01f0a620644047824f02ce1d4c01687790056056c1fb8415083625642e386d50eea1fd2016c3d9005714c400f82b9063e064406682e1061205fc15b80d3019e0be40158df31baa36d46618c33042a015401680730bba176c72c852d0d6a1a8c01783c11b2500ae05d83c1005e00dc0158c1317ce191435a402b891a00bc027802b0c8601cc19985dd195a396435a4037856e370c6108cb70d6a00dc0248e8681770adc05d8dc3184236246d28cb7005a123c0298eff03f6399a05dc17f057609a45f380bb180909a601682688577360c05d8cac84d3013c246864300e614343b28b950bb5033604880cd0f7606de0b386e6819b0244233845f036e12dc066863c836f007c04880d303230ae419084fb064503360b3875306860d3c3f24091803e059c3a9804d9d9618da00fc1670ea6007c1a4801f02fe119c22f8269057601342a784ba809b064415d8dd3009a00bc01b847d056e37c41348091037230c46d982e5009e389c36f8c788123064415d8dd3009a00bc23e817f1c360adc6f88d9100b206dc6d981fb19ae18647448d5d18f20334660820d012106de0de804d82fe064415d8e1b056e37c42468dd304d206dc1628db31b2230c40fd82e5005a013215dc1670ea611b422f84fd0576140400f83ed079218d42df875e87db0aec2df87c084d311b422f82690d3a13f2134ce1303230644268817f0a9e007c30d419189a2007c0bf854902fe38546e88db10c76134422f80110a6e1f3c3dd8721057a07743f8802f16b6065200fc45f056e0044134801f05f20fb4017807d03210fb600f846d08be0fb427e82691c260fb4134801f02fe385436c85330e411b660ee8db0803f0fb400f873e8cbf07840ed8db2803f0bcc1f681670ea61ca400c801f0506197c156815b0536032a1f6c3ed02ce1d4c15d85bf0e1509a60b3875304d20aec0bf854f09a205842df86d90fda1f643d787268dbf)) (q (ReplayFast.packedGroup 6 0xc6e32b831a826b04d41e6c15d0db905d6337866682cb057c0b286b2826b04d41e681750c2e1a521ebc2b1056610cc19b814a826b05d41e68411089e10dc21a829702c60f5c09a84050e261b2a09ac17502ce0f34208844f086e0a5c09a85f91c721b9a09ac16302ce1ae43c286bd02ea0f34208844f02ce086c37b813504f21c5a37bc1670f1d0f5e0ba8167079a164c09482b5056610d41eb860d052e104422784370dcf13dc3c946b982ea0f34208844f086e10d414b859302520abc15a82b302ce058c35e84090d7219e438c86350cce040c58287ee8d7310d414b859308121c64081874c879b0f3435c81750e2a1b9c206844f08721a52373c59102520ad415986e70dee1fbc36584030c9217e433c84330fb91bde2c886c30d92102c31746c3885e04a415a82b30d861c02373c41302ca113c21c87aa8d7316e438a43cd82ea10dc227841307ee05dc1c78715079a10cc37b86e6879b164409482b5056619e42fc86b91d620f342dc87f68d731ae4324876a8e3304a415a82b307ae18340a4471582ce1e92389c4f70e13181c2ea83768c5f04a415a82b3085e18bc380c67106ed1bde3ee8eb10ecd1b9e21984350fd51a560b387aa8d1b100c1e64175877e0ef415782b50d2a19a434686e70dee1bfc38081750e0a1af420280e906e11c1621783770cee18341478461052213da380c2af0f562c140b286d68dff10bc1bb86fd8cee183402646f78dce0ef41df86950cd21a3421783770cee1834081878f02ea2d7c3fb46e7877a0efc34a86690d1a10bc37386f70fe61e3c20581650d911bde09482b505661b0c20287a502ca1b4a373c42f06ee19dc30681290cbe095427b468d8fde1b9c3464695877e0ef4338869507960ddc3f786e7880a1b2c0b287928d2b0efc1de8695086610bc3ee46bb82ca1b2a34ac67102520ad415983770fde0f343ff868d0cce19e42c9880102ea1e4a346c2af056a0dba1e6c2af056a0acc2c88c3f0cf90dde15a82b102060e4a1bac375079a0dda340cb2f0b8a16fc524465f85660ad4317464b89c605ca321c0670d1d18fe20885a88c6f3a3455746299c56197a2edc29d0506106c2ed41b5836a1cba007c00f0e5117b6007863e8bb7003c3464587801e1c4a29bc00f0e2914d600787188a33003c38e44fb801e1b9a23ac00f0d0111be007863688c3003c321404f801e013a002c00f0009110e00785da882b003c29b40eb801e03aa1f6c00f0e450f9e00785348793003c28c43c7801e13ea1e0c00f08e90d26007864a865f003c2214325801e1052178c00f07d90b3600783e68587003c1e442b9801e0f0215bc00f069109a6007832e8183003c06041c1801e0ae20bac00f056d03f600780fc82e7003c1344025801e00920b8cf310b49005e17881db0c51003e00b800f058605cc0b882cc802f003c00b8587051a0c941e3817102ea07ac73a84d102e6034c0e080290ea610e43a7846108dd161e00780170dfa1e8c0b18587050a1d022c3c6bb001e005c0ba81711cea07ac268808f1555003e2f685950dee003c2c38325053a059c38087090b821bfa2f6c7050ded0b0e0ba81710586003a239c5ed0d2911a61448574878f0f1c3ce446188d2118423986170b1a0ef425b47538f3a17243cb46db81021b6a3a7c5970546394239fc40d0e7d1bf637e8796830b06143e147498aa213142a943e3838a00f40df420781b201442e5400780a202040034187830e0774103413587ca0f8c75981351cdd1d16240847f0b411cfe1df844e8e5f00f46a3463f825e0d245a24049853e3e040e582090352012431f872f168a09d4140872908aa23ac2dc88ed0ade170c474472f853e1cbc0e5856f1f0208240d480490c7e0d24097827505021ca422a873b91da16e4475472f853e3e040e582090352012431f8349025e09d4140872908aa1cae47485c311d518fe14f85990b2e39c42cd81cb04120aec31f84eb1ca5012614f825b045208ac1a480488e530a7c0e58209035216541468729069204bc5be4729851a165414f81cb168a3a4c02446d1853e09ac11586d08cbf197c6314727885a0e620f2c00303c905fe202817e8d7f08543ea43b187720ec22dbc2a70b6d06de17981b684e70994139431d8d7e2102043c31d010d064e24181928c7f098431f464b8b2a192a391c59517991c860978b3084db09b4552448d851a2b4a139c27309191c7621e8e9d03a61a0238cc43d0d0216ca38ac43d0e270a0c14e868d8d1a3aa2388c36307090c9614683248e1716545db46db80623aec76045878e32003a1e3c5bd0f510c962778e74848f0a8458d41ff9ea6113a0fec41b172105de1dc8712804307fc0fe8d7e802f3584007801700fa1dfa00bc00f0e2a091c07f8d61002e0344038817302ea00840bb8171078e045408986db08aa1cac192824904b20a8c3d48b5f0c0e17dc09280e304661d02192c583064a1ea21e3c2e102e205743cb8761021e0f1c0be83430f11091e0b98247049a1d822b8c41f10ed091e6b080d102e605d40bb876108aa091c2c3858305421ea436d872b064b0a543c4400f801e0a6414e877b02ce16fc3b6401d8a5e153a007c167001e165c00e85c50b72201a00ec00f02ce16542cb88130b7e200a007c00f02ea005c0bb801d064a0a0c3858275005201142688ea101590c9638e83250ae209fc38845718e3a) (ReplayFast.packedGroup 6 0xabc01582b505e20a0c75483d901fa0ace24a8550855f04d41f882f11d9616fc3eb854f02ca04d41ff82af05661344277831a856b0bc41f88135056a0cd4754802b07b210f45a78f5507ce134427185c9026a05943e687e30f5e1c7a19ac3350cea04d219ac5bf02690ad6231846b05e20fc476582cd0dde3d541ee8417099e073c09a85bf02ca04d41ff82af056a1f5c3fb872506de38c433042f1866a0fc436282f10a2e3aa41ec86bd026a0e4419f868d09be38d2178c1350b8a1b1435e83f1066a0f5c282851f0e7a0f34158c135084a0ac415982f087af0c5419a84fb0eed0cd609a867d0b7e205218ac64f062a0cd41c8c1350d7a10940b283ff056a0ac42df85c5102a110437883d708921cf43438f610cde10f41c887fe888304d42e285bf102a10940b283ff0b6a14142204335862a193c22d845907e2059409a83ff0506139c2eb84151eaa0ae41ec85bf066a1fdc75487db0a0a19362128440866b04d42df83f102ca0ffc15782b505620acc1b786670cb21d74754874b0a0a0cd218ac6c507e2193c0b2813507fe0abc15985bf0b92203c33686c917123b641ec84d11d520c5428286510cb21932364c45b0d8a116409a85c905721d52362c1350b8a1724405464f8d8a193c09a85c90fc51b1632783f10d7a1b0e27385d70d8312042a946bd8fce19f62e281348c9f04d41a3833f068619b433e868d09d2171432786b3895e154a346c1350b8a1f4233ec45b08b20fc476585d705721d1a336c3f1026a1f342e2880b0506106c2798e5a8baf139c76c43f1826a19b42eb85bf0b8a1eac3d2878b084a19f473f85b10dde10f43c983f1067e1d8c3c283c115ce07f233ec1350cda14143c585c50f4a04d4212816507fe11043a1833f051229f43c2467b882e07042d045d784b204d433685bf0b8a1eac3d282a9054e1b74396813514fa1e142eb833f0f15175e1eb878a87e3059409a83ff056a0ac41f8839085e33abc05a82f086371c9404b8661063617fa09ac1350f321d44363876e8b6f105c2d285a104b613cc27183c109f63b7c1e44587842e147c2c0857b059a153a2c1c3650abd10662638e5a86e3145c377433b8b0616da178c6090675054e21f82f102a50bae0e781cd0a2505960b285bf05d505962c38371026a059420c88050ff2202409a841f0a6e1e6220cc67b0b0e059434685d70d66106429b867d0cd91a362c385d70b0e059434686b382c21e92346c67b087a161c15782b5083e14dc145866d0f1e1b747b083f906de1cb43338e391d5e1e2a33ece3b0d0613740e086658a3619921ddc43d06be0aa417888c702a62f041db83bb0c7119ee1b8879302c2161a0b2c5c502c919e61548583153119ce212865f867e1102326c7e305620acc19ac4250669175e0b087aa8b0f1af409a86cd0d8a10941b886cb055e0ad415882b30bae1b5c21e8ea90b0e14142e286d30bb619cc36086c9067e0dbc37683348baf04d42df86cc8b0f04d436683f707fa161c369444185620acc2eb833486e30dc4175865f0206110432f81610206193232fc2eb06e219e40b0837105d6197c32686798cbe110636486bd0d6616fc36b84410ce617143694673882e161a32fc2b1056a108c1c986770c1a04a40a482550cbe0fec1fe86730d7a1b043698ecb0b921b3a33ac5c9101d19ce0b087a50f0a0a3c53e866d8b921e7a175c13505d5059609a81648c9f1e043dc87b11d961ef2326c1550db90f360ad86f086ef04d4375833f0dc90dc61b8837706e21c521bbc15502c21b721b8c135056a0acc094842f02060ddc33b85d50c1a052412a867d07f20bae366816582c21e6209ac167026a19343c982af056a059435e8127080a03a41b886670cda38e430082eb0f56192403981390f4a1c5c1298411091a13dc36e42eb856a0acc2c9842d0cf1059609a864d0f26056436e86ff0d861eac38287a4826b059c1e6864d02ce1e4c21781650f5604d43c083770cea19dc327860d09ee0a4c39687030f3e0bac3c541658ce6193415a82b102ca1e4c35e842d02b21b7414b81030e0105963398165052e1a34339867b0e251aee38481488d1b19cc32686ba8cf7193421684350d96055c3744673824e059c3c7867308161e9431a87428ce719343c98593056a0ac4159842d0ce519360b3867b07721e3c32687a508060ad4157836f0cda18040b186490d791936326867b07721e3c09a8781055e0ad40b186bd080a03a41b8866d0c0201cc38b8f1d04361e7c1a587848c9b1e2c1e684330cf60ee43c781290d1a1e9409a8781086e0f5c396864d0f3e1c0c78e87ab0e2e164c37c81630d791be615a82b3080a1edc039464d88660ac415982eb0c9a196419a87630a0a142454a87aa8cf7059c33d87ab1d621d8a1ebc29307ad19ee09a81670f020ad415985930e3a1e1433d834b0f3e058c0ae86bd0e321b7420484350cf217e433087171e3a1e9432481770f1d19ee0b3871d0f0a164c15782b50566058c0ae86bd0dba049c20484350cf619e432b85f9062a0c5c33084d1011e1c5c3a18a830df11c7620787068e33049c09487158d7a056c359465f856a0ac432f47018e020522175c2af05620d1417547019d460e4a37bc2d71a0e146c06646ed8cb2199a008c31500220dba1ebc0b507ad1b9e15384608d7329f437646958822113a32fc65f0ce20e4a09ac1670269))))) (q (q (q (ReplayFast.packedGroup 6 0x10842df801d0ed618d43638429124627cc38a843e8ed72644327c2831a81007603284210b7e23bc47d84ef003a1b1c27786af04ca193c46d4715867e27c200ecf7307420072210c4210b7e1c5475885c513cd1da62e285c91285108621086ff8e4a3ac42e285c913fd108603284210dfe05840ad85c5103622a433084250ecf0cfc32d46ff8842019437f8e550502171448b46ff82b6174a210c0650b7e10843b381610ede18142fd86610ee5108603285bf0ece1dac3b4877102c21114210876d0b2e10f414e8ea90e1216cc275818d0eba027c6b985530ce61bfa3b8c1610ee21dce2e288428ee31db421e8ea90e1213ac0c6856d0eba08ec04780e3026e17e471c876f9d5e17144f7476d8b8a280a3b5c7670eca0a043b4c5c512411d9e75886c70ecb17144e447638b8a21b23b0c30f06e91d7e1ff83f710ba14dc42f475d89d6242a3aac16110390a061408aea83f71714531401798ea36bc00b8dce80431d540108ca703f63282037c0d500de0ada3adc82b0cc2241a18ec31d0cc2247a3acc4a90aa1157e15c855e8eaf3adc06a47559b6a364c0fc8cc28e330cfc38c47538d9e29da2f5c28d0bd51b6614f86d887db0a3c1f6475186e20a243a782b907b6168c27382cd08ea157a35dc6611251019635d8065003d1d3e14482b90b49019603286bb0e7b0cfc18246bb80ca3ac44e68eb1067e273a1a3c347143a0cfc5144347868e0d3450a406580ca1aec75889548d1717144ec40658e7a01942df8a2107f610a43458448891b198449a40659d62273439e806507f63ac421484490d0e38e4246473d80ca1cf43a6c5bf11411cf60328eb111091a2e3438e391d5e28b2326c1cd039e0c1a246c8851d5e273a244c4250852225221fc3fb0d1507ce330891082a73a9441e41359c6615e42bf85b5055204b41468153026a12341dd85a30422105c26683a114f608bc0f9413582a60aa41b8873d11f6122429a406582aa019436e80650dc6019409a84251a9e112434485fb03e31d1c33085c5126504d603284450d02019436784250da6054c09a843e82a70aa404f809b019e054a09ac2850c9a1cf40f8818b031a07340e78134887f019421f874b8b8a28ca21fcd4f087e1d1e2e28854887f0a1432682a90eea023c39e81f1031a073c29a406582aa01944248a150e8e10941ff84490d1226542fd801f087e249c31a8073142d1d1e03287388d17025c3ba406580ca20b434586bb8b7e25c2345c965084a0fec22486890bf619844848949087e01c62e4896c80cb01c4032868b0b7e215a345c125160202bc067830507f6109422486870d1219642fd87190cc2143c4d1893509de2a0c47641258b7e276a038c6cd00cb0494758806500e2273a2fbc2890ad2168a038c2a906e214d42738e330afe19ec2da850507f6109422486870d121a2c32c85fb0bee1c6405781f501fe3ac441e8eb10cc2246c75886bb00e21d0e0748998824b3ac42e489d680e304944c480711e7223523a0c2890572168a39ec64d03dd1ce62e48a1c8a17142c51443058b7e28b20eac30503a91cbe07585708e5b03ac57a4729807a00ec03b8a9e8e13145c38447258b9216fc2e28a728e470a0427781f104ca0ab238fc5c9116d1c662128e068e2f12c40b947158b8a295a169c49105a51c4e1408aeb0a551c2614e85348e0b16fc4c247018b8a17244c1423d8b8a172453342118a5608f410846ff8d2203dc11d46f987fe1dd2378c1211a511bbe23f8b748ddb0f6478245299e5214a2375c585049919b60e6808c8a5319b429442ef85da0bbc6264675838a19d40de46e999e230b408e8d288dcb07c424381ea8dc7171450f46e18b8a227a36ec5c514551b5e2e2896e8da717144d046cf8b92171452246cd8b7e172452346cb93a2273415e89ca8d9310f47b046c5887a139427a84f908ea3a7235ec3db10491aee47d83710cca0ae235cc285105d1a362df8a68887f10fc15485b30b6a2af428b84748cfb106c2214419879214621a4c41906910cee21e833a87f30ffc1fc884c8ceb120c25b4673825e2caa336c1cf03e1197e73c8d8c845b08b47ab465189f2020a088c23d1cfd042608881090049193e0c08e368c9b0aa427084eb0a69144e00d83670a2503ee00580fb0ae118be27a85748bd713bc72745dd84521c2a2ebc5c50b9222d22e9c5bf0b8a22e22e5c30719fd156e2df89bc89bf0f0410b44cf802a002407d44418b9224fa1f8c5c911610f9e2e485bf14dd0f5e1148024879b156c06f8368877713d427281728723143437143778b7e29c218bc2bd062d0dbe7578a24866b10a421288a6840f1664749402b8056081a003c02b000d0c6e01585ca862b00ac2e942f5833e115406881c485e30bd42508902856b13c419142b192261772157c5c914d9095620f88c8823310cc28680b51d5e1824371406980d204620b2c49b0b2a08f42f58223169d04d623a83ba805704d42df802b0a0a0bc41f8816507fe095419a8ecb0fae19cc3f5425587e2056c12a83f1026a1724015850505e20a0c0b283ff0d721b8437283770c9909561f8829d026a17240158505062a095429a85170a421f8c158873884ab04d421485c90056141417883f102ca0ffc12a87fb1d961f2432f87dc84ab04d40b283ff0c5e0954081813508521aea015c315026a0ad4015833509f617243b9402b87e2) (q (ReplayFast.packedGroup 6 0x165c34580830446119c0e88b410e590dde00e820106ee0a6a221c3fb12aa12344e7437786ee0cd60b0833513a5081e00e82010536081c0b0898886ef05841bb420782c2266c21183fb040e147c10b85870dba1b8419f810308921a1c71c866f028e0e640578333041a09146974207854604ac2cb837714fe0dc41478e3b09ce03ee27d851b0e4210541668207010a03ec0eb437787f61b5c36e84df0dc10cd6210858708850a6e1008445053639540b4429b866a0804222829b02d10a960818884853711c400e829b05020a9428f8217169e243424f42a587f60ddc152429b85020a6a19ac201003a111419a86c702d1110e24483fb113228944b4833f149510862e28a3a866b0fec19a84710912266c2c38420866b0cd436944218842112419f899688431a1c71c887b09ee0a4c4a4433587f60a0414d833506ef0cfc1bb433588460a9422486871c720c2c0a380af13c215ba14dc3fb066a10843b385c5053510862e28a5e86ef17144d842a5884611243438e39054a0c2c75785c512a10c2e2e28880854b21f427b8293129509563358127061508061008155003a22cc10085bf02c21d3412a801d0abe0ddc1008e3b09ba1a0c4d1863505721cf40818e3b09a20fec224861b0d120a4c329866912e2049429a42018402007412a84430846056c37f4201888a05a400e825506ee10842df8377088a080431a86c707860a942c5888f020634d2100c8b30e0a0fec22486890bf6080441d44218abe0a0c2df8d4113ed0dde1e58376882f111c2dd876286ef06141bb84210ba611143408427082e1b1c3b644178b7601345b7844686ef17141bb4255803a095422183cb11f2105c2778e3b02b616fc42b8a3501d21cf4600444382b6157a1e5c44502b61a0212ac3cb09de38ec00e84450a3a05a447c8417003a11141e185bf04aa13bc00e88b307f6040c2f581171a6610fc2218e390d0e11241868d188bd70a346a0451d8a3a157e2df8a3c8a3b16fc4de86c713ed0f2e00e83ca89bf040c246c293067e186a221cdbb09ed108622281610d010f2e2e985c506ee040c222868107f60f2c19f8420884f16fc3b243cb8c360a5c1e58a02884316fc53143ed86e2137c2738e5a873f2d3c7554069855204b42cb81cb14f203246b881f500d20822182c90503e90a9613f8d41022d0a6e3578866845717144e2410d91f60dc471985b509360ae2075c0a30302392403b81cd01d601d40d28f38820f0cfc512401d8536005c00e801f087a3d8439c40418b92228a00bc017021a010419f834d1451010600e810d002e0cfc3648304802f005c00e810d020e055422286cd0ea638cc2da80410af20f242e48931133e17dc2688a290f5e214a086c15b002d041e00e801702aa056c36481070b7e07641fd839f0cb61232083c2a501922c54086810702b616fc3648445126a08ac34043d789ae29121cfc425084e28b2115c2b70bd506ae2df871e834714740d141a98b7e10820c2c5bf128d020e14f8ed4802f0074222829b0106005c21e82a70d922ac42d987530a42148c1f64017802e0a6c3a6842907f61cf422441258a3a1d6200bc29b0d9a020c14d874d024a0c1419f801d053e11143408e3b09ba139c2688683030a0a3c20f85950a621a24329812b060a1cd404785711dca06a4192846f045605c40e88203060e09441cf801683531a1c71c81ab0352268a0d5c29f1c761374273828f083e2d7c38d80ff015e083436881ab01fa092a0d6c1ad041906a6147841f053e04ac11181a916760f5c22182cd06ca15f42af43d784460a7c2c2824880b7107c71d805b0e9d02a614f812b0396003c38580a90186031c1eb4535946a1a7450941a98b2a04ac147829f044609d40e88b3b035606a415c80eb0d51061605185ea81070a6c64f4041854e10f47ad85210a6a16cc2bc85230b2a072c1468083077606140204083851a0a9c0e58a790ca20f840148b4509a2027c71b85a9010606342b183c88ca30a9c0e586c51a9a38dc04f818d0ca1123624688568dff0fec2df8857091a17ec3448449067e28b2357c661122d111e2df886c8537171400e829b088e1abc37f431d8d1217ec18e44478b7e10fc2234705867e26ca223c6c907961db221fc2831ce50f2e36389c88403198448c4065842a072414982ff0a1a080200bc017005d007600e83cb1d6201944ab43fd8b9220c2032c01d00ca0f2c21f84470a6e107c75887130e6e0ff40ad870487fb0fec21483fd08911cde21f801d067e0d344be47058b9221e221fc447079610fc03244478796007475885c512b90ff634485fb0eb50f3e2e487048797007403285bf12a61b1c4af41578b8a16fc4c3401d80ca00741e783f707960fec1fe84470e6e16ac21e8ea90a6e1d7c2828157114a18f4528473780ca058400e83fb07fe16fc42f44218b92251200ec0650842007439b8eb1087e17244f247378b7e007403289af0e2b1b1c4f4401d803a019423884208e2710f43898ea8803b00742df871500c91c8e2e4886a8e2b1b0c36386f98b922802361c5c9138d00762108065003a10fe21e8ea90d861c2200ec0650842056c2df801d04aa21d43aa815b0cc217f433588830c6a22bc07486f9087e0f4439b46f982b60cfc455425582b60954477881d115e22ac212833f0df2023c391401d80ca10842df801d0c9e0584422401d80ca) (ReplayFast.packedGroup 6 0xa240ad80f1003d06a6144821b14fa06a21f3ce33083607f414184ed0aaa0f9c2ba40c5818a2da224dc0a7050a38cc2da849b0a51137e71f8d990aa6073c249852e89870a24078449f811e0c8a233c4e90aa50416082881e81e303c453e86cc87d31d9c33042b5814e0ad2182c51f09850ace2e78680829b38cc09ec5810af604d61618322825b0a4c0a6408980160c12032c08902b6239c032851903020224096828d157a04d427788fb15122a0c283856314f604f40b941358a320194044813515ad04f625580d31e1e1542044c0650a3204f4159808911b10ace1468181055a3b6c56682650ac639241dd80d315723ce20a0cabd09de119c47d413d8112275208dc49b02e5022628c86c7011205a2075c3e107d20acc34c40898a32019407588e680cb019428c828914fa1464044811b0d8e247208dc92f0113022408d85190d8e056c4458289027a39cc4ad413d852a27b208dc51901121b1c4fe84710113050450d89d50a3218d451780650176290c144859502aa2164428812704f203a409e86010236022451b411b8b262f1a05dc11b0175022658080c911960224236c4dd0a9d02ee14485b5047e146c05d44678a9e158c192414193aa05a403285190d0638ec2b182cd0282239a1b8c29703cd050620f8289034e12ac0df81c51dca034c0a0428389da0dc453e867b04b2146c23685b083e30dc40f88282882b0a5c71c86ad0e3602bc5428f6e827b214426f84090279036e26e841480cb01944fc806501b61b1c51f40db937e019603280db02b624ba06dc06502b62b5c0328467051203c406d446780ca056c4ce40db80ca286c0aa80da80cb119c03285bd13f9119e23386c700ca2e02233cad100cb1464032892f123a0a246a0406588e201944ea40db89fa2142032c4710a320194513816911361afc4b5827501b6239a032c89b0a32088c15182891436289c032816512d6127c42840db883e088c14486d9033e119c2378d6b1682062406d81148a33262c327899c883310642db84e309e615841e484fa8a2b0a2407844e7851211bc72d845f1d1d106643885b70cf6159c29184fa84eb09d427184f3083211d42b1858284eb106c74b88710cfa15a4291851884a3138c27983c0840709d41018250893f04ac59d805a856711bc2d940fd8a3e085c1598371042e3d841ec80fc85070dc433d81c109ce127c166423f8cca1d4208dc3710506046c2c0823e89fb05945134391816a0e4227cc4750b05137e497809710a1127e1e08d02891b10ac7b1431788020bfc19e831689130a24230446d892a152a032c3410866019215bc2b703dd111e28b83c088870f042f043ed8ac60b3219fc33f05ad0f9e3a285528633191433041658812135c04b86610a2a0c6209ac2a90b6a38cc0968abd09f204d40b24377810e03521a6c28d09ea12042d4434783960a7c2ee433f893a19fc10680c705b10cd617e849705ed0c1600480ca8483090423640fb84aa007c034829b063a273471d84e714fe107c1b8828f0256165c151828307da03ea12ac06905361ce414d8069139a0c74182801f053601a412a8994863b0a6c03486e2860b0a6c64f40bb9c6602ec2c642af8b92294a14dc01f08e20a6c13f8aeb003d0a6e03485c513590a2e081888685070dc43a781f188b207c212ac3710b6a38cc28d823f8af60f0416685f6845720d407489a883e3146c27d410b845617e200fc069003e042c2df8714821716fc4d74083807e32a2034c06902aa028a034c5c900d2042c04183fb003a214c51c8931084607c2034c5c9047e042c0518083003a1b342da8e33055204b44cf806902c907c633085fb0d1207c211fc10b01061b3a115c66f1c85084e2fc82550bf908062df86c282a716fc391410b82b6028e041815302c2028c054c5c91139028e041810b02a608040b08e3b0d061214147812b003a028c27e84c9098a172451c8347020610a42cb83fb0892186c343831d05220a4c71c8e9904ea25b40a3823f0425028e2e4808302a608040b0801d14720fec1a380a30ae2038c081861b18020a4c518896d0152275a100c153010611140b0875283e30d1c2244153821611140a9847102d1054e0418c9f02a60074086876903e20802103c5c510d1080621183fb08921a242fd86610ee61b1c0f9c5c90455054e00e810d02a607c619f834d0b8a29820a9c5d702060fec30d82930bd21c02086c5c5055d042e041810b02c21b32085c01d01061c94459810d07ce054c1a685bf148e0a0c085415387f6054c22486890bf61c8c33081a882a70fec0d58103052e186a086c0830d9a1c9414685bf0217350437c408382160804041810d003a0804041815b02160a2c71985b50a36145c1fd81f10b1a02ec144899b0846265c19f84490d1217ec0a941f187f615ec1e082cd0bee266c2118997067e112434485fb03e620ca086c5b50a36145c71984ef11f6043433d85550d8215d20ebc6bb1095042e100808302b616d428283fb0dba109419f84490d0e1a2432c85fb0e3202bc0fa815503e21a2c2da85171c660f040858105056e1d7436940bb8b6a145c2e78e33055204b42cb85550aba23ec13a81d711960c12041c201003a111414d8161040e0cd40418371083e38ec31a80bb0e9e139c28d84fb022e0a9468c888508860494365408384020a6c103816106ee147c10b82870256))) (q (q (ReplayFast.packedGroup 6 0x96c75f405b87221824096401f803e016c062814d9d960952062c0c5003e05340548426829b095410b851f0aa2153c0548495058615ec0a840c5803e031402d8041003e095476581550532056c213814d00e20c2c1ff829309ee18142fd85c5122e01cc76189b5011e3acc09e83e50b65055602d801f0082095476581518b8a263a052c5c511a5016e00f80a500b62a4412a40fb893e3b0a02dc05b02090296222868100b7016c00f8d0080b7007c052805b04a9029637085cf0175016e548820710f5007e0b080fb088a078c02d801f008238ec20f8151014a262415182510b660f941904151816603ee02d879b01f5028e28d855080b7007c0b080410da5007e00f82b301fa38ec3418485051e0a9c2cb816102560e3c051821b117a138c02d898908320f0427d8575099e16cc2ac81510405028e07e815502c2028c39c40fd851e03f2159c1610d9e007c7b083d907ca23dc07d401f82c21114340801f02c211143cd81e2855f13bc1e5429d92e202d4516429b8856197213cc2b30ea5095e2018e44847b10cc31e41d387ca074a110c4051595084627486b2840f2a441f341fb88ba13e20f1c6cd15ad02c604f80b081d7097c075412f825e0d1a0ebc071129901a6184806883a70f741a441d1825e144a0b8c59902e10726314802e835b06b463281df18a906b66bc86931b7106ae2118429113106a626c83d6830b075c50a4145828a0cc41c941699c722d7a054c0a902d20a1402081cb088a05bc10d8d990ea505be07d80b282d3016c07d8185083a016c5488041088a05843408f6107ca23da054cb390081016e054831d01520104144801f02d2088c15380eb1676016c12a41698152007c00e804104aa016c5ed839e8153010422281a900820a24750841b09c61d3c0b780a902c20294366872f0a46031c0d640a9851211140548169008106a659c875282d339cc0b44185808211140548b3902d105be0e880c306060274046415394b203a4431414b844e05ca0a4c4ad096605ca064c33f1bd902a60ad80a901f6010405480c9088a0acc14484ed163e15a42b1832503a608342a68499057102a622280a90ea50436779819a8163072c1428af6815305542618254814f1adc5fd4041814e1b1c05380411caa052a020c0bb014e010431a829b1caa007c184807102c202c2020c6c700821714446404180823b2c72a81aa808303ec0348040814f029c00b8071017602a424d80fa815302a407d85c515220a4c083c1e7146502a628a80fa814f1b3c053821b0165029e36786cd017611140b48289002e02ec095841f01521a0c71d85690ac6029c1518c890992139c27d40a7871e18d43418289022e029c059c0690e71029e45e80a504620e3c22283c30206029c6258d0b03b6172449840a7888a0f0c6894017814e005c083829b0d8e17144fa40a7820e005c053810d02c2086c12a40a78176029c051c3090145029e05d8071020e005c1f880a70292171c05989408293171453640b38d7e171c52f40a7855e18d413f8ea109a20584053844107fe10a42e48a6514ba05240b740a790ca209c35f8860802f029c1848016814f041c1b7816100e2029c3638e550165052e2df876c8167007476584df0166105c0c2876f07fe09e430285fb0272038c5a58a4d029207ea059c01d1d9602ca0a4c4291d5e0d0c30140b3882e06143b786050bf601cc2e285bf14d5029e038801d02c209fc05380b10c6a1c92058c293085204a43928153083606a47aa83ff039209e426881e301d201cc0b785f90bfa17ec71c866b0d123abc0a5814906ea0dcc22480b10166040415f83d506ba0d3c12b82210fc20c520f1c1e30d7e1a320f1ca590b82296a0b7c27903920a4c09480e900e617e42ff85fd1c721884335814b02920dd41b980b1016604041ea835d04ae1744110816f0c820c5435a803303c5029e00e8161053a10f42ed8eb10bb216cc108857f060213143b786050bf6081c1ff83cf047a3a4404780a71d861da21e7c07302fe1da4047852883f716fc0fd436f820e02ec00e836f1d9639542e9436f8bae007420d85370355041e1e783fb09e201c405d889908520dbc71c8687020e11221e7c4f1079e2862278c01d079f13c41e785c5152228ea278c3cf152211143408eb115221a2a26fc28509e2137a28aca910dc1126e222849a8a1714bc24985528a0f3abc30285fb0de6188a24dc8f502d10f3e1e784258b9228e21e7c5c90d9a3ac44eb415789462aba038c15700e217142e48951129e0a6e765829a82af2524038c07104fe0f3c0b082551d962bac0ab43fd97320c8a1e7c701079e18d40b083fd04aa0ffc10d841b0a6e17244bf890f13022a84039407180e2109454886d6884b01a44b140bb82b602ec1f180bb084a01a44ca4425817610941f386d2884b056c05d810487c717244cf414d8b8a20e2082c5bf134503c60df83e3166d02ee078815504aa02ec24d8155018b0ad412a40bb82aa09540ad84450a0e142c062815504aa02ec082804f029902ee0aa80bb02b619e422283f907861d1c73486dd0b6a38cc21285170a360f0428a85fd0bf619ac3448449068614645058acb1411146625789028a2b2b6c3a5450782aa09540ad84450a0e142e28a87528a0f056c05d868a8217042c56d44fd831235a2103c5c9040d13be287850a8797143451640f18796) (ReplayFast.packedGroup 6 0x320c1878de8868f096c55440fd85460f247a6401185fe100415e833d0021019607e899e802f005c0324343802e0d4a19bc01706ad0cc600b83548653005c41f4325802e262a18ec01713b90c5e00b89d48617005c4fd42bf802e27f215cc01711590ace00b8a368533005c43f428f802e226a141c017148109d600b8a0c84a7005c48a4251802e26aa127c017136d08f600b899c842f005c4e04213802e270a107c01711a1081e00b88e68403005c41441f3802e21420bfc01710b505ee00b8836828b005c5134137802e25aa092c01714a9046600b89f88217005c4d340fd802e059c4df40fb88960fd2064c0630b72268a059c0fb0165018e031810b0165018e00b8a410402005c5158a41019203f451d83b91466094442a840501d2050c0928073026e2684499808f056a046403180098016002405880ca824b042c524843113b217e471c8eaf12de10544754063802e28ac52080c901fa28ec1dc8a3300c62844128885501d2287c15e833d07a6023c08c800901aa337c03c8632821703f41418a3a81fb005c520820100c6284477e8a2b002e040c07e8a45085e29040858a490e060e644b786770c1a04b2085c6fd042d03f607e8a2a812315b4111818909fa08e413b809081fb040c1c7806314220b2c1a2810b06520b5c24e80fd1a5d042e0318a11068a369429885410a7637c46f78df308fe3af2064c01704ea227c52080c9143e082c5248297021628ec515806314220b2c27b81030c0e175439340c984ea227c0858a3b00c6284451582cb067a0514064896e81fb143407e896e8233005c50f8a4102160ee40318125142228cc15e80e9023224cc33081338bfa19ac1ba4125850602ca08cc0171482042c1dc8063142228cc50f82bd026603a40928437168a28ac19e8b7f19be2d9c75a80dd01ee11341fa801b049e04641db412581f2140c67341198eba046454185f50aa504664ec857d0b0a0cba085c017148210dc0318a1102c621540858a3301d204640928a1f057a31ac6708097012a2d9c0bd8eb501ba0ecc77783b482f7018c5088a33143e0af40218d5902f6184c3158d9f043e14c41034125802e1c745204119802e29040b1810b00c6284408c840f002e1c1c520411994662154047817f0bfe195c50f83171455042e00b8177148103f600b8a410a0a14247ae8a4880b710cc02d4063802e29040b180171482042c0bb80171482042c1de8437191e005c42a8a3301d2290408583bd00c6291450f80fd14560d0467840fd81f2005c520810b077a018c0ae889f13b228ac50f8a450682046407e8bb1175e35c44b7410b802e290451d8275113e10bc0818125077e28cc0b1885503ce094c0854125802e290410080171482049421c81f31a8628ca0f9c0171482058c092843900c6113c00b8a3b10aa040c5228a41081e287c0f98d29068228aa0f9c0e9080a0dac217814300463ad46788b0303ce084c1298138824b018c05940fd943e29141a080fd09fe382a031c0171482080400b8a41047a28cc03181771475041e1928273041d018e00b8a41047a28cc1df81f314920a5c51584330286041c1c7810309ee181c30582950a221754358896f06b21c9c2d6812506560ccc6948e11197a018c7718f0d070d08f600b81f31492041c5208371147610dc1de844e83e7005c0838a4108721c0c227873f12de0ef4519829303ce28ea083c01714562904207840d143e28cc13a889f047a28ec0f98a490e0625bc1498106847b08f452482839d62276211ec0171482104c42a8275113e103451980e91456103c50f82ff07c20f7c14185f90cce05fc56d89a11cd227646b8896f0a1e1d8411e4283802e09d444f829714820ef4515843307b20f6c71c86ad1d5e1c6c5af89d912de02bc07f829f024a0ed42be85ad0a0a154410784af04e509d600b815d148109563058435164d041e00b8a41081a041a128c01702c6290210bc1030e4d081e2a0853b1bb637746ef820388fe35d20f9c017148207cc100c15d113d07ce1ad842d0b2604a414b84530c1a13da0f1c5990b3605ca0e0c2a717ad06ae2418d3c82df19d425f4155890606ec25d414d802e01943404145885e3abc17f82cb067a02d419b4141987238241748dda820b14bc57340fd948a24cc26b8a1e81f7170c2dc8a46816729242de8a44815316e445040a589aa134c493406989de01a2038c1c11a0501a64b6850912c9007e24c824c803b017408a4017803e005c054801d03e608040b082550bb610f4059401d802e02a4052801700e202a40b0801d029a01a200ec5d9003a1c2405dc4b108cd02ce2e489b8814b109c765801d003e156a038c01702c2053405480a480d3007c2e289ba8083034405c4017888a005c34081e302de2a440824017888a01043a9801f084a01a41f18275002d01a60598041803e01a407e86c9047e02ec038899710f63abc30285fb00820a0c10d879b09da244441983f901f503f64cd80170b9e050454880fd035624b450c8a2502aa213a034c6d308421b2400b4041803a01a450c401f888a007c020814503c610fc39241458b92007c0a280a908e207ca0a2c01f0152267a093c27d0b22040c093835b01d22b6c76685f91c7219bc2468145028d05561ff83e880830554101864f0082007c0f942038082007c2e4898c82ab1724020801f133d05461b18f82818b)) (q (ReplayFast.packedGroup 6 0xe44002801700df0c741c24047872200140a0834d002e058c78e806f092e12dc0458f7100d62d9c374804701170014034c3910e0e005a023c005072205041a680171e3a01bc24b84b705fa0b8425c815d0c2e086c0b18f710dbe011c0358b670116003c23b852b00d20dbc67b408b83b2162c4c4818103620b2c0c182a506822892043c33d145101be14683910b4a00140a08391069a005c78e82f7096e019c1a28f391ee5001600b800507220a3472d80d503d2027c2d284d10052112c2ca808706fe058c1fa80dd09ea3ae42ba84e502e63b3c0338233044a09b41cd806e80cf129424c810a800b001404d808b00ce031c2f680c30396086c1c8828d013e02c43728e4f09ca172c2d2400580ce031c061801702ce0094097898900ce031c0618025025e001400b828d02ce169c119800983022352002c09b0116019c06385ed0186072c093821b002e058c1c8828d0b2a03e400485a7004a001406e83f5060e131c31f80e103d9026e22580168117019c06380c3002e086c78e839107720efc19f810b069a12dc2318307089617b41c8828d0b2a026a033c01700ce0ee41df862d0722005c033828d01f617b40ae85950196022c225809a81f70e44085834d002e019c1df8f1d096e118c10d828d0b2a004c18380cf08962d1404dc37f0b49019e1c8828d0b4a0c1407d809b0196019c38683670722042c1a6809b002e086c78e828d0b2a033c2258b451cb6139418383f51d720da42ba83bd1e7212fa04dc391051a04c404d81cd03d61c2c2d2822f02e103ee1828367002e3c741c8828d0b2a099413380fb0136022c372844b0b4a0fd475c83690aea0ef41cd8e49097e042a07dc30506ce022400b80cb00ce059c07d41b19a1e347c1608bfe81f7086c133810b036203ec15541b187220d3400b828d0b2a10e472d84e503620c1c2d783f508ea3d3a07dc3630216099c07d8563002e3c741c8834d04ce086c0b1859501ee11dc25f84b9077a118c15640fb802e0e44085834d043616542ba83a10aae0c1c07d43678036005406540e187d60c1c070823107410d8e1c8828d0b490bf60b380168283050417e805a855f16f415788a0868b016c25f8140861716f44d142fb81d228d217cc36f05e90b4643788ed06e2238a165c89d020628e2147c11f02422fc213cc1bb097d09d622785a507020f120c5c181031612fc77c810a84bb0fac1b3866d0049081e71d8206831b14c400b8753002e170c10b80170b861b1c185417f8596016a0a1c589028631440ee8c708287076c0ef8d6682770bec745805a824f057400b815b04f1042e17c828f00b502d615e805a80e70e641e8839680b70974085805b141601cc7588a1280b7042c13a80b50216281c2158073142609d412e813b06120e3c1c9817f06c6284420584390286040c0938a0905a2258402d8eaf052618141a28993005a17ec07185170cc2110c0c6892485a3042c0398a1304ea0d8c38182d08277042c502839f0c0a042c1b18a11072605fc2fd827d081604ec0478073142609d42e18a0f04ba04f609e85e0873f042c503827500e6284c1cf870302ba25847578890873f042c16883638216264c085827500e6284c24482a304b9081e72e80f8816b0574448407384ba16ac085836302160e7c448807314160dc45048635132501ce0858275073e224421b83b307722824208839302fe081c47c892500e617e471c871b076a258405a8a06876b0e7c0858891086a105446e42078216283c08585ab040d0ece085869504e90e7e085815d04e9042e0b3810b0d8e09721c9c16102c609d218ec3db1af507fe21b81fe85eb0bd4679430582ba005a17fcf1d002d0bd667782e319c50afe189831119bd0ab6183836901f50a2e643801682ff05fc0b3884684bb272c0b3831c8477164417f8631080d041e0d18106841f0afc2dc820e831b13ac0c6856d0475084e0338c48841f005c18541198232005c3a986c700c90816081888883070a2c4f140fd82ce03f20b7c45d030503f659c820f02b62ce414c80fd1672081410940fd833e0ab418285811a82067c5ce825d08aa03f417a80d1096605ba1c8c411002d0e1e011807e855b0a7c59c82ad02ce096c124819f041d0dd610b85b904250dce2de885686df1d0c4194363942216e4509435d89561c5a0b8c5a51cb605c4317435789e6192a1aac5bd11410d4e2d780b2868b282c423842f02063b3219dc21b01650c9623a8d06862f0f0412442eb854602ca138c0b5105901a61388069148d0ace1e0824c855f040c51e429b9a5634941718d1a851f30bc14782e905c63092147cc1705ce371a13fc5c3113909c603482af12e1016e5078a0512c2281c02d889080e301c40b9426f84e20baa0e7c1250b7a28820bac1751c85049609281671439044621c82650396073c0888bd68483104432a423d868a0d2c50a42078b7a284a100c0e304ad07d6411816704010536695811f19e505160a28cd302462ff20a2c121023e2fca001c26f000608ca09bcaeb04fe059c192412d829a005c3a98317040e08f47588145056610ac0fa828f0206090409b812d0c0e175414d839904ea0b247cd424183ea3ac415182230a3e191c7a6802304ba09c412041f59c6616d422384b10312071c77480d103e90906111851f033e191c36c833b048208340608af4869f333477b43499c32) (ReplayFast.packedGroup 6 0x56c149824f09ee181412985fb0d4a19841a88251011e0ff20adc15b1caa0a62140c017050204b200bc2e1002e1b1c34042e1802e0dd2051c4ab01450b4e2b6811a85a305c45fb4043837a07140218f5e835b06b400c8926859f39e43758e80803f0b1c00f84b6858f12fc03c84c0858310bc72142a9855203720d5cea300e5016602c81aa85070b0c0d380f084f7136c2398098826f04dc0964217802e0a0c72a821682b7056c09641ed84f607b215fc8bf016a230a15ec5cd1c1637740b88dfa8537379470081711c25087e18981e183c2249a03cc4590966120c15f81bd1cee01e4017847f090212c415e860f0c2614b4315821f1b6636446f880590d460ae40fb88d71c35087e10f85410a6635fc6d2829b1b69087e6db81dd043d0afe24084b3037239e40d4428f851e367215ecdd7064e36dc0ee8e1c85770b1c38742b98a763422156c05905a50aae6e78c2d030637b20f6c1ed1ba50a6e35181f711ad0a3e60681831b490a3623f8481051507b66f881831861049673c8c0680f311fc24084b100f2321c09285c305190496258807908fe120464384b3051e059c03c8a2900b604940ae8323011e3c0c42983510bf219bc0598a2913ae3ac416581ed14710a3e03c8c8702ce2912146c16700c509ee13d81710316306213dcdc9031a309a109c5510426042a13cc07d16d909c64258271103109d62e1806284df24444a486bf132d09b60c18d20835306a46fa8c350306375a0b7c16f0be90986709818d187509060c68ddc847b3dcc77b422f88f611f46e941a98352372c0c58c1c8353063411740a580c6029449884d503520492099c26104c9021e1c8823d02ce018c120840f081a16e47588a21010e28d442b8abb016a04ca133c47d03b61b6a130c0b504c1099603185b91441098603185b9146909765a98d0d097a09640dc8e8e847b3ac4363823c8297088c27e814a84833ac42098161047b0e4434041f3896220820bdc1f306521b1c0bd4235983e05c461542339bb237dc0c18c36845f30a40b88c34844b0fb4075421b8886145c01642039e22042a0fdca23016a285209fc13f16cd07b60bf807283d70c3c1898c3083d30ef439941d38572059c44b41d1833e04ba0e7c27d04f607d20a5c3c1029506ae78c81aa839b16e4031411b8aaa046a0e5c2e1066d06c6170833083570b84167405b867a016a0c6c2e900b5062e173805a83070b9402d417185c6016a0a9c2a3062d031e24880c6825f01f458b412787e6074a08cc5470405044624c81aa81f711ac0fd40f787221d3a07ac3ad0799000e130800281d7090400b40e184ce03aa06ec489002d032e1c88e96818f01642ef819a818716e451640a799ea0afc622409b804615ca044c08906ce03da03dce5b08d2168203cc18d023101be14780a6802b124c208874508960efc25b85470b4219ec1bc8f82802301e403a8024801f01741c3400d803603d2004c00d002a01fa002c005002e3c741c8828d0b2a034c037844b1cb6086c2d284e5001e0024008863500c9004600b806f04363c742ca828d07220014069844b0b4a396c272800f0012059c0b1801103d601ec02d83c503a23b24474807503020be47b98e80802316541468391002e3c7400280d300de112c10d85a51cb61394007800909a22d140b381630c9a044475c83bb002201ee03e88e8802309bc1ac81cb0a561934092805b078a07441cd839d094e017c18f803b05ea054c008833d12fe29a42878e14801f2d1417984bf04f201e403a81eb063e19340e8837f078900260378005051a0e4400b85a50436396c27a84e50896034c5a2815d0b2a01ec237800907720efc2b0837f07022ccc02d82bb060e004c00d8115049a030a004c07b000a0a341c880170b4a396c27a80d302ce3c7400782690dce044462981eb001215d2007c07b051a0e4400b85a51cb6001406880d302ce3c7473e852b1ee6072c0078e4911a901ee1468391002e01bc2d2821b1cb613d4225800501a62d140b18595013607ac1a3864d04de0dfc75c8575018e01ec06e8232818f0a341c8801700de169472d844b000a034c5a285950436026c0f5864d06fe3ae41dd826f1e3a0444068816702c6016c1e2839b073a129c02f825d00f200ec17a837301d2238a04dc06f000a0a341c880170b4a396c272821b0896059c0b18f1d0b2a00f404d80c702ee074474180cb00c23a0403f81811ee5032e02d82f505f2062c08f829a818f031c00b809b00de059c1e286350615031e04d805b051a0e4400b806f0436396c27a84e50896057413485af08ea0c9413a81170187053414d834b0305026e00b800502ce01f404d826911a9026e00b806f077a0efc002807d02ba059c023408785f6215a037c0170c2e001406880d302ba059c78e83910436113c1f284370cda01bc03c807500fa009402d80870c6a1c4434d8065055e08f469440878136049451882bd010e373a04dc5bd039e08f45568a3480df005c1c8844f086e185c0ae8167008e01ae00b816700cf18d4466404785a22392002c01707220014023806f00d6026c02380170722001478e809f01622d6c2b5838306c20eec19a80671e720d12058c54500c9027e60781211a25026e04d806b000a022e3788c2c80d7022c0238017000a05740b18f1d051a3b8c011811700d615cc17b856b0446062c11a409b808e)))) (q (q (ReplayFast.packedGroup 6 0x336a072c2f31199035e03e80c782c6233201ac123182230c40638013180630642a281cb03d62f8401a80cf0c262fa4331832d0361031e0918c268027004c0f640bf82d6039404b8093062a185476040138026098405f40c38412023a009c01304a2001a009c0c7070a3a140098d8105ce02fc00080c304a60e6c18384cb0a9d031e6c082e705f215dc0a740c3953606345dc40bf983237947688d1d017e047467240bf9bca3a146c080bf1832374c191824105ca04fa05fcb8b1832379424b8d811d0a004c6e98241017e0c1c265854f026d02fe0008251073502de677817119c502a67028e1902e237a204cc493098a05cc0e08524812b08cc02ec235031a062c6e640538aa202ca028c22902a501260ae81630152018a01cc163003b073451e40198186018a003c019000e00e406885cd003900660a0800701a2331a003c039000e0cfc03080510032012463e8081071a3904710404981a600e2003c0390b9a00e402880190682001c6e2832d092223cc23c4007868200e4003805302aa01440b8833d00921bd2029c0510032065c0578007092e124c1a0820d194608744be853d1bfa05c46ef40518032065c05780071b5e07e47048051092e124c6f6820d01ce3832028ce091b5e373c003803900320554017805300a237b2029ce090b9a00e2028c17d0c4900e60038141070a0aaa00cc0190cbe006401c8e791b2900e600c8039031a1734092404988fa076c1a84039803239e46c24019800e0cfc15580191b0a3a6c24c81b9043212ec0bc816300721bbc19181ac80330124155833f000e05c46c58e9b093206e410c84bb02f200e401d84810dde0c8c0a1801880930aac19f80071b9e363474d84990372086419e84bb02f200e401d862909021bbc191801987120afa003c13303fe066407d80d303b2001c02e801d003201446e78d8d036a06e40c8893d1ade05f4007831d00920afa028c1ff033203ec06981d9003a0064028834100a637141a6830f036a099c6b1405383fe066407d80d303b2007400c8051000e0174099834102e20cb46c281b50372064449e8d5903b6083a00eccaf197205c465e401981f6034c0ec8051003a020400c405198ea31ac0b88c6e803b03ec06981d9068207e40298197000e04cc0ff819902b605740b180271df206ec0f78547041a0ae41388963012a320200cc0fb01a607641a081330a62006422b84510922123c6f68dc518de37f41878547057a077c13d401981f6034c0ec834103f2014c0ff8199026614c400c80b71b8a31bc1878343043a151c15e81df1cc9006607d80d303b20d040fc8ded0032035c05f401981f6034c0ec8ded18ea0d040fc8053000e04cc0ae801d071e031c0cd83330c3238342f38547057a006404c400781f6034c0ec834103fe066409980071b9e31d465e8d291bda00cc040805500a236340fc849101b30364080810c81b305b418a861d0335014610c803b023e33c2003c0fb01a607641a081ff033204cc0288caf18d634646e28081065a02dc6c2805f036a06e449e82191ab207dc013803b02d6001c06c8ce0816f0cb42f9405181f6034c0ec834103fe0664099853102e232e46378d23010200cc1878051023e33b401d82191b1605b40fc8343043a151c15e80990bca17bc05b831a8433017c62740fb83fe04cc15580fb1b0107fe190834701a60aac6c0813283b304cc190819901aa03ec0ce41998266034415580fb0c85061e0fc80530a62066401781db030e17c46e985471ba906660fc82c5037600f40ec8ef90432345c0cc862682670cfc0a0806106d103ee07d813302c601a439d413382c63ac446a40fb82c607fc0ad8069070e125c0998eb113120e4c17380fb06ba145c0668e7f04c6096464e439396ce3a02099c06902c604cc6f041ff80d20e1c3488ed103fd0e1e0b38d80870b125c09b4383804601ba0e0c0cd0382314a1bac5bd00c90dce2de8a2c86a7058c1a942d982ce0b621b4ce410aa10d9e1c8820686c7385c6f381711c050096142872900fe326c0124351861e1b6a190c21706420f94129400f82ba003a155c2ab06a230540b88c2286a30aac0c5818d1b890d366ca85cd1b1507be0f781ac869700ac68b41c3831201e40e141cb8396316c5aa41d59f060752098c2170262393213fc27f113d0d1e17382f8868b121473143419b4e36bc0b88d9e867f376c70481711bf10cf601781711ac5005e72f8016827b04f400b421b8436005a0f4c1e9002d005600a8016866f3cdc00b43358886005a0ffc1ff002d0cc634a80168383070400b40cd819a005a194c6f7002d0c9e39f8016864b2f5c00b431f8e06005a105c20b002d0c761d88016862f18ec00b430b88c2005a17dc617002d012e025801685f3323c00b42f58bc2005a179c697002d09a6134801685d3398400b42e7886e005a172c3b9002d0b8e1df801685c30ef400b4299881a005a140c439002d09f621d801682b3056400b415f82be005a129c44f002d09462268016849f104c00b4217881e005a107c0491181075e00b802d098a110a0bdc44b002d05de249813682cf05dc00b416382ce005a0b0cde9187a063470c415d82ba005a0adc163002d04de25f8079096d04b602f86a081fb08e434d8636802f005c1078017026d023e285854e802f005c0968eb1042e05840bd840b04fa395407e81d70502) (q (ReplayFast.packedGroup 6 0xe4401b8e5b04b2096c71d828b092601fc14682f3008201a40b384bd06ce01ec2aa806d009e06e41248988809f013c1b7805680870d5444e403f945a24d442b8a4702ca288201bc493026e001477882f3006e01f474a80cb119900de2498137007e0b8417d82e702b60e442ca8c9300860bdc29282d5099600dc3398f8306be0eac596806e8087010c2498137007e0b840ae82fb000a06f40418f0101a9020e170815b001a01bc7898eb71dda3c8408940438722124c09b803f05c2057417d82e702b60014778859501961d04144856b1d2a132c0de86731e02035475b80831a1a044c037403f800a3bc400b8493026e0014778803502ba00fc0c984830222063c0ca8043070500fe0028ef10926022c09b400d807e0034056408b872200d40ae82fb05e616544668065131201f40de819f0a4e069418b86850996056c06380d7018a01bc04f808b0b46150c1be800107e9035e01181150c220542063c39101f20e8403785a3022a097c06f8f8281570b8401a802303ca2cda044c08902c602ac05fc4b5119902ae06b82e1011202fc072807d04f202ac06340e582c6022446640d78aa2146c044816312063ac44c4408982ba022406b807d01ca01f425a831f05de042a072c28103e6086a06cc28104362f242f1858f0b1a033206bc08905c202fc18f815b01ae11642578211090a121c27580d9035e039407e890c81cb3a3419240d98aa2042c0638eb71891035e140821b02c62352063c21301a902de4e8888503ce274a044c281017e0224275821b09c2058c0638475016e0bc2063c163050202fc04484eb043603342a3814100fa2352044c28104a6093c1fb82fb02c602fc193815d018e0c7c1408327017e082c129815d05f637ac12783f702c613440448e6902721804355859d00c502261388cf90112332a063c20b018e074c18f884d1256285c4b383191445031e1058deb01d207d403188491032212c09484331bc20db411d40bf82c60a042a984af043602de25a88d4809b0a5c12a804c8163396c1458d5f0189029e6af825c8127042c049834f0351024e08580790352398c04a408188161024528407f844a005a035c0330242047c36a8bed02e22faa033c633046206fa02fcd2b00be346a030c0610a7e02c2030c0e51c2500ce0198d1704da2fe2019c0330316063468a405f82e2349202bccdf17de060c6754053807a047c68d404185ce0b84129403d816e33ca019c2d117e9003e111867f1a0a2aba004c16300ce0b8c0b1803d11aa010406882e5001e002401982e906020fac191805300be18cc5d0848500ae1544096811b053e1b44125405782f60b8c0b188d50066002419182e907d60104029805f0c662e8424281d70165014e1718163007a235402080d105ca003c004803305d20c040bd805300ae04f415982a311ae08241358ee680af058c39d405391aa00b4029403d85c60024019832302c605ec01e4041801200cc191804102c605ec171810b007b12fc23f854709da00f2020c03305ca0b8c31680f501a900ce17282e30066058c0bd8d81119a18d40208d071e220d4a020cf110aa100ce019804101a60b8c2498ef703510156073828e808300240bd82e302c600cc25f854f09da13a401ec5f50b5e1cea019c0d3021500c66d88da102e236a2004c2e30012058c46f805b11c100ae01580d706220782015cc5f02e23182013c4c70a0100260b1806700d6002417182e501f63604035800905c60b9407d816311aa0b8c0bd873b043612040d4400985c60b94035805d01a60344007800902b6058c030807f0c66009c01e804102d60534019854f056e00c40e4822f025a249c0fa831f014e05bc760860f18f602fc0158cb700ae322a015c09306960c4c049802b1a5900ce17182e5001e0184319814d006611fc6b2403385c6018403f82e500d6017406980d1001e031c31a8081197e37bc02a80331b610206171847f097a1ca42f1403180ba034c06881630aa6153c24984bd09061bbc02081c9124e35540408c69195a360c01881868103020410f8c6d1886189462e40819be233043128d9080c30b8c172800f00be018406340339a5632fc63b8dd11bde00cc6c740618c6a058c46a8d6b0e7500ce248808103f200cc06c405d80c2017207dc2030aa101ae03581630e5503d603082d8817b08dc11c8285058902760db81b50932097202ec19d0d4e1542027c06d006a013c009815b01f202f401a815b01f201b4027805d045633740c58bea80bb00d402d83c5013a01b40b1825101ea140c240807b0afa017207aceb10516006205ec171031a0c341158bec813b058c4c4404f806a0c8c04e80a102c60f1402781091311013e01a86ed042e0f146a4832301423d7c05e8e350d7a0edc163849501ea11741168579097a013c7b3808e81eb0b1c1ae823d035101b601a8163075e3a1401a83c5074a01b4126898881cf039c0b8818d1815039e604818b1b3503962a08db081af36ac0b88da2816315146de4035806a02c4032854105c6056c07c81630a7e0dbc66c403585c600d40ad80f8806b035c0a2815d02c602c401a82e1022e0bac170815d022e05ec1288163016200d406b800105c602cc01685b30af603d41228f83119a05240e240b182c62e34466403581ca2e3414582e306ce057400280d705c205140118f69038e0bb401a8cf50162) (ReplayFast.packedGroup 6 0x25404e81bb04ba093401d815b1d6900be1d7869e8057389417080a9074e1a7a013c4ab199a38ba012c167146a07a4548807f144212ac2c280b51bd1004e05980eb0ac6005c242859f0722165417382530082004c1ce8585024e0d5c1dd83f5025600fa009ca470db2004c0d3845f026e14e2009c247049a22841d3809501a20a74009402193b6268c11188ed147a0084012864712e219dc306815d190a2282012c0210cee183433886a50cd217ec4ed89a3044623b4012846508d603dc0598a49004e159411383c70e62090c122885700da24d4097840b0b3a1bcc00780091b59009e51e88ed13b628d40158257096a04bc03e81d1024606cc61e4025947a00940598635146a08840ad8856804b05744508a3d0446009451a835b0442215c143802700fe3a9c64280af034625c2013ca35149208040774025947a18d4524815b10ae321427b8147081625c414880af0122041a010ca3d13b6268c01080b3148e03ac2b18635146a00940ac802310ae03fc00e842b06e500961aa82af0581008e15081570c3d008651e88ed004200940818022804b28f44768073001212d46988d391a6e0b8c2aa8f0d146a128c2458e431a2210ac02c4021947a03fc0398009096a008451a8e43085e008e0ae88a080430b241718e09027628b4068832d198d00760ba8220802732ec66281711969004626280328007042c19f805700060f1406982e906060044180832302c601d401880130aa20ad405d801d01da323408d80a8803b26240788283033e0cd41d14013802606d4243801d131203c4028833a803b18d40c08b3c802706fc0098635103e00940768b470471004e4c48065033e069c2a2853b1e523852001c363067e0f141c0803d023e017c19f83c502ba058c1b1817b00ae045c00180130012154c2a88749090a046c702401386ea01944d18061090a075a001c33f06f20e04085807501a601140b1817b053218d423b856d00060fd4013829b0aa60292004c0210592042c01b800903060b24010802b000e004c0278cde8027048c004c0370592008402a802b000e002414c8c1300de00742a780130046020401782b50d7a38d45d080a11ed215941ae401d8042001c0158009006e01bc0b18a8d00f212ac0f18299007201ac1c58035059a0cbc00580d902fe0072035c02b000e05ec1bf84c717520dda01cc547000e00ac004806f053212ac03580770586002c2aa817f019a00e2009c47d00560dac009854f05760c24011406f80420b24015804f000d00de0c5802100de008401582c90102002c067832d006d01be037800a81073c2c78382ac8043002c041855101a20082041c0d102fe0b240b180210e9200ac4cd80a905a60d8a010c02b000e034c00481b90102008400540818a8e0c8c011402182fe058c1068081004225a2040c17106560cb46594077858600d41c5406f865605c460d406d839e018a02bc00907890136757800a809301e401e4033890a046a00dc25b04c60c2a00cc2c702ee0332005c163001628b40248089003201341e240198502006402480090176086c4c48167003205741408049001202ec10d811701460224194881f0036002404482810b2e034c0088135006a04c200dc033040a27aa00cc04902b6006c00c828101120c7c4258965010201340ae8a25078a265c44a8009052613dc30289cf0bf6024410d401b82b6006c18f82ff02ba25940c288950bf20a4c71c84f7144a013675889ce803728b4005c1630016006c036400b809a057410b800b02b616ac02482e705c2058c0368a9114fa13b40fe83a11ee609dc2a78553011e3bdc3a2835d0342046c01a8f89076e03fc511889516be181419c884a809b16ac02b839100360bf402082ff0016056c0fd884b144606142fe866b1609006e005830502c6225451183711449002e0ad804902ce058c0ae806d001615442828895009a2892005c06b0012059c01184ab0016036c2a7400b84be01ac31a859502f60b8c0048299002a12ac2a782cd0b3e00d41fa8f6d0016006c47e406d8b560062035ca7d09da097c2a780150aa5015e0b180188093058c0038089009201a400c40498092058c512404982c6001c0448a2d02c601240038089112a0dc400c8a230c6a265a024c007011209f40af8331003100de01b8049195a060c65b404983160634655403797ce2f940b88be2806b0d941b083c480570f140034023804600dc004817b006a141403c81631312086c01c8049009a268a011c023006e002403c817b05c6058c01a8119103e015c0ce80750376034c06880b900d60adc10d891b0392050c01589cf02e20cb4658402b839207740154057806e008c00482e302b6015c33f86390d1e3ce43ab406b801205ec03a81b90376034c0688011008a01ac03b8239011a1594265835c80d70a641bd838103aa3a344bc80c280af0b8c035804f870206a2011c0370012056c0ae80350232008c027809b01821a6c771838107de1d5a027c035023200dc171800900f205ec0ae81170436058c249804f0d72015c009806304ca13642dc893480af088c6ad80a70179013e01a8037001201e40bd815d022e086c0b180c8806f001c25a808902c61cec01ac4930722001477882f3006e01fc72d825f006a005402b4035809e00147788037092601fc179803500af02fc0034035806a0f12027c0051de2))) (q (q (ReplayFast.packedGroup 5 0x322427e847704e60212005c27f00c6170c5188a3905960d6c201842f072a007433888530cd20a1c72280e301dd002600380650b862682003c163000e002c0448009063e0574006400b81120ca400182810436002c03c88cc801b274c4aa82a5110a06ac642400b8112002414082a30436003c03c848100ae37fa003c015004e001c179804b08e200446af8550800f007c0148007004a002c171800d0aaa34ec2a8400d8d0603ac07c836f19f5002e7048e23001615547868d3b094238841958df8800f001c004858b05fe0e441e280570c6a2654488802f0d060a2c19b883309ba0b6c04b8e0318e60d7400688ce805f3c346af84a1000500a604482fb078a18d40f88988803f2a4427681fd1312007c04482fb03e20f1200fc5551a76357c2a440158052058c00f82f5002a004a00fc8d513122a4403f89cd0956007a015c0ff003900a60b18027050202242d782f51c66146c00489d3022e0b5c1528d26804f058c0e68012802b0e4400a8a9109da07f43cd8a7d119a266c419825b04b20314216824901fe069c00e89990ace38d40384015802a007c4ca8a1911be18d403f8a17034e0dc474782a1112500560128015051a0e4400383c500ae12ac03884dd01620b7404a4025896a12a403f88cc802b0e4400a86fb04a6001c13e84b5008d00560ce828d0c6a233425a84ab0012001c0388bab002a11b200fce2502f6007c193800300ba058200fc0251a72048400f8c3c804b007c61e812319fa3c241a4401f81a60d2200bc0130b7216f4173801711aa26244ec89d703d22a4431a807f01d61b2c23284ab066237a41d283a915da042c029807500cd005e17380130b7a009403280b311d216541c880170512134400f8585024e00a47a48252803f1b644b6801f02b2009a00fc01701d6121400f82e11c4a02642778e28803f18d4518885301d203ac00b8485003e38940548cfd074e2d9c167401f803e043c013c043052a28a2012c0130b72059c01288cd133226840f48027005613b44ca80b502b60dbc07c8ce880570e4471d8e5b106609dc0628adb01fe043c2fc816910f5009e0f480690722059c2be8585074a0b3471d807b040e0dbc0244025802616e401385850049009e0b3838f004e1cec47181e9152201fc46f802b016a126424b8dcd1bb2361c02d8082804f004c2dc802b0956009603f80628027276c4d188ed0042004c012802702ce00bc01982e11c460d145c640338b0a059c1738223010e094c1d283a90c8e0d8c731845b020900be0b382e7096a1a440438253074a0ea404981bb037218da013c9db134623b40108013004a059c1738027005612d40438253005e) (ReplayFast.packedGroup 3 0x262400180dd052218d415480b68007001c4ec85c313ad0006001800102ba058c003800904d20194137887a800700040ae8163050200b417a857b05460f244668009033e01e4070801b0c8e0b7c17d8003015606fa000c15d000e058c15180dd04fe088c140802d05ea15ec395800b04ea00442bd8581001a0a8c06e8a4514720b2c429896d0816000412f800e802315ec29083c9033e0b4c0c480fd0385003e14c828105263214288860506b217ec7c180910781000615180dd148a15ec2c0800d10a6102c51c842f0a0a052c29084c5099a25b451482b105260004766850701c611dc498400d844604ac14380f3118a)) (q (ReplayFast.packedGroup 2 0x36fa003c00100063ac40b38163131208fc4ec89d1063e25540ad815d107a221432485f91c720132001c00102c6005a000c00302c6000400380130b7a275a001c0070002058c05980030026019451c842d0c6a03ac518856300120dc4021400994720564011802b10a5000e00081630b7a0082000c1630002) (ReplayFast.packedGroup 1 0x2000c758800702c626244eb85c300c60e4417d80dd000a0104153891b0032255410a8031074a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25458 : (runProg 6 (evenMask 217) (s25458,get4 s25458 0) p25458).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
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
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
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
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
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
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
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
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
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
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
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
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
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
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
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
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4633 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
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
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6207 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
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
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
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
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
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
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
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
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h12 h28 h60 h64 h72 h76 h80 h88 h98 h103 h104 h124
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u16 := (R u80 Z777 80)
  have u92 := (R u28 Z1413 28)
  have u27 := (R u60 (R u28 (R u12 Z1423 12) 28) 60)
  have u26 := (R u60 (R u28 (R u12 Z1429 12) 28) 60)
  have u32 := (R u60 (R u28 (R u12 Z1432 12) 28) 60)
  have u20 := (R u60 (R u28 (R u12 Z1433 12) 28) 60)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u59 := (R u64 (R u60 (R u28 Z3059 28) 60) 64)
  have u58 := (R u64 (R u60 (R u28 Z3065 28) 60) 64)
  have u52 := (R u64 (R u60 (R u28 Z3070 28) 60) 64)
  have u44 := (R u64 (R u60 (R u28 Z3071 28) 60) 64)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s25458 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4691,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1172,(R Z5704 u27 27),Z1172,Z1172⟩,⟨(R u45 Z2334 45),(R Z6798 u104 104),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3458,(R Z7782 u52 52),Z3458,Z3458⟩⟩,⟨⟨(R u1 Z195 1),(R Z5245 u26 26),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u93 Z1528 93),Z5980,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2550 113),(R Z7018 u44 44),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3739⟩,⟨⟨(R u12 Z513 12),(R Z5389 u20 20),(R u12 Z513 12),(R u12 Z513 12)⟩,⟨(R u109 Z1905 109),(R Z6206 u44 44),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2785,Z7307,Z2785,Z2785⟩,(R Z4298 u20 20)⟩,⟨⟨Z920,Z5573,Z920,Z920⟩,⟨Z2178,(R (R Z6542 u44 44) u98 98),Z2178,Z2178⟩,⟨Z3043,(R (R Z7571 u44 44) u88 88),Z3043,Z3043⟩,(R Z4515 u32 32)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z5079 u20 20),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z1278 u26 26) u27 27),(R Z5724 u32 32),(R (R Z1278 u26 26) u27 27),(R (R Z1278 u26 26) u27 27)⟩,⟨Z2381,(R Z6848 u104 104),Z2381,Z2381⟩,⟨Z3531,(R (R Z7819 u44 44) u52 52),Z3531,Z3531⟩⟩,⟨⟨(R u72 Z286 72),(R Z5267 u32 32),(R u72 Z286 72),(R u72 Z286 72)⟩,⟨(R u93 Z1591 93),(R Z6022 u59 59),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2615 113),(R Z7099 u104 104),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3866⟩,⟨⟨(R u28 (R u12 Z573 12) 28),(R Z5452 u27 27),(R u28 (R u12 Z573 12) 28),(R u28 (R u12 Z573 12) 28)⟩,⟨(R (R Z1972 u98 98) u104 104),(R Z6264 u104 104),(R (R Z1972 u98 98) u104 104),(R (R Z1972 u98 98) u104 104)⟩,⟨Z2828,(R Z7362 u104 104),Z2828,Z2828⟩,Z4356⟩,⟨⟨Z968,(R (R Z5606 u26 26) u32 32),Z968,Z968⟩,⟨Z2220,Z6582,Z2220,Z2220⟩,⟨(R Z3205 u128 128),(R (R (R Z7646 u52 52) u88 88) u98 98),(R Z3205 u128 128),(R Z3205 u128 128)⟩,(R Z4540 u32 32)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5134 u27 27),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1402,(R Z5745 u32 32),Z1402,Z1402⟩,⟨(R u109 Z2424 109),Z6887,(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3641⟩,⟨⟨(R u72 Z328 72),(R (R Z5319 u20 20) u103 103),(R u72 Z328 72),(R u72 Z328 72)⟩,⟨Z1734,Z6082,Z1734,Z1734⟩,⟨(R Z2680 u124 124),(R Z7147 u104 104),(R Z2680 u124 124),(R Z2680 u124 124)⟩,Z4155⟩,⟨⟨Z722,Z5497,Z722,Z722⟩,⟨Z2033,(R Z6410 u98 98),Z2033,Z2033⟩,⟨(R u64 Z2855 64),Z7492,(R u64 Z2855 64),(R u64 Z2855 64)⟩,(R (R Z4426 u26 26) u32 32)⟩,⟨⟨(R Z1038 u88 88),(R Z5645 u26 26),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R Z2290 u76 76),(R (R Z6622 u59 59) u104 104),(R Z2290 u76 76),(R Z2290 u76 76)⟩,⟨(R u64 Z3272 64),(R (R Z7680 u59 59) u88 88),(R u64 Z3272 64),(R u64 Z3272 64)⟩,Z4588⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z5166 u103 103),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u93 Z1488 93),(R Z5833 u103 103),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u113 Z2510 113),(R Z6973 u88 88),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3690⟩,⟨⟨Z455,(R (R (R Z5365 u20 20) u32 32) u103 103),Z455,Z455⟩,⟨Z1818,Z6136,Z1818,Z1818⟩,⟨Z2764,(R (R Z7250 u44 44) u98 98),Z2764,Z2764⟩,Z4219⟩,⟨⟨(R u80 (R u72 Z817 72) 80),(R Z5532 u32 32),(R u80 (R u72 Z817 72) 80),(R u80 (R u72 Z817 72) 80)⟩,⟨(R u109 Z2115 109),(R Z6460 u88 88),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2978,(R Z7531 u104 104),Z2978,Z2978⟩,(R (R Z4470 u27 27) u32 32)⟩,⟨⟨Z1114,(R Z5671 u27 27),Z1114,Z1114⟩,⟨(R u109 Z2317 109),Z6726,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3357,(R (R (R Z7751 u44 44) u58 58) u98 98),Z3357,Z3357⟩,(R Z4633 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4707,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1195 u88 88),(R Z5710 u32 32),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u45 Z2338 45),(R (R Z6819 u88 88) u98 98),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3464,(R (R (R Z7797 u44 44) u52 52) u104 104),Z3464,Z3464⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z5250 u27 27) u103 103),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u93 Z1533 93),Z5994,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2557 113),Z7054,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3759⟩,⟨⟨Z554,(R Z5420 u32 32),Z554,Z554⟩,⟨Z1924,Z6214,Z1924,Z1924⟩,⟨Z2795,(R Z7312 u104 104),Z2795,Z2795⟩,(R Z4310 u20 20)⟩,⟨⟨Z924,(R (R (R Z5587 u26 26) u27 27) u32 32),Z924,Z924⟩,⟨(R Z2186 u98 98),(R Z6550 u98 98),(R Z2186 u98 98),(R Z2186 u98 98)⟩,⟨(R Z3047 u124 124),(R Z7597 u104 104),(R Z3047 u124 124),(R Z3047 u124 124)⟩,(R (R Z4522 u32 32) u103 103)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z5097,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u93 Z1292 93),(R (R Z5728 u32 32) u103 103),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u45 Z2386 45),(R Z6853 u58 58),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3546,(R (R Z7828 u44 44) u59 59),Z3546,Z3546⟩⟩,⟨⟨Z290,(R Z5290 u103 103),Z290,Z290⟩,⟨(R u93 Z1595 93),Z6038,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨Z2660,(R (R Z7111 u44 44) u88 88),Z2660,Z2660⟩,Z3878⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z5456 u32 32) u103 103),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R (R Z1976 u98 98) u104 104),Z6280,(R (R Z1976 u98 98) u104 104),(R (R Z1976 u98 98) u104 104)⟩,⟨(R Z2836 u103 103),(R (R Z7370 u44 44) u104 104),(R Z2836 u103 103),(R Z2836 u103 103)⟩,(R Z4372 u26 26)⟩,⟨⟨Z979,(R Z5618 u26 26),Z979,Z979⟩,⟨Z2225,(R Z6590 u58 58),Z2225,Z2225⟩,⟨Z3209,(R (R Z7654 u52 52) u88 88),Z3209,Z3209⟩,(R Z4550 u32 32)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z5139 u32 32),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1408 u92 92),(R Z5752 u32 32),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R (R Z2457 u16 16) u44 44),Z6918,(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,Z3649⟩,⟨⟨(R u72 Z334 72),(R Z5331 u20 20),(R u72 Z334 72),(R u72 Z334 72)⟩,⟨Z1765,(R Z6096 u59 59),Z1765,Z1765⟩,⟨(R u113 Z2714 113),(R Z7154 u44 44),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z4163⟩,⟨⟨(R Z747 u16 16),(R (R Z5510 u26 26) u32 32),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z2041,(R Z6420 u104 104),Z2041,Z2041⟩,⟨(R (R Z2887 u104 104) u128 128),(R (R Z7502 u88 88) u98 98),(R (R Z2887 u104 104) u128 128),(R (R Z2887 u104 104) u128 128)⟩,(R Z4436 u26 26)⟩,⟨⟨(R u29 Z1044 29),(R Z5652 u26 26),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R (R Z2294 u76 76) u124 124),(R Z6654 u52 52),(R (R Z2294 u76 76) u124 124),(R (R Z2294 u76 76) u124 124)⟩,⟨(R u64 (R u60 Z3281 60) 64),(R Z7736 u98 98),(R u64 (R u60 Z3281 60) 64),(R u64 (R u60 Z3281 60) 64)⟩,Z4599⟩⟩,⟨⟨⟨(R u65 Z128 65),Z5188,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u93 Z1492 93),Z5849,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u113 Z2514 113),(R (R Z6993 u98 98) u104 104),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3708⟩,⟨⟨(R u12 Z472 12),(R (R Z5369 u20 20) u32 32),(R u12 Z472 12),(R u12 Z472 12)⟩,⟨Z1831,(R Z6148 u52 52),Z1831,Z1831⟩,⟨Z2772,(R (R Z7255 u59 59) u98 98),Z2772,Z2772⟩,Z4231⟩,⟨⟨(R u80 (R Z826 u76 76) 80),(R Z5536 u32 32),(R u80 (R Z826 u76 76) 80),(R u80 (R Z826 u76 76) 80)⟩,⟨Z2133,(R (R Z6470 u52 52) u88 88),Z2133,Z2133⟩,⟨Z2990,Z7535,Z2990,Z2990⟩,(R (R Z4484 u27 27) u103 103)⟩,⟨⟨Z1140,(R Z5679 u27 27),Z1140,Z1140⟩,⟨(R u109 Z2321 109),Z6743,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3375,(R (R (R Z7757 u52 52) u59 59) u98 98),Z3375,Z3375⟩,(R Z4644 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4720,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1199 u88 88),(R Z5715 u32 32),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u109 Z2358 109),(R Z6824 u88 88),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3489,(R (R (R Z7801 u44 44) u59 59) u104 104),Z3489,Z3489⟩⟩,⟨⟨Z255,(R Z5258 u32 32),Z255,Z255⟩,⟨Z1553,(R Z6002 u44 44),Z1553,Z1553⟩,⟨(R u49 Z2591 49),(R Z7085 u98 98),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3811⟩,⟨⟨Z558,(R (R Z5432 u26 26) u32 32),Z558,Z558⟩,⟨Z1940,(R Z6224 u58 58),Z1940,Z1940⟩,⟨Z2810,(R Z7326 u52 52),Z2810,Z2810⟩,(R Z4318 u26 26)⟩,⟨⟨Z932,(R (R Z5597 u26 26) u27 27),Z932,Z932⟩,⟨(R (R Z2210 u44 44) u59 59),(R (R Z6562 u59 59) u98 98),(R (R Z2210 u44 44) u59 59),(R (R Z2210 u44 44) u59 59)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z7607 u104 104),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩,(R Z4528 u32 32)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5111,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1353,(R Z5734 u32 32),Z1353,Z1353⟩,⟨(R u45 Z2396 45),(R Z6858 u104 104),(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨Z3561,(R Z7844 u59 59),Z3561,Z3561⟩⟩,⟨⟨Z314,Z5299,Z314,Z314⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6062 u98 98),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2667,(R Z7132 u98 98),Z2667,Z2667⟩,Z3885⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z5460 u32 32),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1990,Z6366,Z1990,Z1990⟩,⟨Z2840,(R (R Z7377 u44 44) u52 52),Z2840,Z2840⟩,Z4386⟩,⟨⟨Z986,(R (R Z5630 u26 26) u103 103),Z986,Z986⟩,⟨Z2236,(R (R Z6604 u44 44) u104 104),Z2236,Z2236⟩,⟨(R Z3259 u128 128),(R (R (R Z7661 u52 52) u88 88) u104 104),(R Z3259 u128 128),(R Z3259 u128 128)⟩,Z4555⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z5143 u32 32),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1412,(R Z5794 u103 103),Z1412,Z1412⟩,⟨(R u49 Z2490 49),Z6950,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3671⟩,⟨⟨(R u80 (R u72 Z384 72) 80),(R (R Z5347 u20 20) u26 26),(R u80 (R u72 Z384 72) 80),(R u80 (R u72 Z384 72) 80)⟩,⟨Z1789,Z6114,Z1789,Z1789⟩,⟨Z2734,(R Z7181 u44 44),Z2734,Z2734⟩,Z4176⟩,⟨⟨(R u80 Z757 80),(R Z5519 u26 26),(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R Z2053 u8 8),(R Z6428 u52 52),(R Z2053 u8 8),(R Z2053 u8 8)⟩,⟨(R (R (R Z2891 u88 88) u104 104) u128 128),(R (R Z7506 u52 52) u88 88),(R (R (R Z2891 u88 88) u104 104) u128 128),(R (R (R Z2891 u88 88) u104 104) u128 128)⟩,(R Z4451 u26 26)⟩,⟨⟨(R u93 Z1082 93),(R (R Z5656 u27 27) u32 32),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u45 Z2302 45),(R (R Z6664 u52 52) u58 58),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3321,(R (R (R Z7742 u52 52) u98 98) u104 104),Z3321,Z3321⟩,Z4615⟩⟩,⟨⟨⟨Z141,(R Z5198 u20 20),Z141,Z141⟩,⟨(R u93 Z1496 93),Z5862,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2518 113),Z7004,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3718⟩,⟨⟨Z503,(R (R Z5374 u20 20) u103 103),Z503,Z503⟩,⟨Z1854,(R Z6164 u59 59),Z1854,Z1854⟩,⟨Z2776,(R (R Z7265 u44 44) u104 104),Z2776,Z2776⟩,Z4247⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5541 u32 32),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z2158 u44 44),(R Z6480 u88 88),(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R Z2994 u124 124),(R Z7541 u104 104),(R Z2994 u124 124),(R Z2994 u124 124)⟩,(R Z4496 u27 27)⟩,⟨⟨(R Z1145 u88 88),(R (R Z5686 u27 27) u103 103),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u109 Z2325 109),(R Z6757 u44 44),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3384,(R Z7771 u104 104),Z3384,Z3384⟩,Z4660⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5062 u32 32),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z1224 u8 8) u20 20),(R Z5719 u32 32),(R (R Z1224 u8 8) u20 20),(R (R Z1224 u8 8) u20 20)⟩,⟨(R u109 Z2362 109),(R Z6843 u98 98),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3500,(R (R (R Z7806 u52 52) u59 59) u104 104),Z3500,Z3500⟩⟩,⟨⟨(R Z270 u8 8),(R Z5262 u32 32),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R u93 Z1580 93),Z6010,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2605 113),(R Z7089 u52 52),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3821⟩,⟨⟨(R Z562 u76 76),(R Z5442 u26 26),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1948,Z6244,Z1948,Z1948⟩,⟨Z2817,(R (R Z7355 u44 44) u98 98),Z2817,Z2817⟩,(R Z4328 u32 32)⟩,⟨⟨(R (R Z957 u20 20) u27 27),(R (R Z5601 u26 26) u32 32),(R (R Z957 u20 20) u27 27),(R (R Z957 u20 20) u27 27)⟩,⟨(R (R Z2214 u44 44) u59 59),(R Z6574 u44 44),(R (R Z2214 u44 44) u59 59),(R (R Z2214 u44 44) u59 59)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7625 u59 59),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩,(R Z4535 u32 32)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5125 u26 26),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1357 u92 92),(R Z5739 u32 32),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u109 Z2411 109),(R (R Z6863 u44 44) u52 52),(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3632⟩,⟨⟨(R Z322 u8 8),Z5312,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6070 u104 104),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2676 u124 124),(R Z7138 u44 44),(R Z2676 u124 124),(R Z2676 u124 124)⟩,(R Z4143 u27 27)⟩,⟨⟨(R Z694 u16 16),(R Z5473 u103 103),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z2001,Z6382,Z2001,Z2001⟩,⟨(R u64 Z2848 64),(R (R Z7386 u52 52) u59 59),(R u64 Z2848 64),(R u64 Z2848 64)⟩,Z4407⟩,⟨⟨Z1025,(R Z5639 u26 26),Z1025,Z1025⟩,⟨Z2269,(R Z6612 u104 104),Z2269,Z2269⟩,⟨(R u64 (R u60 Z3265 60) 64),(R (R Z7668 u44 44) u88 88),(R u64 (R u60 Z3265 60) 64),(R u64 (R u60 Z3265 60) 64)⟩,Z4575⟩⟩,⟨⟨⟨(R u1 Z104 1),Z5148,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u93 Z1484 93),(R Z5819 u103 103),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u113 Z2506 113),(R Z6956 u58 58),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3680⟩,⟨⟨(R u1 Z408 1),(R (R Z5358 u20 20) u27 27),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R Z1813 u103 103),(R Z6124 u88 88),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2754,(R (R Z7230 u88 88) u104 104),Z2754,Z2754⟩,Z4188⟩,⟨⟨(R u80 Z807 80),(R (R Z5524 u27 27) u103 103),(R u80 Z807 80),(R u80 Z807 80)⟩,⟨Z2083,(R Z6444 u59 59),Z2083,Z2083⟩,⟨(R u113 Z2928 113),(R (R Z7524 u44 44) u98 98),(R u113 Z2928 113),(R u113 Z2928 113)⟩,(R Z4462 u26 26)⟩,⟨⟨Z1095,(R (R Z5661 u27 27) u32 32),Z1095,Z1095⟩,⟨(R u109 Z2313 109),(R Z6684 u59 59),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3339,(R (R (R Z7746 u59 59) u98 98) u104 104),Z3339,Z3339⟩,Z4620⟩⟩,⟨⟨⟨(R u72 Z179 72),Z5231,(R u72 Z179 72),(R u72 Z179 72)⟩,⟨(R u29 Z1508 29),Z5962,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u49 Z2528 49),(R Z7011 u104 104),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3733⟩,⟨⟨(R Z508 u76 76),(R Z5381 u20 20),(R Z508 u76 76),(R Z508 u76 76)⟩,⟨(R (R Z1867 u98 98) u104 104),(R Z6194 u98 98),(R (R Z1867 u98 98) u104 104),(R (R Z1867 u98 98) u104 104)⟩,⟨Z2781,(R (R Z7275 u44 44) u58 58),Z2781,Z2781⟩,(R (R Z4271 u20 20) u32 32)⟩,⟨⟨Z883,Z5555,Z883,Z883⟩,⟨Z2165,(R Z6534 u98 98),Z2165,Z2165⟩,⟨Z3037,(R Z7547 u44 44),Z3037,Z3037⟩,(R Z4508 u27 27)⟩,⟨⟨Z1154,(R Z5698 u27 27),Z1154,Z1154⟩,⟨(R u45 Z2330 45),(R Z6771 u104 104),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3451,(R (R Z7776 u44 44) u52 52),Z3451,Z3451⟩,Z4675⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4702,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1187,(R Z5707 u27 27),Z1187,Z1187⟩,⟨(R u45 Z2335 45),Z6801,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3460,(R (R Z7784 u52 52) u58 58),Z3460,Z3460⟩⟩,⟨⟨(R u65 Z221 65),(R Z5246 u26 26),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u93 Z1530 93),(R Z5982 u88 88),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2552 113),(R (R Z7025 u52 52) u59 59),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3741⟩,⟨⟨(R u12 Z519 12),(R (R Z5395 u20 20) u103 103),(R u12 Z519 12),(R u12 Z519 12)⟩,⟨(R u109 Z1906 109),(R Z6207 u44 44),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2786,(R Z7308 u88 88),Z2786,Z2786⟩,(R Z4300 u20 20)⟩,⟨⟨Z921,Z5582,Z921,Z921⟩,⟨(R Z2183 u98 98),(R (R Z6544 u44 44) u98 98),(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨Z3044,(R (R Z7589 u98 98) u104 104),Z3044,Z3044⟩,(R Z4516 u32 32)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z5091 u32 32),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u93 Z1281 93),(R (R Z5725 u32 32) u103 103),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u45 Z2383 45),(R Z6849 u44 44),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3542,(R (R (R Z7820 u44 44) u52 52) u58 58),Z3542,Z3542⟩⟩,⟨⟨(R u72 Z287 72),Z5281,(R u72 Z287 72),(R u72 Z287 72)⟩,⟨(R u93 Z1592 93),(R Z6024 u59 59),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2616 113),(R Z7100 u44 44),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3868⟩,⟨⟨(R u28 (R u12 Z579 12) 28),(R Z5453 u27 27),(R u28 (R u12 Z579 12) 28),(R u28 (R u12 Z579 12) 28)⟩,⟨(R (R Z1973 u98 98) u104 104),(R Z6272 u52 52),(R (R Z1973 u98 98) u104 104),(R (R Z1973 u98 98) u104 104)⟩,⟨Z2831,(R Z7363 u44 44),Z2831,Z2831⟩,Z4364⟩,⟨⟨Z969,(R (R Z5607 u26 26) u32 32),Z969,Z969⟩,⟨Z2222,Z6584,Z2222,Z2222⟩,⟨(R Z3206 u128 128),(R (R Z7647 u88 88) u98 98),(R Z3206 u128 128),(R Z3206 u128 128)⟩,(R Z4546 u32 32)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5136 u27 27),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1405,(R Z5746 u32 32),Z1405,Z1405⟩,⟨(R Z2433 u103 103),(R Z6893 u104 104),(R Z2433 u103 103),(R Z2433 u103 103)⟩,Z3642⟩,⟨⟨(R u72 Z329 72),(R Z5320 u20 20),(R u72 Z329 72),(R u72 Z329 72)⟩,⟨Z1735,Z6086,Z1735,Z1735⟩,⟨(R u49 Z2682 49),(R Z7148 u104 104),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z4156⟩,⟨⟨Z724,Z5504,Z724,Z724⟩,⟨Z2035,(R Z6412 u98 98),Z2035,Z2035⟩,⟨Z2856,(R Z7493 u104 104),Z2856,Z2856⟩,(R (R Z4427 u26 26) u32 32)⟩,⟨⟨(R Z1039 u92 92),(R Z5646 u26 26),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨(R (R Z2291 u76 76) u124 124),(R (R Z6624 u59 59) u104 104),(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,⟨(R u64 (R u60 Z3275 60) 64),(R (R Z7733 u98 98) u104 104),(R u64 (R u60 Z3275 60) 64),(R u64 (R u60 Z3275 60) 64)⟩,(R Z4590 u103 103)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z5168 u103 103),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u93 Z1489 93),(R Z5837 u103 103),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u113 Z2511 113),(R (R Z6974 u88 88) u104 104),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3691⟩,⟨⟨Z459,(R (R Z5366 u20 20) u32 32),Z459,Z459⟩,⟨Z1819,(R Z6138 u104 104),Z1819,Z1819⟩,⟨Z2768,(R (R Z7251 u52 52) u98 98),Z2768,Z2768⟩,Z4220⟩,⟨⟨(R u80 (R u72 Z818 72) 80),(R Z5533 u32 32),(R u80 (R u72 Z818 72) 80),(R u80 (R u72 Z818 72) 80)⟩,⟨(R u109 Z2116 109),(R (R Z6462 u88 88) u104 104),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2979,(R Z7532 u44 44),Z2979,Z2979⟩,(R (R Z4471 u27 27) u32 32)⟩,⟨⟨Z1120,(R Z5674 u27 27),Z1120,Z1120⟩,⟨(R u109 Z2318 109),(R Z6738 u98 98),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3359,(R (R (R Z7752 u44 44) u59 59) u98 98),Z3359,Z3359⟩,(R Z4635 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4715,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1196 u88 88),(R Z5711 u32 32),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u45 Z2339 45),(R Z6820 u88 88),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3465,(R (R Z7798 u44 44) u104 104),Z3465,Z3465⟩⟩,⟨⟨(R u65 Z233 65),(R Z5253 u27 27),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u93 Z1534 93),Z5996,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨Z2575,(R Z7060 u104 104),Z2575,Z2575⟩,Z3760⟩,⟨⟨Z555,Z5422,Z555,Z555⟩,⟨Z1925,Z6216,Z1925,Z1925⟩,⟨Z2796,(R Z7313 u44 44),Z2796,Z2796⟩,(R Z4312 u20 20)⟩,⟨⟨Z926,(R (R Z5593 u26 26) u27 27),Z926,Z926⟩,⟨(R Z2187 u98 98),(R Z6552 u98 98),(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨(R Z3048 u124 124),(R Z7598 u44 44),(R Z3048 u124 124),(R Z3048 u124 124)⟩,(R (R Z4523 u32 32) u103 103)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5103 u27 27),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u93 Z1293 93),(R (R Z5730 u32 32) u103 103),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u45 Z2393 45),(R Z6854 u59 59),(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3547,(R (R Z7835 u52 52) u59 59),Z3547,Z3547⟩⟩,⟨⟨Z292,(R Z5291 u103 103),Z292,Z292⟩,⟨Z1604,Z6046,Z1604,Z1604⟩,⟨Z2661,(R Z7128 u98 98),Z2661,Z2661⟩,Z3879⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z5457 u32 32),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1983,Z6350,Z1983,Z1983⟩,⟨(R Z2837 u103 103),(R (R Z7371 u52 52) u104 104),(R Z2837 u103 103),(R Z2837 u103 103)⟩,(R Z4378 u32 32)⟩,⟨⟨Z980,(R Z5620 u26 26),Z980,Z980⟩,⟨Z2230,(R Z6594 u59 59),Z2230,Z2230⟩,⟨Z3211,(R Z7655 u88 88),Z3211,Z3211⟩,(R Z4551 u32 32)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z5140 u32 32) u103 103),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z1409 u92 92),(R Z5753 u103 103),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u80 Z2468 80),(R Z6925 u44 44),(R u80 Z2468 80),(R u80 Z2468 80)⟩,Z3651⟩,⟨⟨(R Z352 u103 103),(R (R Z5332 u20 20) u103 103),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1770,Z6102,Z1770,Z1770⟩,⟨(R u113 Z2719 113),(R (R Z7155 u44 44) u58 58),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z4167⟩,⟨⟨(R Z748 u16 16),(R (R Z5513 u26 26) u103 103),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z2042,(R Z6422 u44 44),Z2042,Z2042⟩,⟨(R (R Z2888 u88 88) u128 128),(R Z7503 u88 88),(R (R Z2888 u88 88) u128 128),(R (R Z2888 u88 88) u128 128)⟩,(R (R Z4439 u26 26) u103 103)⟩,⟨⟨(R u93 Z1070 93),(R (R Z5653 u27 27) u32 32),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u45 Z2297 45),(R Z6656 u52 52),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3317,(R (R Z7738 u58 58) u98 98),Z3317,Z3317⟩,Z4600⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5189,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u93 Z1493 93),Z5852,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2515 113),(R (R Z6994 u44 44) u98 98),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3710⟩,⟨⟨Z491,(R (R Z5371 u20 20) u32 32),Z491,Z491⟩,⟨(R (R Z1839 u44 44) u52 52),Z6150,(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨Z2773,(R Z7257 u104 104),Z2773,Z2773⟩,Z4235⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5537 u32 32),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z2136,(R (R Z6472 u52 52) u88 88),Z2136,Z2136⟩,⟨Z2991,(R Z7537 u59 59),Z2991,Z2991⟩,(R Z4487 u27 27)⟩,⟨⟨(R Z1142 u88 88),(R (R Z5681 u27 27) u103 103),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u109 Z2322 109),(R Z6754 u98 98),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3378,(R (R Z7761 u59 59) u98 98),Z3378,Z3378⟩,(R Z4647 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4730,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1200,(R Z5716 u32 32),Z1200,Z1200⟩,⟨(R u109 Z2359 109),(R (R Z6840 u98 98) u104 104),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3491,(R (R Z7803 u52 52) u104 104),Z3491,Z3491⟩⟩,⟨⟨Z256,(R Z5259 u32 32),Z256,Z256⟩,⟨(R u29 Z1567 29),(R Z6004 u44 44),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2602 113),Z7086,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3813⟩,⟨⟨(R Z559 u76 76),(R Z5434 u26 26),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨Z1943,(R Z6228 u59 59),Z1943,Z1943⟩,⟨Z2811,(R (R Z7336 u44 44) u88 88),Z2811,Z2811⟩,(R Z4320 u26 26)⟩,⟨⟨Z933,(R (R Z5598 u26 26) u32 32),Z933,Z933⟩,⟨(R Z2211 u44 44),(R (R Z6564 u59 59) u98 98),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z7608 u104 104),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩,(R Z4531 u32 32)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5116 u26 26) u32 32),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1354 u92 92),(R Z5736 u32 32),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u45 Z2397 45),(R Z6859 u104 104),(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3589,(R (R Z7846 u58 58) u59 59),Z3589,Z3589⟩⟩,⟨⟨Z317,Z5302,Z317,Z317⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6064 u98 98),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2670,(R Z7133 u98 98),Z2670,Z2670⟩,Z4123⟩,⟨⟨Z671,(R Z5462 u32 32),Z671,Z671⟩,⟨Z1996,Z6368,Z1996,Z1996⟩,⟨(R u64 Z2842 64),(R Z7378 u44 44),(R u64 Z2842 64),(R u64 Z2842 64)⟩,Z4388⟩,⟨⟨Z988,(R (R Z5631 u26 26) u103 103),Z988,Z988⟩,⟨Z2237,(R (R Z6606 u52 52) u104 104),Z2237,Z2237⟩,⟨(R Z3260 u128 128),(R (R Z7662 u88 88) u104 104),(R Z3260 u128 128),(R Z3260 u128 128)⟩,Z4556⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z5144 u32 32),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u29 Z1468 29),Z5803,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u49 Z2491 49),(R Z6951 u104 104),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3672⟩,⟨⟨(R u80 (R u72 Z390 72) 80),(R (R Z5350 u20 20) u26 26),(R u80 (R u72 Z390 72) 80),(R u80 (R u72 Z390 72) 80)⟩,⟨Z1791,Z6118,Z1791,Z1791⟩,⟨Z2748,Z7183,Z2748,Z2748⟩,Z4183⟩,⟨⟨Z776,(R Z5520 u26 26),Z776,Z776⟩,⟨(R Z2054 u8 8),Z6430,(R Z2054 u8 8),(R Z2054 u8 8)⟩,⟨(R (R (R Z2892 u88 88) u104 104) u128 128),(R (R Z7509 u58 58) u88 88),(R (R (R Z2892 u88 88) u104 104) u128 128),(R (R (R Z2892 u88 88) u104 104) u128 128)⟩,(R Z4452 u26 26)⟩,⟨⟨(R u93 Z1083 93),(R (R Z5657 u27 27) u32 32),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u45 Z2306 45),(R (R Z6668 u52 52) u59 59),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3325,(R (R Z7743 u98 98) u104 104),Z3325,Z3325⟩,Z4616⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),Z5213,(R (R Z164 u8 8) u20 20),(R (R Z164 u8 8) u20 20)⟩,⟨(R u93 Z1497 93),Z5871,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2519 113),(R Z7006 u58 58),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3719⟩,⟨⟨Z504,(R Z5376 u20 20),Z504,Z504⟩,⟨Z1864,Z6170,Z1864,Z1864⟩,⟨Z2777,(R (R Z7266 u52 52) u104 104),Z2777,Z2777⟩,Z4248⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5542,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R Z2159 u44 44) u58 58),(R (R Z6482 u58 58) u88 88),(R (R Z2159 u44 44) u58 58),(R (R Z2159 u44 44) u58 58)⟩,⟨(R Z2995 u124 124),(R (R Z7543 u58 58) u104 104),(R Z2995 u124 124),(R Z2995 u124 124)⟩,(R Z4499 u27 27)⟩,⟨⟨Z1146,(R Z5692 u27 27),Z1146,Z1146⟩,⟨(R u109 Z2326 109),Z6759,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3385,(R Z7772 u104 104),Z3385,Z3385⟩,Z4667⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5071,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z1225 u8 8) u32 32),(R Z5720 u32 32),(R (R Z1225 u8 8) u32 32),(R (R Z1225 u8 8) u32 32)⟩,⟨(R u109 Z2363 109),(R Z6844 u98 98),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3501,(R Z7808 u104 104),Z3501,Z3501⟩⟩,⟨⟨(R u72 Z276 72),(R Z5263 u32 32),(R u72 Z276 72),(R u72 Z276 72)⟩,⟨(R u93 Z1581 93),Z6012,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2612 113),Z7090,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3830⟩,⟨⟨(R Z563 u76 76),(R (R Z5443 u27 27) u32 32),(R Z563 u76 76),(R Z563 u76 76)⟩,⟨Z1949,(R Z6246 u88 88),Z1949,Z1949⟩,⟨Z2818,(R (R Z7356 u52 52) u98 98),Z2818,Z2818⟩,Z4334⟩,⟨⟨(R Z959 u20 20),(R (R Z5602 u26 26) u32 32),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z2217,(R Z6576 u44 44),Z2217,Z2217⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z7643 u88 88) u98 98),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩,(R Z4536 u32 32)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5126 u26 26),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1358,(R Z5741 u32 32),Z1358,Z1358⟩,⟨(R u109 Z2412 109),(R Z6869 u52 52),(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3633⟩,⟨⟨(R Z323 u8 8),(R Z5313 u20 20),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6074 u44 44),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2677,(R Z7143 u59 59),Z2677,Z2677⟩,(R Z4146 u32 32)⟩,⟨⟨(R Z695 u16 16),Z5477,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z2003,Z6386,Z2003,Z2003⟩,⟨(R u64 Z2849 64),(R Z7390 u59 59),(R u64 Z2849 64),(R u64 Z2849 64)⟩,Z4408⟩,⟨⟨Z1031,(R Z5641 u26 26),Z1031,Z1031⟩,⟨Z2270,(R Z6614 u104 104),Z2270,Z2270⟩,⟨(R u64 Z3267 64),(R (R Z7669 u44 44) u88 88),(R u64 Z3267 64),(R u64 Z3267 64)⟩,Z4576⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5152,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u93 Z1485 93),(R Z5822 u103 103),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u113 Z2507 113),(R Z6957 u59 59),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3684⟩,⟨⟨(R u65 Z434 65),(R (R Z5362 u20 20) u27 27),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1814 u103 103),(R Z6130 u98 98),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2757,(R Z7233 u88 88),Z2757,Z2757⟩,(R Z4210 u32 32)⟩,⟨⟨(R u80 (R u72 Z811 72) 80),(R Z5527 u27 27),(R u80 (R u72 Z811 72) 80),(R u80 (R u72 Z811 72) 80)⟩,⟨(R u45 Z2084 45),(R (R Z6454 u88 88) u98 98),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u113 Z2933 113),(R (R Z7525 u52 52) u98 98),(R u113 Z2933 113),(R u113 Z2933 113)⟩,(R Z4464 u26 26)⟩,⟨⟨Z1107,(R (R Z5662 u27 27) u32 32),Z1107,Z1107⟩,⟨(R u109 Z2314 109),(R Z6690 u58 58),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3351,(R (R (R Z7748 u44 44) u52 52) u98 98),Z3351,Z3351⟩,(R Z4623 u103 103)⟩⟩,⟨⟨⟨(R u72 Z180 72),(R (R Z5236 u26 26) u32 32),(R u72 Z180 72),(R u72 Z180 72)⟩,⟨(R u29 Z1509 29),Z5966,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2529 49),(R (R Z7014 u59 59) u104 104),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3735⟩,⟨⟨(R Z509 u76 76),(R (R Z5382 u20 20) u103 103),(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R Z1869 u104 104),Z6198,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨Z2782,(R (R Z7280 u52 52) u58 58),Z2782,Z2782⟩,(R Z4280 u20 20)⟩,⟨⟨(R (R Z904 u20 20) u26 26),(R Z5560 u103 103),(R (R Z904 u20 20) u26 26),(R (R Z904 u20 20) u26 26)⟩,⟨Z2166,(R Z6536 u98 98),Z2166,Z2166⟩,⟨Z3038,(R (R Z7555 u52 52) u59 59),Z3038,Z3038⟩,(R Z4510 u27 27)⟩,⟨⟨Z1155,(R Z5700 u27 27),Z1155,Z1155⟩,⟨(R u45 Z2331 45),(R Z6772 u44 44),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3452,(R Z7777 u44 44),Z3452,Z3452⟩,Z4679⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4703,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1190,(R Z5708 u32 32),Z1190,Z1190⟩,⟨(R u45 Z2336 45),(R Z6810 u104 104),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3462,(R (R Z7785 u52 52) u59 59),Z3462,Z3462⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z5247 u27 27) u32 32),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u93 Z1531 93),(R Z5990 u98 98),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2553 113),(R Z7029 u59 59),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3756⟩,⟨⟨Z550,(R (R Z5396 u20 20) u103 103),Z550,Z550⟩,⟨(R u109 Z1917 109),(R Z6210 u52 52),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2787,(R Z7310 u98 98),Z2787,Z2787⟩,(R Z4306 u20 20)⟩,⟨⟨Z922,Z5583,Z922,Z922⟩,⟨(R Z2184 u98 98),(R (R Z6546 u52 52) u98 98),(R Z2184 u98 98),(R Z2184 u98 98)⟩,⟨Z3045,(R (R Z7590 u44 44) u98 98),Z3045,Z3045⟩,(R Z4519 u32 32)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z5093,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u93 Z1286 93),(R (R Z5726 u32 32) u103 103),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u45 Z2384 45),(R Z6850 u52 52),(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3543,(R (R (R Z7821 u44 44) u52 52) u59 59),Z3543,Z3543⟩⟩,⟨⟨(R u72 Z288 72),Z5283,(R u72 Z288 72),(R u72 Z288 72)⟩,⟨(R u93 Z1593 93),Z6030,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2617 113),Z7103,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3874⟩,⟨⟨(R (R (R u12 Z587 12) u16 16) u44 44),(R Z5454 u32 32),(R (R (R u12 Z587 12) u16 16) u44 44),(R (R (R u12 Z587 12) u16 16) u44 44)⟩,⟨(R Z1974 u104 104),Z6274,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R Z2834 u103 103),(R Z7364 u52 52),(R Z2834 u103 103),(R Z2834 u103 103)⟩,Z4367⟩,⟨⟨Z970,(R Z5608 u26 26),Z970,Z970⟩,⟨Z2223,Z6586,Z2223,Z2223⟩,⟨(R Z3207 u128 128),(R (R Z7652 u88 88) u104 104),(R Z3207 u128 128),(R Z3207 u128 128)⟩,(R Z4547 u32 32)⟩⟩,⟨⟨⟨(R Z87 u98 98),(R Z5137 u27 27),(R Z87 u98 98),(R Z87 u98 98)⟩,⟨Z1406,(R Z5748 u32 32),Z1406,Z1406⟩,⟨Z2435,(R Z6909 u104 104),Z2435,Z2435⟩,Z3644⟩,⟨⟨(R u72 Z331 72),(R (R Z5328 u20 20) u27 27),(R u72 Z331 72),(R u72 Z331 72)⟩,⟨Z1736,Z6088,Z1736,Z1736⟩,⟨(R u113 Z2708 113),(R (R Z7150 u59 59) u104 104),(R u113 Z2708 113),(R u113 Z2708 113)⟩,(R Z4159 u103 103)⟩,⟨⟨Z741,Z5505,Z741,Z741⟩,⟨Z2036,Z6414,Z2036,Z2036⟩,⟨(R u64 Z2860 64),(R Z7494 u44 44),(R u64 Z2860 64),(R u64 Z2860 64)⟩,(R (R Z4428 u26 26) u32 32)⟩,⟨⟨(R (R Z1040 u88 88) u92 92),(R Z5648 u26 26),(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨(R (R Z2292 u76 76) u124 124),(R (R Z6632 u44 44) u52 52),(R (R Z2292 u76 76) u124 124),(R (R Z2292 u76 76) u124 124)⟩,⟨(R u64 (R u60 Z3276 60) 64),(R (R Z7734 u44 44) u98 98),(R u64 (R u60 Z3276 60) 64),(R u64 (R u60 Z3276 60) 64)⟩,(R Z4592 u103 103)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5179,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u93 Z1490 93),Z5839,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2512 113),(R (R Z6975 u44 44) u88 88),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3696⟩,⟨⟨(R u12 Z460 12),(R (R Z5367 u20 20) u32 32),(R u12 Z460 12),(R u12 Z460 12)⟩,⟨Z1822,(R Z6140 u104 104),Z1822,Z1822⟩,⟨Z2769,(R Z7252 u98 98),Z2769,Z2769⟩,(R Z4223 u103 103)⟩,⟨⟨(R u80 Z819 80),(R (R Z5534 u32 32) u103 103),(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R u109 Z2121 109),(R (R Z6464 u88 88) u104 104),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2982,(R Z7533 u52 52),Z2982,Z2982⟩,(R Z4476 u27 27)⟩,⟨⟨Z1128,(R Z5676 u27 27),Z1128,Z1128⟩,⟨(R u109 Z2319 109),Z6739,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3372,(R (R Z7754 u52 52) u98 98),Z3372,Z3372⟩,(R Z4636 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4716,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1197 u88 88),(R Z5712 u32 32),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u109 Z2356 109),(R (R Z6821 u88 88) u104 104),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3467,(R (R Z7799 u44 44) u104 104),Z3467,Z3467⟩⟩,⟨⟨Z244,(R Z5256 u27 27),Z244,Z244⟩,⟨(R u93 Z1535 93),(R Z5998 u104 104),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2587 49),Z7082,(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3761⟩,⟨⟨Z556,(R Z5423 u103 103),Z556,Z556⟩,⟨Z1936,Z6218,Z1936,Z1936⟩,⟨Z2797,(R Z7314 u52 52),Z2797,Z2797⟩,Z4314⟩,⟨⟨Z927,(R (R Z5594 u26 26) u27 27),Z927,Z927⟩,⟨(R Z2188 u98 98),(R Z6554 u98 98),(R Z2188 u98 98),(R Z2188 u98 98)⟩,⟨(R Z3049 u124 124),(R (R Z7605 u44 44) u104 104),(R Z3049 u124 124),(R Z3049 u124 124)⟩,(R (R Z4524 u32 32) u103 103)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5104 u32 32),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u93 Z1299 93),(R (R Z5731 u32 32) u103 103),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u45 Z2394 45),(R (R Z6856 u44 44) u104 104),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3550,(R (R Z7838 u52 52) u59 59),Z3550,Z3550⟩⟩,⟨⟨Z298,Z5293,Z298,Z298⟩,⟨(R (R (R Z1654 u88 88) u92 92) u128 128),Z6050,(R (R (R Z1654 u88 88) u92 92) u128 128),(R (R (R Z1654 u88 88) u92 92) u128 128)⟩,⟨Z2664,(R (R Z7129 u98 98) u104 104),Z2664,Z2664⟩,Z3880⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z5458 u32 32),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1984,(R Z6354 u88 88),Z1984,Z1984⟩,⟨(R Z2838 u103 103),(R Z7372 u104 104),(R Z2838 u103 103),(R Z2838 u103 103)⟩,(R Z4379 u32 32)⟩,⟨⟨Z981,(R Z5623 u26 26),Z981,Z981⟩,⟨Z2231,(R Z6596 u59 59),Z2231,Z2231⟩,⟨(R Z3237 u59 59),(R (R Z7657 u58 58) u88 88),(R Z3237 u59 59),(R Z3237 u59 59)⟩,(R Z4552 u32 32)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z5141 u32 32),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1410 u92 92),Z5788,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u80 Z2474 80),Z6946,(R u80 Z2474 80),(R u80 Z2474 80)⟩,Z3652⟩,⟨⟨(R u72 Z380 72),(R (R (R Z5341 u20 20) u26 26) u32 32),(R u72 Z380 72),(R u72 Z380 72)⟩,⟨Z1787,Z6106,Z1787,Z1787⟩,⟨(R u113 Z2720 113),(R Z7165 u59 59),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z4171⟩,⟨⟨Z750,(R Z5516 u26 26),Z750,Z750⟩,⟨Z2044,(R Z6424 u44 44),Z2044,Z2044⟩,⟨(R (R Z2889 u88 88) u104 104),(R (R Z7504 u88 88) u104 104),(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩,(R Z4447 u26 26)⟩,⟨⟨(R u93 Z1076 93),(R (R Z5654 u27 27) u32 32),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u45 Z2298 45),(R Z6658 u52 52),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3319,(R (R Z7739 u59 59) u98 98),Z3319,Z3319⟩,Z4607⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5192,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u93 Z1494 93),Z5858,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2516 113),(R Z7001 u104 104),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3715⟩,⟨⟨Z495,(R (R Z5372 u20 20) u32 32),Z495,Z495⟩,⟨Z1852,Z6154,Z1852,Z1852⟩,⟨Z2774,(R Z7258 u44 44),Z2774,Z2774⟩,Z4239⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5538 u32 32),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z2145,(R Z6474 u88 88),Z2145,Z2145⟩,⟨Z2992,(R (R Z7539 u44 44) u104 104),Z2992,Z2992⟩,(R Z4494 u27 27)⟩,⟨⟨(R Z1143 u88 88),(R (R Z5682 u27 27) u103 103),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u109 Z2323 109),Z6755,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3380,(R (R Z7769 u44 44) u104 104),Z3380,Z3380⟩,(R Z4648 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4731,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1205,(R (R Z5717 u32 32) u103 103),Z1205,Z1205⟩,⟨(R u109 Z2360 109),(R (R Z6841 u44 44) u98 98),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3495,(R (R Z7804 u52 52) u104 104),Z3495,Z3495⟩⟩,⟨⟨Z265,(R (R Z5260 u32 32) u103 103),Z265,Z265⟩,⟨(R u29 Z1568 29),(R Z6006 u52 52),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2603 113),(R Z7087 u104 104),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3817⟩,⟨⟨(R Z560 u76 76),(R Z5438 u26 26),(R Z560 u76 76),(R Z560 u76 76)⟩,⟨Z1945,Z6238,Z1945,Z1945⟩,⟨Z2812,(R Z7353 u98 98),Z2812,Z2812⟩,(R Z4326 u32 32)⟩,⟨⟨Z934,(R (R Z5599 u26 26) u32 32),Z934,Z934⟩,⟨(R (R Z2212 u44 44) u59 59),(R Z6570 u104 104),(R (R Z2212 u44 44) u59 59),(R (R Z2212 u44 44) u59 59)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R Z7612 u44 44) u52 52),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩,(R Z4532 u32 32)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5118 u26 26),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1355 u92 92),(R Z5737 u32 32),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u45 Z2398 45),(R (R Z6860 u58 58) u104 104),(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3613⟩,⟨⟨Z320,Z5308,Z320,Z320⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6066,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2673,(R (R Z7135 u59 59) u98 98),Z2673,Z2673⟩,Z4134⟩,⟨⟨(R Z692 u16 16),(R Z5463 u32 32),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1998,(R Z6374 u44 44),Z1998,Z1998⟩,⟨Z2843,(R (R Z7381 u44 44) u59 59),Z2843,Z2843⟩,(R Z4390 u103 103)⟩,⟨⟨Z1018,(R Z5636 u26 26),Z1018,Z1018⟩,⟨Z2238,(R (R Z6608 u52 52) u104 104),Z2238,Z2238⟩,⟨(R Z3261 u128 128),(R (R Z7663 u88 88) u104 104),(R Z3261 u128 128),(R Z3261 u128 128)⟩,(R Z4560 u103 103)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z5146 u32 32),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u29 Z1476 29),Z5807,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u49 Z2494 49),(R Z6952 u44 44),(R u49 Z2494 49),(R u49 Z2494 49)⟩,Z3674⟩,⟨⟨(R (R (R u72 Z402 72) u88 88) u104 104),(R (R (R Z5352 u20 20) u27 27) u32 32),(R (R (R u72 Z402 72) u88 88) u104 104),(R (R (R u72 Z402 72) u88 88) u104 104)⟩,⟨Z1800,Z6120,Z1800,Z1800⟩,⟨Z2749,Z7206,Z2749,Z2749⟩,Z4184⟩,⟨⟨(R u80 (R u72 Z805 72) 80),(R (R Z5521 u27 27) u32 32),(R u80 (R u72 Z805 72) 80),(R u80 (R u72 Z805 72) 80)⟩,⟨(R Z2055 u8 8),Z6434,(R Z2055 u8 8),(R Z2055 u8 8)⟩,⟨(R u113 Z2921 113),(R Z7522 u98 98),(R u113 Z2921 113),(R u113 Z2921 113)⟩,(R Z4455 u26 26)⟩,⟨⟨(R u93 Z1088 93),(R (R Z5658 u27 27) u32 32),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u45 Z2307 45),(R Z6680 u58 58),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3333,(R (R Z7744 u98 98) u104 104),Z3333,Z3333⟩,Z4618⟩⟩,⟨⟨⟨(R u72 Z173 72),Z5221,(R u72 Z173 72),(R u72 Z173 72)⟩,⟨(R u93 Z1499 93),Z5954,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2521 113),(R (R Z7009 u44 44) u104 104),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3721⟩,⟨⟨(R Z506 u76 76),(R Z5377 u20 20),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R (R Z1865 u98 98) u104 104),Z6182,(R (R Z1865 u98 98) u104 104),(R (R Z1865 u98 98) u104 104)⟩,⟨Z2778,(R Z7267 u104 104),Z2778,Z2778⟩,(R Z4258 u20 20)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5543 u103 103),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R Z2160 u44 44) u58 58),(R (R Z6486 u59 59) u88 88),(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,⟨(R Z2996 u124 124),(R (R Z7544 u59 59) u104 104),(R Z2996 u124 124),(R Z2996 u124 124)⟩,(R Z4500 u27 27)⟩,⟨⟨(R Z1147 u88 88),(R Z5696 u27 27),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u109 Z2328 109),(R Z6769 u98 98),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3390,(R (R Z7773 u58 58) u104 104),Z3390,Z3390⟩,Z4668⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z5072,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R (R Z1226 u8 8) u20 20) u32 32),(R Z5721 u32 32),(R (R (R Z1226 u8 8) u20 20) u32 32),(R (R (R Z1226 u8 8) u20 20) u32 32)⟩,⟨(R u109 Z2364 109),(R (R Z6845 u58 58) u98 98),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3505,(R (R Z7809 u58 58) u104 104),Z3505,Z3505⟩⟩,⟨⟨(R u72 Z277 72),(R Z5264 u32 32),(R u72 Z277 72),(R u72 Z277 72)⟩,⟨(R u93 Z1583 93),Z6014,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2613 113),Z7091,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3854⟩,⟨⟨(R u12 Z567 12),(R Z5449 u27 27),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨Z1960,(R Z6248 u88 88),Z1960,Z1960⟩,⟨Z2820,(R Z7357 u98 98),Z2820,Z2820⟩,Z4336⟩,⟨⟨(R (R Z960 u20 20) u27 27),(R (R Z5603 u26 26) u32 32),(R (R Z960 u20 20) u27 27),(R (R Z960 u20 20) u27 27)⟩,⟨Z2218,(R Z6578 u52 52),Z2218,Z2218⟩,⟨(R Z3183 u58 58),(R (R (R Z7644 u88 88) u98 98) u104 104),(R Z3183 u58 58),(R Z3183 u58 58)⟩,(R Z4538 u32 32)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5127 u27 27) u32 32),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1359 u92 92),(R Z5742 u32 32),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u109 Z2420 109),(R (R Z6872 u52 52) u59 59),(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3635⟩,⟨⟨(R Z324 u8 8),(R (R Z5316 u20 20) u32 32),(R Z324 u8 8),(R Z324 u8 8)⟩,⟨Z1723,(R Z6078 u52 52),Z1723,Z1723⟩,⟨(R Z2678 u124 124),(R (R Z7145 u44 44) u104 104),(R Z2678 u124 124),(R Z2678 u124 124)⟩,(R Z4147 u32 32)⟩,⟨⟨Z696,Z5480,Z696,Z696⟩,⟨Z2031,(R Z6402 u88 88),Z2031,Z2031⟩,⟨Z2850,(R Z7489 u88 88),Z2850,Z2850⟩,Z4415⟩,⟨⟨(R (R Z1036 u88 88) u92 92),(R Z5642 u26 26),(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨Z2273,(R Z6616 u104 104),Z2273,Z2273⟩,⟨(R u64 (R u60 Z3269 60) 64),(R (R Z7673 u52 52) u88 88),(R u64 (R u60 Z3269 60) 64),(R u64 (R u60 Z3269 60) 64)⟩,Z4583⟩⟩,⟨⟨⟨(R u65 Z116 65),Z5163,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u93 Z1486 93),(R Z5824 u103 103),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u113 Z2508 113),(R Z6963 u104 104),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3688⟩,⟨⟨(R u65 Z441 65),(R (R Z5363 u20 20) u32 32),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1815,(R Z6132 u98 98),Z1815,Z1815⟩,⟨Z2762,(R Z7248 u98 98),Z2762,Z2762⟩,(R Z4211 u32 32)⟩,⟨⟨(R u80 (R u72 Z812 72) 80),(R Z5530 u27 27),(R u80 (R u72 Z812 72) 80),(R u80 (R u72 Z812 72) 80)⟩,⟨(R u45 Z2089 45),(R (R Z6456 u88 88) u98 98),(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨(R u113 Z2934 113),(R (R Z7528 u58 58) u98 98),(R u113 Z2934 113),(R u113 Z2934 113)⟩,(R Z4467 u26 26)⟩,⟨⟨Z1108,(R Z5667 u27 27),Z1108,Z1108⟩,⟨(R u109 Z2315 109),(R Z6692 u58 58),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3352,(R (R Z7749 u44 44) u98 98),Z3352,Z3352⟩,(R Z4627 u103 103)⟩⟩,⟨⟨⟨(R u72 Z186 72),(R (R Z5239 u26 26) u103 103),(R u72 Z186 72),(R u72 Z186 72)⟩,⟨(R u29 Z1510 29),Z5974,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u49 Z2532 49),(R (R Z7016 u44 44) u52 52),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3737⟩,⟨⟨(R Z511 u76 76),(R Z5386 u20 20),(R Z511 u76 76),(R Z511 u76 76)⟩,⟨(R (R Z1870 u98 98) u104 104),(R Z6202 u104 104),(R (R Z1870 u98 98) u104 104),(R (R Z1870 u98 98) u104 104)⟩,⟨Z2783,(R (R Z7281 u52 52) u59 59),Z2783,Z2783⟩,(R (R Z4284 u20 20) u103 103)⟩,⟨⟨(R Z906 u20 20),(R Z5562 u103 103),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z2172,(R (R Z6538 u98 98) u104 104),Z2172,Z2172⟩,⟨Z3041,(R Z7559 u59 59),Z3041,Z3041⟩,(R Z4512 u27 27)⟩,⟨⟨Z1158,(R Z5701 u27 27),Z1158,Z1158⟩,⟨(R u45 Z2332 45),Z6774,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3454,(R Z7778 u44 44),Z3454,Z3454⟩,Z4680⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4706,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1193,(R (R Z5709 u32 32) u103 103),Z1193,Z1193⟩,⟨(R u45 Z2337 45),(R Z6811 u44 44),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3463,(R Z7789 u59 59),Z3463,Z3463⟩⟩,⟨⟨(R u65 Z227 65),(R Z5249 u27 27),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u93 Z1532 93),(R Z5992 u98 98),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2555 113),Z7039,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3758⟩,⟨⟨Z551,(R Z5419 u27 27),Z551,Z551⟩,⟨(R Z1920 u103 103),(R Z6212 u52 52),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2792,Z7311,Z2792,Z2792⟩,(R Z4308 u20 20)⟩,⟨⟨Z923,Z5586,Z923,Z923⟩,⟨Z2185,(R (R Z6548 u52 52) u98 98),Z2185,Z2185⟩,⟨(R Z3046 u124 124),(R (R Z7595 u59 59) u98 98),(R Z3046 u124 124),(R Z3046 u124 124)⟩,(R Z4520 u32 32)⟩⟩,⟨⟨⟨Z35,Z5096,Z35,Z35⟩,⟨(R u93 Z1287 93),(R (R Z5727 u32 32) u103 103),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u45 Z2385 45),Z6851,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3545,(R (R Z7825 u44 44) u59 59),Z3545,Z3545⟩⟩,⟨⟨(R u72 Z289 72),(R Z5286 u103 103),(R u72 Z289 72),(R u72 Z289 72)⟩,⟨(R u93 Z1594 93),Z6036,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2626,(R (R Z7110 u88 88) u104 104),Z2626,Z2626⟩,Z3875⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z5455 u32 32),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R Z1975 u98 98),Z6278,(R Z1975 u98 98),(R Z1975 u98 98)⟩,⟨Z2835,(R Z7368 u59 59),Z2835,Z2835⟩,Z4368⟩,⟨⟨Z971,(R Z5612 u26 26),Z971,Z971⟩,⟨Z2224,Z6588,Z2224,Z2224⟩,⟨(R Z3208 u128 128),(R (R Z7653 u44 44) u88 88),(R Z3208 u128 128),(R Z3208 u128 128)⟩,(R Z4548 u32 32)⟩⟩,⟨⟨⟨Z88,(R Z5138 u32 32),Z88,Z88⟩,⟨(R Z1407 u92 92),(R Z5749 u32 32),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u64 Z2449 64),(R Z6910 u44 44),(R u64 Z2449 64),(R u64 Z2449 64)⟩,Z3645⟩,⟨⟨(R u72 Z332 72),(R Z5330 u20 20),(R u72 Z332 72),(R u72 Z332 72)⟩,⟨Z1737,(R Z6092 u58 58),Z1737,Z1737⟩,⟨(R u113 Z2713 113),(R (R Z7152 u44 44) u52 52),(R u113 Z2713 113),(R u113 Z2713 113)⟩,(R Z4160 u103 103)⟩,⟨⟨(R Z746 u16 16),Z5508,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z2038,(R Z6418 u104 104),Z2038,Z2038⟩,⟨Z2867,(R Z7495 u52 52),Z2867,Z2867⟩,(R Z4435 u26 26)⟩,⟨⟨(R (R Z1041 u88 88) u92 92),(R Z5649 u26 26),(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨(R (R Z2293 u76 76) u124 124),(R Z6638 u44 44),(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,⟨(R u64 Z3278 64),(R (R Z7735 u52 52) u98 98),(R u64 Z3278 64),(R u64 Z3278 64)⟩,Z4596⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5181,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u93 Z1491 93),Z5848,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u113 Z2513 113),(R (R Z6979 u58 58) u88 88),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3707⟩,⟨⟨Z466,(R (R Z5368 u20 20) u32 32),Z466,Z466⟩,⟨Z1825,(R Z6146 u52 52),Z1825,Z1825⟩,⟨Z2771,(R (R Z7254 u58 58) u98 98),Z2771,Z2771⟩,(R Z4224 u103 103)⟩,⟨⟨(R u80 (R u72 Z823 72) 80),(R Z5535 u32 32),(R u80 (R u72 Z823 72) 80),(R u80 (R u72 Z823 72) 80)⟩,⟨(R u109 Z2122 109),(R (R Z6466 u44 44) u88 88),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2989,Z7534,Z2989,Z2989⟩,(R (R Z4483 u27 27) u103 103)⟩,⟨⟨Z1139,(R Z5678 u27 27),Z1139,Z1139⟩,⟨(R u109 Z2320 109),(R Z6740 u104 104),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3373,(R (R (R Z7756 u52 52) u58 58) u98 98),Z3373,Z3373⟩,(R Z4643 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4719,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1198 u88 88),(R Z5713 u32 32),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u109 Z2357 109),(R (R Z6822 u44 44) u88 88),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3488,(R (R (R Z7800 u44 44) u58 58) u104 104),Z3488,Z3488⟩⟩,⟨⟨Z247,(R Z5257 u27 27),Z247,Z247⟩,⟨(R u93 Z1536 93),(R Z6000 u104 104),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u49 Z2588 49),(R Z7083 u88 88),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3763⟩,⟨⟨Z557,Z5427,Z557,Z557⟩,⟨Z1937,Z6220,Z1937,Z1937⟩,⟨Z2807,(R Z7318 u59 59),Z2807,Z2807⟩,Z4316⟩,⟨⟨Z931,(R (R Z5596 u26 26) u27 27),Z931,Z931⟩,⟨Z2189,(R Z6556 u98 98),Z2189,Z2189⟩,⟨(R Z3050 u124 124),(R (R Z7606 u52 52) u104 104),(R Z3050 u124 124),(R Z3050 u124 124)⟩,(R Z4527 u32 32)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5107 u103 103),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1342,(R Z5733 u32 32),Z1342,Z1342⟩,⟨(R u45 Z2395 45),(R (R Z6857 u52 52) u104 104),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3560,(R (R (R Z7840 u52 52) u58 58) u59 59),Z3560,Z3560⟩⟩,⟨⟨Z300,Z5297,Z300,Z300⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6054 u88 88),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2666,(R (R Z7130 u44 44) u98 98),Z2666,Z2666⟩,Z3881⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z5459 u32 32),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1987,(R Z6362 u98 98),Z1987,Z1987⟩,⟨(R Z2839 u103 103),(R Z7373 u104 104),(R Z2839 u103 103),(R Z2839 u103 103)⟩,(R Z4380 u32 32)⟩,⟨⟨Z985,(R Z5624 u26 26),Z985,Z985⟩,⟨Z2235,(R (R Z6602 u44 44) u104 104),Z2235,Z2235⟩,⟨(R Z3258 u128 128),(R (R (R Z7660 u44 44) u88 88) u104 104),(R Z3258 u128 128),(R Z3258 u128 128)⟩,Z4553⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z5142 u32 32),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1411 u92 92),(R Z5792 u103 103),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R (R Z2482 u104 104) u128 128),(R Z6947 u88 88),(R (R Z2482 u104 104) u128 128),(R (R Z2482 u104 104) u128 128)⟩,Z3656⟩,⟨⟨(R u80 (R u72 Z381 72) 80),(R (R Z5343 u20 20) u26 26),(R u80 (R u72 Z381 72) 80),(R u80 (R u72 Z381 72) 80)⟩,⟨Z1788,Z6108,Z1788,Z1788⟩,⟨Z2731,(R Z7180 u104 104),Z2731,Z2731⟩,Z4175⟩,⟨⟨(R u80 Z755 80),(R Z5517 u26 26),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨Z2047,(R Z6426 u52 52),Z2047,Z2047⟩,⟨(R (R (R Z2890 u88 88) u104 104) u128 128),(R (R Z7505 u44 44) u88 88),(R (R (R Z2890 u88 88) u104 104) u128 128),(R (R (R Z2890 u88 88) u104 104) u128 128)⟩,(R Z4450 u26 26)⟩,⟨⟨(R u93 Z1077 93),(R (R (R Z5655 u27 27) u32 32) u103 103),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u45 Z2299 45),(R Z6660 u52 52),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3320,(R (R (R Z7741 u44 44) u98 98) u104 104),Z3320,Z3320⟩,Z4608⟩⟩,⟨⟨⟨Z139,(R (R Z5197 u20 20) u32 32),Z139,Z139⟩,⟨(R u93 Z1495 93),Z5859,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2517 113),(R Z7002 u44 44),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3716⟩,⟨⟨Z502,(R Z5373 u20 20),Z502,Z502⟩,⟨Z1853,Z6156,Z1853,Z1853⟩,⟨Z2775,(R Z7259 u52 52),Z2775,Z2775⟩,Z4240⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5540 u32 32),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R (R Z2157 u44 44) u58 58),(R Z6478 u88 88),(R (R Z2157 u44 44) u58 58),(R (R Z2157 u44 44) u58 58)⟩,⟨(R Z2993 u124 124),(R (R Z7540 u52 52) u104 104),(R Z2993 u124 124),(R Z2993 u124 124)⟩,(R Z4495 u27 27)⟩,⟨⟨(R Z1144 u88 88),(R (R Z5685 u27 27) u103 103),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u109 Z2324 109),(R Z6756 u104 104),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3382,(R (R Z7770 u52 52) u104 104),Z3382,Z3382⟩,Z4651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4732,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R (R Z1222 u8 8) u20 20) u32 32),(R Z5718 u32 32),(R (R (R Z1222 u8 8) u20 20) u32 32),(R (R (R Z1222 u8 8) u20 20) u32 32)⟩,⟨(R u109 Z2361 109),(R (R Z6842 u52 52) u98 98),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3498,(R (R (R Z7805 u52 52) u58 58) u104 104),Z3498,Z3498⟩⟩,⟨⟨Z267,(R Z5261 u32 32),Z267,Z267⟩,⟨(R u29 Z1569 29),(R Z6008 u52 52),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2604 113),(R Z7088 u44 44),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3818⟩,⟨⟨(R Z561 u76 76),(R Z5441 u26 26),(R Z561 u76 76),(R Z561 u76 76)⟩,⟨Z1946,Z6242,Z1946,Z1946⟩,⟨Z2815,(R (R Z7354 u98 98) u104 104),Z2815,Z2815⟩,(R Z4327 u32 32)⟩,⟨⟨Z936,(R (R (R Z5600 u26 26) u32 32) u103 103),Z936,Z936⟩,⟨(R (R Z2213 u44 44) u59 59),(R Z6572 u104 104),(R (R Z2213 u44 44) u59 59),(R (R Z2213 u44 44) u59 59)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z7614 u44 44),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩,(R Z4534 u32 32)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5122 u26 26),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1356 u92 92),(R Z5738 u32 32),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u109 Z2409 109),(R (R Z6861 u59 59) u104 104),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3620⟩,⟨⟨(R Z321 u8 8),Z5309,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6068,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2675 u124 124),(R Z7137 u104 104),(R Z2675 u124 124),(R Z2675 u124 124)⟩,(R Z4140 u26 26)⟩,⟨⟨(R Z693 u16 16),Z5464,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1999,(R Z6378 u52 52),Z1999,Z1999⟩,⟨Z2844,(R (R Z7385 u52 52) u58 58),Z2844,Z2844⟩,(R Z4392 u103 103)⟩,⟨⟨Z1019,(R Z5638 u26 26),Z1019,Z1019⟩,⟨Z2241,(R Z6610 u104 104),Z2241,Z2241⟩,⟨Z3263,(R (R (R Z7664 u58 58) u88 88) u104 104),Z3263,Z3263⟩,Z4565⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z5147 u32 32),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u29 Z1483 29),Z5816,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u49 Z2495 49),(R Z6953 u52 52),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3675⟩,⟨⟨Z406,(R (R Z5353 u20 20) u27 27),Z406,Z406⟩,⟨(R Z1812 u103 103),(R Z6122 u88 88),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨Z2750,(R Z7207 u104 104),Z2750,Z2750⟩,Z4187⟩,⟨⟨(R u80 Z806 80),(R Z5523 u27 27),(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R Z2056 u8 8),Z6436,(R Z2056 u8 8),(R Z2056 u8 8)⟩,⟨(R u113 Z2927 113),(R (R Z7523 u98 98) u104 104),(R u113 Z2927 113),(R u113 Z2927 113)⟩,(R Z4456 u26 26)⟩,⟨⟨Z1091,(R (R Z5659 u27 27) u32 32),Z1091,Z1091⟩,⟨(R u45 Z2312 45),(R Z6682 u59 59),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3335,(R (R (R Z7745 u58 58) u98 98) u104 104),Z3335,Z3335⟩,Z4619⟩⟩,⟨⟨⟨(R u72 Z174 72),(R Z5227 u103 103),(R u72 Z174 72),(R u72 Z174 72)⟩,⟨Z1500,Z5958,Z1500,Z1500⟩,⟨Z2522,(R (R Z7010 u52 52) u104 104),Z2522,Z2522⟩,Z3724⟩,⟨⟨(R Z507 u76 76),(R Z5380 u20 20),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R (R Z1866 u98 98) u104 104),(R Z6186 u88 88),(R (R Z1866 u98 98) u104 104),(R (R Z1866 u98 98) u104 104)⟩,⟨Z2780,(R Z7274 u44 44),Z2780,Z2780⟩,(R (R Z4270 u20 20) u32 32)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5551 u103 103),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R Z2162 u44 44) u58 58),(R (R Z6488 u59 59) u88 88),(R (R Z2162 u44 44) u58 58),(R (R Z2162 u44 44) u58 58)⟩,⟨(R Z2998 u124 124),(R (R Z7546 u44 44) u52 52),(R Z2998 u124 124),(R Z2998 u124 124)⟩,(R Z4507 u27 27)⟩,⟨⟨Z1148,(R Z5697 u27 27),Z1148,Z1148⟩,⟨Z2329,Z6770,Z2329,Z2329⟩,⟨Z3434,(R (R Z7774 u59 59) u104 104),Z3434,Z3434⟩,Z4671⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z5078 u20 20),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R (R Z1227 u8 8) u20 20) u32 32),(R Z5723 u32 32),(R (R (R Z1227 u8 8) u20 20) u32 32),(R (R (R Z1227 u8 8) u20 20) u32 32)⟩,⟨(R u109 Z2365 109),(R (R Z6846 u59 59) u98 98),(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3506,(R (R Z7810 u59 59) u104 104),Z3506,Z3506⟩⟩,⟨⟨(R u72 Z285 72),(R Z5266 u32 32),(R u72 Z285 72),(R u72 Z285 72)⟩,⟨(R u93 Z1590 93),(R Z6018 u58 58),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2614 113),(R Z7092 u58 58),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3861⟩,⟨⟨(R u28 (R u12 Z568 12) 28),(R Z5450 u27 27),(R u28 (R u12 Z568 12) 28),(R u28 (R u12 Z568 12) 28)⟩,⟨(R (R Z1971 u98 98) u104 104),(R Z6254 u98 98),(R (R Z1971 u98 98) u104 104),(R (R Z1971 u98 98) u104 104)⟩,⟨Z2822,(R (R Z7360 u59 59) u98 98),Z2822,Z2822⟩,Z4355⟩,⟨⟨Z967,(R (R Z5604 u26 26) u32 32),Z967,Z967⟩,⟨Z2219,(R Z6580 u52 52),Z2219,Z2219⟩,⟨Z3202,(R (R (R Z7645 u44 44) u88 88) u98 98),Z3202,Z3202⟩,(R Z4539 u32 32)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5133 u27 27),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1401,(R Z5743 u32 32),Z1401,Z1401⟩,⟨(R u109 Z2421 109),(R Z6876 u59 59),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3639⟩,⟨⟨(R Z325 u8 8),(R Z5318 u20 20),(R Z325 u8 8),(R Z325 u8 8)⟩,⟨Z1727,(R Z6080 u52 52),Z1727,Z1727⟩,⟨(R Z2679 u124 124),(R (R Z7146 u52 52) u104 104),(R Z2679 u124 124),(R Z2679 u124 124)⟩,(R Z4148 u32 32)⟩,⟨⟨(R u80 Z708 80),Z5495,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨Z2032,(R Z6404 u88 88),Z2032,Z2032⟩,⟨(R u64 Z2854 64),(R Z7491 u98 98),(R u64 Z2854 64),(R u64 Z2854 64)⟩,Z4420⟩,⟨⟨(R (R Z1037 u88 88) u92 92),(R Z5643 u26 26),(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨Z2279,(R (R Z6620 u58 58) u104 104),Z2279,Z2279⟩,⟨(R u64 (R u60 Z3270 60) 64),(R (R (R Z7676 u52 52) u59 59) u88 88),(R u64 (R u60 Z3270 60) 64),(R u64 (R u60 Z3270 60) 64)⟩,Z4584⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5164,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u93 Z1487 93),(R Z5826 u103 103),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u113 Z2509 113),(R (R Z6972 u88 88) u98 98),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3689⟩,⟨⟨(R u65 Z447 65),(R (R Z5364 u20 20) u32 32),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1817 u103 103),Z6134,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2763,(R (R Z7249 u98 98) u104 104),Z2763,Z2763⟩,(R Z4212 u32 32)⟩,⟨⟨(R u80 Z813 80),(R Z5531 u27 27),(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u109 Z2110 109),(R Z6458 u88 88),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2942,(R (R Z7529 u59 59) u98 98),Z2942,Z2942⟩,(R Z4468 u26 26)⟩,⟨⟨Z1111,(R Z5668 u27 27),Z1111,Z1111⟩,⟨(R u109 Z2316 109),(R Z6696 u59 59),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3353,(R (R Z7750 u44 44) u98 98),Z3353,Z3353⟩,(R Z4628 u103 103)⟩⟩,⟨⟨⟨(R Z191 u76 76),(R Z5242 u26 26),(R Z191 u76 76),(R Z191 u76 76)⟩,⟨(R u93 Z1527 93),Z5978,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2549 113),(R Z7017 u44 44),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3738⟩,⟨⟨Z512,(R Z5388 u20 20),Z512,Z512⟩,⟨(R u45 Z1873 45),(R Z6204 u104 104),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2784,(R Z7285 u59 59),Z2784,Z2784⟩,(R Z4294 u20 20)⟩,⟨⟨(R (R Z907 u20 20) u26 26),Z5568,(R (R Z907 u20 20) u26 26),(R (R Z907 u20 20) u26 26)⟩,⟨Z2174,(R (R Z6540 u98 98) u104 104),Z2174,Z2174⟩,⟨Z3042,(R (R Z7570 u88 88) u104 104),Z3042,Z3042⟩,(R Z4514 u32 32)⟩,⟨⟨Z1167,(R Z5703 u27 27),Z1167,Z1167⟩,⟨(R u45 Z2333 45),(R Z6777 u59 59),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3455,(R (R Z7779 u44 44) u58 58),Z3455,Z3455⟩,Z4687⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25458 ok25458)

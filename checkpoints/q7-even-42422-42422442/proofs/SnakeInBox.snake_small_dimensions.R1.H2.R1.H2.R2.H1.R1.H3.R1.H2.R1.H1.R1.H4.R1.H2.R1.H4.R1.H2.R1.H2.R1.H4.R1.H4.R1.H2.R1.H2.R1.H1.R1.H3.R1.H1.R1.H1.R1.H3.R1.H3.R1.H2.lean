import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s28115 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 95667175669776) (lf 57349) (lf 57349)) (node (lf 100617059360903) (lf 8855355995265201438784) (lf 100617059360903) (lf 100617059360903)) (node (lf 117661167575174) (lf 7305703363693911605260) (lf 117661167575174) (lf 117661167575174)) (node (lf 140203907735727) (lf 1099008060041363564) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 9740205143287027277830) (lf 94568603549726) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 8781505959233624260750) (lf 85221547442188) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 62127843418185) (lf 90170020102166) (lf 62127843418185) (lf 62127843418185)) (lf 16577880279)) (node (node (lf 26939175854089) (lf 131953475846196) (lf 26939175854089) (lf 26939175854089)) (node (lf 9002857885867424645268) (lf 936839992360697894) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1728715) (lf 130855037943876) (lf 1728715) (lf 1728715)) (lf 3227913)) (node (node (lf 118209782161559) (lf 9371864818334892130348) (lf 118209782161559) (lf 118209782161559)) (node (lf 532541) (lf 7231916385199915925512) (lf 532541) (lf 532541)) (node (lf 7047274535) (lf 8560172052492199690288) (lf 7047274535) (lf 7047274535)) (lf 3547567))) (node (node (node (lf 2483101701) (lf 9371720687753653223440) (lf 2483101701) (lf 2483101701)) (node (lf 26941055131685) (lf 139651399532616) (lf 26941055131685) (lf 26941055131685)) (node (lf 57729796874309) (lf 8707908114877520871436) (lf 57729796874309) (lf 57729796874309)) (lf 62129856913457)) (node (node (lf 1006739467) (lf 8855220868584682405918) (lf 1006739467) (lf 1006739467)) (node (lf 97318524526737) (lf 747682760227078164) (lf 97318524526737) (lf 97318524526737)) (node (lf 123709085524113) (lf 8707655918795945803798) (lf 123709085524113) (lf 123709085524113)) (lf 16510779624)) (node (node (lf 97316510998665) (lf 131954818023496) (lf 97316510998665) (lf 97316510998665)) (node (lf 135802102669479) (lf 101165472677944) (lf 135802102669479) (lf 135802102669479)) (node (lf 15101321375) (lf 129757942218856) (lf 15101321375) (lf 15101321375)) (lf 3326231)) (node (node (lf 31337759285257) (lf 105564793733166) (lf 31337759285257) (lf 31337759285257)) (node (lf 4228309023) (lf 9002902895471056437256) (lf 4228309023) (lf 4228309023)) (node (lf 15503777959) (lf 1062946277673500720) (lf 15503777959) (lf 15503777959)) (lf 3211609))) (node (node (node (lf 13221666949) (lf 9371765723749927010320) (lf 13221666949) (lf 13221666949)) (node (lf 130304007577765) (lf 698136016694919176) (lf 130304007577765) (lf 130304007577765)) (node (lf 114912455598217) (lf 882783600880680974) (lf 114912455598217) (lf 114912455598217)) (lf 132507192107185)) (node (node (lf 95117487743109) (lf 112160789856286) (lf 95117487743109) (lf 95117487743109)) (node (lf 3691421747) (lf 1071941933532561430) (lf 3691421747) (lf 3691421747)) (node (lf 5839151175) (lf 130852890460196) (lf 5839151175) (lf 5839151175)) (lf 70927023792239)) (node (node (lf 12013723795) (lf 7527055302971760164908) (lf 12013723795) (lf 12013723795)) (node (lf 35737953542169) (lf 1071984265065775208) (lf 35737953542169) (lf 35737953542169)) (node (lf 1594336947366314084) (lf 8707655926492527198244) (lf 1594336947366314084) (lf 1594336947366314084)) (lf 3309861)) (node (node (lf 1269899) (lf 9371909855430677545006) (lf 1269899) (lf 1269899)) (node (lf 1581121) (lf 7305550241306580729868) (lf 1581121) (lf 1581121)) (node (lf 1925227) (lf 9002902928456405270596) (lf 1925227) (lf 1925227)) (lf 3342697))) (node (node (node (lf 13355786375) (lf 139647641436176) (lf 13355786375) (lf 13355786375)) (node (lf 34637770711055) (lf 698139315498287116) (lf 34637770711055) (lf 34637770711055)) (node (lf 59928551661581) (lf 7231862348601457147924) (lf 59928551661581) (lf 59928551661581)) (lf 16443662515)) (node (node (lf 96216999387275) (lf 131952938975276) (lf 96216999387275) (lf 96216999387275)) (node (lf 64324987297813) (lf 16510050422) (lf 64324987297813) (lf 64324987297813)) (node (lf 712729) (lf 127555160834096) (lf 712729) (lf 712729)) (lf 1729453182927241280)) (node (node (lf 98966248267908) (lf 7896026213243641315372) (lf 98966248267908) (lf 98966248267908)) (node (lf 417835) (lf 666607520231620616) (lf 417835) (lf 417835)) (node (lf 7852564517) (lf 8707655927592038826022) (lf 7852564517) (lf 7852564517)) (lf 3424565)) (node (node (lf 1315079681447600132) (lf 131953475846196) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 125907840344261) (lf 114358605185036) (lf 125907840344261) (lf 125907840344261)) (node (lf 16175177933) (lf 936857582734803014) (lf 16175177933) (lf 16175177933)) (lf 3416479)))) (node (node (node (node (lf 155659) (lf 112159850332176) (lf 155659) (lf 155659)) (node (lf 126455515504774) (lf 139650862661696) (lf 126455515504774) (lf 126455515504774)) (node (lf 1646665) (lf 7305793435686459179020) (lf 1646665) (lf 1646665)) (lf 9372026984762366017710)) (node (node (lf 110511187370119) (lf 109961766567966) (lf 110511187370119) (lf 110511187370119)) (node (lf 62125695688749) (lf 738675560569667598) (lf 62125695688749) (lf 62125695688749)) (node (lf 53331750363153) (lf 108861718052886) (lf 53331750363153) (lf 53331750363153)) (lf 17114783927)) (node (node (lf 44531361882121) (lf 112162400469046) (lf 44531361882121) (lf 44531361882121)) (node (lf 34638441930791) (lf 1107976778201088038) (lf 34638441930791) (lf 34638441930791)) (node (lf 15101305037) (lf 114362497499206) (lf 15101305037) (lf 15101305037)) (lf 3522827)) (node (node (lf 6715326495144419672198) (lf 8855401020266358947884) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12953559221) (lf 792708309798223880) (lf 12953559221) (lf 12953559221)) (node (lf 7986798663) (lf 882802292578353200) (lf 7986798663) (lf 7986798663)) (lf 3293509))) (node (node (node (lf 4630618117) (lf 7527055287578597376016) (lf 4630618117) (lf 4630618117)) (node (lf 59926672416805) (lf 8855401037858544992332) (lf 59926672416805) (lf 59926672416805)) (node (lf 57729259970569) (lf 90169483231246) (lf 57729259970569) (lf 57729259970569)) (lf 70926084186217)) (node (node (lf 13624270987) (lf 7896017198347805163550) (lf 13624270987) (lf 13624270987)) (node (lf 132503030849681) (lf 891797948303196180) (lf 132503030849681) (lf 132503030849681)) (node (lf 1008921229187940496) (lf 8707745990788493377558) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 16510681272)) (node (node (lf 792713258540826760) (lf 1753174) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 105015642742935) (lf 1071964473856475204) (lf 105015642742935) (lf 105015642742935)) (node (lf 1843297) (lf 130857722298476) (lf 1843297) (lf 1843297)) (lf 3473693)) (node (node (lf 84122774184073) (lf 7527172397661583638574) (lf 84122774184073) (lf 84122774184073)) (node (lf 8523341855) (lf 936823497874341896) (lf 8523341855) (lf 8523341855)) (node (lf 1621357445551800420) (lf 8707746009480191049784) (lf 1621357445551800420) (lf 1621357445551800420)) (lf 3318163))) (node (node (node (lf 1543577607) (lf 9371810759746200797200) (lf 1543577607) (lf 1543577607)) (node (lf 130303739076749) (lf 738675560167014408) (lf 130303739076749) (lf 130303739076749)) (node (lf 936859236700815496) (lf 90169885884436) (lf 936859236700815496) (lf 936859236700815496)) (lf 132507057856721)) (node (node (lf 918813498284261508) (lf 131951999451166) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 12148170899) (lf 11007123492) (lf 12148170899) (lf 12148170899)) (node (lf 65426780905495) (lf 96768163708966) (lf 65426780905495) (lf 65426780905495)) (lf 115457101795695841518534718)) (node (node (lf 3556974613) (lf 9371729710346070769708) (lf 3556974613) (lf 3556974613)) (node (lf 101717107974297) (lf 134150821511284) (lf 101717107974297) (lf 101717107974297)) (node (lf 1925351) (lf 9076626836764408348708) (lf 1925351) (lf 1925351)) (lf 3227943)) (node (node (lf 1302559) (lf 7896026217641687826484) (lf 1302559) (lf 1302559)) (node (lf 11806492703664705601584) (lf 81373255860236) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 1071986469458493610) (lf 936856483223175236) (lf 1071986469458493610) (lf 1071986469458493610)) (lf 3285391))) (node (node (node (lf 11208417415) (lf 109961363914776) (lf 11208417415) (lf 11208417415)) (node (lf 97318524510375) (lf 738675560435449868) (lf 97318524510375) (lf 97318524510375)) (node (lf 130306155323589) (lf 7305658332095684329492) (lf 130306155323589) (lf 130306155323589)) (lf 1675403390463279156)) (node (node (lf 96217938911371) (lf 105564793733166) (lf 96217938911371) (lf 96217938911371)) (node (lf 134702322573461) (lf 792723704772952100) (lf 134702322573461) (lf 134702322573461)) (node (lf 794697) (lf 135251742343216) (lf 794697) (lf 794697)) (lf 3219847)) (node (node (lf 30238650327059) (lf 105564659515436) (lf 30238650327059) (lf 30238650327059)) (node (lf 1548459) (lf 96766150443016) (lf 1548459) (lf 1548459)) (node (lf 15638241477) (lf 882796795020214310) (lf 15638241477) (lf 15638241477)) (lf 3211577)) (node (node (lf 99517413499013) (lf 105565330604086) (lf 99517413499013) (lf 99517413499013)) (node (lf 1026932878649892996) (lf 135249326424076) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 15906676909) (lf 1044943973791891526) (lf 15906676909) (lf 15906676909)) (lf 3473791)))) (node (node (node (node (lf 1204357) (lf 131951059927056) (lf 1204357) (lf 1204357)) (node (lf 3020251147) (lf 9371954901322555981888) (lf 3020251147) (lf 3020251147)) (node (lf 40136939708425) (lf 882782501369053196) (lf 40136939708425) (lf 40136939708425)) (lf 1144045712696983726)) (node (node (lf 110511187435657) (lf 7527046288075924013086) (lf 110511187435657) (lf 110511187435657)) (node (lf 35737416605713) (lf 891797947900542990) (lf 35737416605713) (lf 35737416605713)) (node (lf 12396716473473078722576) (lf 6125057705276382412822) (lf 12396716473473078722576) (lf 12396716473473078722576)) (lf 135805995245751)) (node (node (lf 10035389090457605750792) (lf 139650191573046) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 65424633258007) (lf 936845489918836784) (lf 65424633258007) (lf 65424633258007)) (node (lf 6510338135) (lf 134153707094086) (lf 6510338135) (lf 6510338135)) (lf 3162383)) (node (node (lf 7896026205551489900678) (lf 7084369475098456277038) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 1548469) (lf 7674728314962298044424) (lf 1548469) (lf 1548469)) (node (lf 16577798375) (lf 9002902917461288992816) (lf 16577798375) (lf 16577798375)) (lf 3227975))) (node (node (node (lf 9463472261) (lf 7084360451406527102992) (lf 9463472261) (lf 9463472261)) (node (lf 90671650296583557193433100) (lf 123159664394326) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 7047028745) (lf 108861181181966) (lf 7047028745) (lf 7047028745)) (lf 70926084186161)) (node (node (lf 3020038157) (lf 7896026205547059920926) (lf 3020038157) (lf 3020038157)) (node (lf 132504104607889) (lf 10403102742) (lf 132504104607889) (lf 132504104607889)) (node (lf 16309215443) (lf 91270471270436) (lf 16309215443) (lf 16309215443)) (lf 16443613405)) (node (node (lf 936845489248256136) (lf 123159664394326) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 9076653869361651925142) (lf 936857584546742342) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 123709958095056) (lf 15972958318) (lf 123709958095056) (lf 123709958095056)) (lf 3440927)) (node (node (lf 828746454143238280) (lf 112161863598126) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 17114341567) (lf 1044909888931430408) (lf 17114341567) (lf 17114341567)) (node (lf 1621357445551784008) (lf 8707755016679445807160) (lf 1621357445551784008) (lf 1621357445551784008)) (lf 3514795))) (node (node (node (lf 2617368583) (lf 9371846788543219826704) (lf 2617368583) (lf 2617368583)) (node (lf 8707709976289488486540) (lf 891797947497889800) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1044949476249731208) (lf 108861583835156) (lf 1044949476249731208) (lf 1044949476249731208)) (lf 1085498367919587536)) (node (node (lf 918828891648401540) (lf 9372026940224896368670) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1089971177462849682) (lf 12349300792) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 1108007568553951430) (lf 127554489745446) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 140204243140798)) (node (node (lf 434197) (lf 7527082324569524437036) (lf 434197) (lf 434197)) (node (lf 12416639129) (lf 76974940848136) (lf 12416639129) (lf 12416639129)) (node (lf 1876069) (lf 8781532974780047196196) (lf 1876069) (lf 1876069)) (lf 3375405)) (node (node (lf 122606218043535) (lf 7896071253637961613364) (lf 122606218043535) (lf 122606218043535)) (node (lf 869299194305118384) (lf 6493929530858903093260) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 110016382146554406048989228) (lf 8781713136357328388164) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3482023))) (node (node (node (lf 1122313) (lf 7084324427007554584600) (lf 1122313) (lf 1122313)) (node (lf 131403519221903) (lf 882790748511567884) (lf 131403519221903) (lf 131403519221903)) (node (lf 130305886822541) (lf 7231952420594004721684) (lf 130305886822541) (lf 130305886822541)) (lf 2007269)) (node (node (lf 783705509597364358) (lf 117659421818926) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 134702591025301) (lf 1044925283906158628) (lf 134702591025301) (lf 134702591025301)) (node (lf 1558312547588390986) (lf 114361557975096) (lf 1558312547588390986) (lf 1558312547588390986)) (lf 3293443)) (node (node (lf 87421443301523) (lf 109962706092076) (lf 87421443301523) (lf 87421443301523)) (node (lf 1564827) (lf 127552476479496) (lf 1564827) (lf 1564827)) (node (lf 15906676901) (lf 9003074048749571244070) (lf 15906676901) (lf 15906676901)) (lf 3473723)) (node (node (lf 125355869642884) (lf 117659958689846) (lf 125355869642884) (lf 125355869642884)) (node (lf 1468229559387750471) (lf 8560027917512914272268) (lf 1468229559387750471) (lf 1468229559387750471)) (node (lf 1957999) (lf 9076870049835984470086) (lf 1957999) (lf 1957999)) (lf 3342721)))) (node (node (node (node (lf 80273610948740) (lf 7084324422609508073488) (lf 80273610948740) (lf 80273610948740)) (node (lf 15772000427) (lf 9371864833728054919240) (lf 15772000427) (lf 15772000427)) (node (lf 7047028807) (lf 8560226075896518934540) (lf 7047028807) (lf 7047028807)) (lf 62129856946257)) (node (node (lf 900803497552822404) (lf 9371720695450234617886) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 11216124826914795126800) (lf 1107970730014720014) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 132506252353741) (lf 8707601875600417259542) (lf 132506252353741) (lf 132506252353741)) (lf 16577896681)) (node (node (lf 114908697059469) (lf 112163608428616) (lf 114908697059469) (lf 114908697059469)) (node (lf 101717107957911) (lf 882806692436803640) (lf 101717107957911) (lf 101717107957911)) (node (lf 6376054815) (lf 130855843250256) (lf 6376054815) (lf 6376054815)) (lf 3457297)) (node (node (lf 1677910037) (lf 8855256906177794457646) (lf 1677910037) (lf 1677910037)) (node (lf 4362592303) (lf 882780302345797640) (lf 4362592303) (lf 4362592303)) (node (lf 16040911047) (lf 9076843016143592292400) (lf 16040911047) (lf 16040911047)) (lf 3457357))) (node (node (node (lf 10000375941) (lf 9371756716550672252944) (lf 10000375941) (lf 10000375941)) (node (lf 130304007577771) (lf 9372026971011221946454) (lf 130304007577771) (lf 130304007577771)) (node (lf 128107132035271) (lf 130851414065166) (lf 128107132035271) (lf 128107132035271)) (lf 70926083956785)) (node (node (lf 5167751181) (lf 8855301933377975222302) (lf 5167751181) (lf 5167751181)) (node (lf 8855301943827497320592) (lf 882790749182656534) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 565269) (lf 108862657576996) (lf 565269) (lf 565269)) (lf 16376365244)) (node (node (lf 10109185075051545919507) (lf 139654083887216) (lf 10109185075051545919507) (lf 10109185075051545919507)) (node (lf 1515577) (lf 1107994370387132486) (lf 1515577) (lf 1515577)) (node (lf 15101296848) (lf 7305658340891777351716) (lf 15101296848) (lf 15101296848)) (lf 3178789)) (node (node (lf 101165338640520) (lf 117659421818926) (lf 101165338640520) (lf 101165338640520)) (node (lf 12819226783) (lf 1071931486695702536) (lf 12819226783) (lf 12819226783)) (node (lf 16175145189) (lf 1062950675720011832) (lf 16175145189) (lf 16175145189)) (lf 3211625))) (node (node (node (lf 4765048839) (lf 9371864802941729341456) (lf 4765048839) (lf 4765048839)) (node (lf 26941189316623) (lf 1098963530357309448) (lf 26941189316623) (lf 26941189316623)) (node (lf 1679437) (lf 134150351650836) (lf 1679437) (lf 1679437)) (lf 1085497268139327664)) (node (node (lf 25840603750411) (lf 109962706092076) (lf 25840603750411) (lf 25840603750411)) (node (lf 29140480991253) (lf 15570526312) (lf 29140480991253) (lf 29140480991253)) (node (lf 1108007568553853078) (lf 11141120038) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 70927023743041)) (node (node (lf 83572884127876) (lf 9371756731943835041836) (lf 83572884127876) (lf 83572884127876)) (node (lf 12953526425) (lf 639585922467348488) (lf 12953526425) (lf 12953526425)) (node (lf 7047258149) (lf 891802894763343908) (lf 7047258149) (lf 7047258149)) (lf 3457327)) (node (node (lf 999903581552459918) (lf 7896107282434980642868) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 106115490054320) (lf 96766418878476) (lf 106115490054320) (lf 106115490054320)) (node (lf 15906726093) (lf 9076870048736472842308) (lf 15906726093) (lf 15906726093)) (lf 3342711))) (node (node (node (lf 9739988966106397196292) (lf 7379517368183718068248) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 8781505959783715651750) (lf 1044912087619141644) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 8707854109071898132620) (lf 8560172037099036901396) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 69826975260727)) (node (node (lf 1187857) (lf 105565196386356) (lf 1187857) (lf 1187857)) (node (lf 6936804533563976614036) (lf 1107975678689460260) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1810587) (lf 108864805060676) (lf 1810587) (lf 1810587)) (lf 3514795)) (node (node (lf 100615985504407) (lf 112161729380396) (lf 100615985504407) (lf 100615985504407)) (node (lf 855787295240175770) (lf 7231862342004387381256) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 1892455) (lf 8707691961886615994416) (lf 1892455) (lf 1892455)) (lf 3375425)) (node (node (lf 1324087980348203014) (lf 7896107289032050409536) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 1468229559387742214) (lf 7305658327697637818380) (lf 1468229559387742214) (lf 1468229559387742214)) (node (lf 140203907735787) (lf 8781713156148537688168) (lf 140203907735787) (lf 140203907735787)) (lf 9371630615761105649680))))) (node (node (node (node (node (lf 90117) (lf 98965710602256) (lf 90117) (lf 90117)) (node (lf 127005875364007) (lf 9371864829330008408128) (lf 127005875364007) (lf 127005875364007)) (node (lf 126457260597382) (lf 8560081960708442816524) (lf 126457260597382) (lf 126457260597382)) (lf 140203773485231)) (node (node (lf 9740205143287027277828) (lf 95668115193886) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 1450033) (lf 698139315632504846) (lf 1450033) (lf 1450033)) (node (lf 62128917192781) (lf 91269531746326) (lf 62128917192781) (lf 62128917192781)) (lf 16577880247)) (node (node (lf 44531361898505) (lf 139650057355316) (lf 44531361898505) (lf 44531361898505)) (node (lf 1499191) (lf 1044926383417786406) (lf 1499191) (lf 1499191)) (node (lf 1728667) (lf 134153572876356) (lf 1728667) (lf 1728667)) (lf 3260681)) (node (node (lf 118208171532435) (lf 117659287601196) (lf 118208171532435) (lf 118208171532435)) (node (lf 4094074925) (lf 7305703361494888349704) (lf 4094074925) (lf 4094074925)) (node (lf 7986864231) (lf 8707746005082144538672) (lf 7986864231) (lf 7986864231)) (lf 3178821))) (node (node (node (lf 4630585349) (lf 6641611572038928285712) (lf 4630585349) (lf 4630585349)) (node (lf 26941055131661) (lf 117661435084876) (lf 26941055131661) (lf 26941055131661)) (node (lf 44535120437257) (lf 1062926486464200716) (lf 44535120437257) (lf 44535120437257)) (lf 70926084202577)) (node (node (lf 9814001136676590682123) (lf 9371729702649489375262) (lf 9814001136676590682123) (lf 9814001136676590682123)) (node (lf 132503030849709) (lf 792718756500865044) (lf 132503030849709) (lf 132503030849709)) (node (lf 132505178546321) (lf 9002803823975835500566) (lf 132505178546321) (lf 132505178546321)) (lf 135256306679992)) (node (node (lf 114908697043081) (lf 139651399532616) (lf 114908697043081) (lf 114908697043081)) (node (lf 135802102669463) (lf 891820488761327684) (lf 135802102669463) (lf 135802102669463)) (node (lf 17114587351) (lf 130857453863016) (lf 17114587351) (lf 17114587351)) (lf 3375389)) (node (node (lf 1677893641) (lf 7896071250339426730030) (lf 1677893641) (lf 1677893641)) (node (lf 8523341879) (lf 9076689871766028861448) (lf 8523341879) (lf 8523341879)) (node (lf 9076870068535266164902) (lf 1071953476928258096) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3277145))) (node (node (node (lf 13221798021) (lf 7379562399781945344016) (lf 13221798021) (lf 13221798021)) (node (lf 130304812916909) (lf 698139315229851656) (lf 130304812916909) (lf 130304812916909)) (node (lf 128106595131529) (lf 82473304375316) (lf 128106595131529) (lf 128106595131529)) (lf 132507192074449)) (node (node (lf 112709673787525) (lf 8855355976573503766558) (lf 112709673787525) (lf 112709673787525)) (node (lf 3557187603) (lf 1098963531296833558) (lf 3557187603) (lf 3557187603)) (node (lf 7986667591) (lf 134151425392676) (lf 7986667591) (lf 7986667591)) (lf 115457138711704186634747966)) (node (node (lf 7748434236364146507923) (lf 95669054717996) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1405154423445291032) (lf 1108013062084804712) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 1892581) (lf 792723702961012772) (lf 1892581) (lf 1892581)) (lf 3326245)) (node (node (lf 19059408916) (lf 9371954891426951331886) (lf 19059408916) (lf 19059408916)) (node (lf 70922862534705) (lf 8559928838321111941132) (lf 70922862534705) (lf 70922862534705)) (node (lf 7449976939) (lf 9076689904751377694788) (lf 7449976939) (lf 7449976939)) (lf 3244397))) (node (node (node (lf 10134610055) (lf 9372026932528314974224) (lf 10134610055) (lf 10134610055)) (node (lf 61026049777679) (lf 698140415009931276) (lf 61026049777679) (lf 61026049777679)) (node (lf 12249124497688531337228) (lf 8560027921910960783380) (lf 12249124497688531337228) (lf 12249124497688531337228)) (lf 16577880243)) (node (node (lf 87420906365063) (lf 139649520484396) (lf 87420906365063) (lf 87420906365063)) (node (lf 93091568025198314593337364) (lf 16509788278) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 6510272585) (lf 129754184122416) (lf 6510272585) (lf 6510272585)) (lf 3162371)) (node (node (lf 1237015) (lf 8855256905078282829868) (lf 1237015) (lf 1237015)) (node (lf 11585104751533025017898) (lf 82472499068936) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 6778560549) (lf 8781442903887011250214) (lf 6778560549) (lf 6778560549)) (lf 3408183)) (node (node (lf 1315106070263595045) (lf 139650057355316) (lf 1315106070263595045) (lf 1315106070263595045)) (node (lf 112713432342661) (lf 127552744914956) (lf 112713432342661) (lf 112713432342661)) (node (lf 16175177901) (lf 8707908146763358076998) (lf 16175177901) (lf 16175177901)) (lf 3359103)))) (node (node (node (node (lf 1161938600137375748) (lf 1179664) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 126456052375686) (lf 8855401031261475225664) (lf 126456052375686) (lf 126456052375686)) (node (lf 44535120453701) (lf 8560172032700990390284) (lf 44535120453701) (lf 44535120453701)) (lf 1080995317913796782)) (node (node (lf 84122371432581) (lf 1294366) (lf 84122371432581) (lf 84122371432581)) (node (lf 35737416622097) (lf 747682759824424974) (lf 35737416622097) (lf 35737416622097)) (node (lf 62128917192721) (lf 130851950936086) (lf 62128917192721) (lf 62128917192721)) (lf 16577781975)) (node (node (lf 44533509398541) (lf 1490998) (lf 44533509398541) (lf 44533509398541)) (node (lf 31339772698647) (lf 91269868027942) (lf 31339772698647) (lf 31339772698647)) (node (lf 1843421) (lf 127556637229126) (lf 1843421) (lf 1843421)) (lf 3178765)) (node (node (lf 7895918115861830975622) (lf 9371909854331165917228) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12953559213) (lf 7231952413996934955016) (lf 12953559213) (lf 12953559213)) (node (lf 7986798631) (lf 8560181059691454447664) (lf 7986798631) (lf 7986798631)) (lf 3342661))) (node (node (node (lf 2483200005) (lf 95667175669776) (lf 2483200005) (lf 2483200005)) (node (lf 59926672416781) (lf 9371909871923351961676) (lf 59926672416781) (lf 59926672416781)) (node (lf 7047094345) (lf 91268994875406) (lf 7047094345) (lf 7047094345)) (lf 62129722695761)) (node (node (lf 7453250302387237781643) (lf 8855247890182446678046) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 106114751766673) (lf 936833944576983060) (lf 106114751766673) (lf 106114751766673)) (node (lf 1080978823225868432) (lf 882787998927192086) (lf 1080978823225868432) (lf 1080978823225868432)) (lf 16376463544)) (node (node (lf 936828446616682632) (lf 1835104) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 135801968320663) (lf 1098986071620747332) (lf 135801968320663) (lf 135801968320663)) (node (lf 8657838161) (lf 135255768875116) (lf 8657838161) (lf 8657838161)) (lf 3490077)) (node (node (lf 101715094462613) (lf 109962840309806) (lf 101715094462613) (lf 101715094462613)) (node (lf 12953575607) (lf 8707908112678497615880) (lf 12953575607) (lf 12953575607)) (node (lf 13282160193960349040712) (lf 8781532985775163473976) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3375457))) (node (node (node (lf 2617319431) (lf 7527172381168909221904) (lf 2617319431) (lf 2617319431)) (node (lf 6936768500368374268044) (lf 747682759421771784) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 8560226109437932765320) (lf 96766955749396) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 132507057856689)) (node (node (lf 7527046280383705464964) (lf 139648580960286) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 16308936883) (lf 11006861348) (lf 16308936883) (lf 16308936883)) (node (lf 118211661586583) (lf 107763280150566) (lf 118211661586583) (lf 118211661586583)) (lf 140203773386943)) (node (node (lf 204821) (lf 6715425585324827770924) (lf 204821) (lf 204821)) (node (lf 12416639157) (lf 135250333139062) (lf 12416639157) (lf 12416639157)) (node (lf 1990887) (lf 7305793448880598712356) (lf 1990887) (lf 1990887)) (lf 3260711)) (node (node (lf 1288081174635470870) (lf 9371765743541136310324) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 11806492703664705568816) (lf 6493920523659648335884) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 1941613) (lf 8707908145663846449220) (lf 1941613) (lf 1941613)) (lf 3309935))) (node (node (node (lf 13355901063) (lf 1245208) (lf 13355901063) (lf 13355901063)) (node (lf 105015240155303) (lf 747682759690207244) (lf 105015240155303) (lf 105015240155303)) (node (lf 114912724033677) (lf 8781442893991406600212) (lf 114912724033677) (lf 114912724033677)) (lf 2007283)) (node (node (lf 96217938911367) (lf 109962840309806) (lf 96217938911367) (lf 96217938911367)) (node (lf 103916265447589) (lf 828752501791981604) (lf 103916265447589) (lf 103916265447589)) (node (lf 794649) (lf 11812208688) (lf 794649) (lf 794649)) (lf 3227907)) (node (node (lf 47830836371475) (lf 8855301941074556616748) (lf 47830836371475) (lf 47830836371475)) (node (lf 1548443) (lf 101164197019656) (lf 1548443) (lf 1548443)) (node (lf 15638241445) (lf 8560181054193896308774) (lf 15638241445) (lf 15638241445)) (lf 3277113)) (node (node (lf 125905692565637) (lf 8855301946572114755638) (lf 125905692565637) (lf 125905692565637)) (node (lf 125357748953220) (lf 9396289548) (lf 125357748953220) (lf 125357748953220)) (node (lf 130307497500845) (lf 8781713137456840015942) (lf 130307497500845) (lf 130307497500845)) (lf 3506559)))) (node (node (node (node (lf 1138823) (lf 6420241635954756255760) (lf 1138823) (lf 1138823)) (node (lf 7181017131) (lf 9372026958916594040896) (lf 7181017131) (lf 7181017131)) (node (lf 5436416071) (lf 8560181039900245147660) (lf 5436416071) (lf 5436416071)) (lf 1974385)) (node (node (lf 684626317392527492) (lf 94568603549726) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 62126769446957) (lf 936833944174329870) (lf 62126769446957) (lf 62126769446957)) (node (lf 123709085556937) (lf 6789140491931134230550) (lf 123709085556937) (lf 123709085556937)) (lf 140204310192311)) (node (node (lf 10035389090457605734408) (lf 109964048269376) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 65424633159703) (lf 1044931880975925296) (lf 65424633159703) (lf 65424633159703)) (node (lf 8523620447) (lf 135253218738246) (lf 8523620447) (lf 8523620447)) (lf 3244303)) (node (node (lf 7896026205551422750854) (lf 7527091332868290822190) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1548461) (lf 8560172030501967134728) (lf 1548461) (lf 1548461)) (node (lf 15638257863) (lf 891809491833110576) (lf 15638257863) (lf 15638257863)) (lf 3260743))) (node (node (node (lf 10000343173) (lf 7527082309176361648144) (lf 10000343173) (lf 10000343173)) (node (lf 90673421238059478307651620) (lf 131955757547606) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 114912455614661) (lf 114358739402766) (lf 114912455614661) (lf 114912455614661)) (lf 70926084153425)) (node (node (lf 5167521805) (lf 9371765731446508404766) (lf 5167521805) (lf 5167521805)) (node (lf 864788446912544912) (lf 738675561106538518) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14430134419) (lf 96768029491236) (lf 14430134419) (lf 14430134419)) (lf 16443482301)) (node (node (lf 936845489248239752) (lf 131955757547606) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 9076626847213796245654) (lf 1044943975603830854) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15101313244) (lf 135256305746036) (lf 15101313244) (lf 15101313244)) (lf 3473695)) (node (node (lf 84122707067016) (lf 7896125293534955274286) (lf 84122707067016) (lf 84122707067016)) (node (lf 12819292335) (lf 9003074032256896827400) (lf 12819292335) (lf 12819292335)) (node (lf 16175145191) (lf 891813889879621688) (lf 16175145191) (lf 16175145191)) (lf 3539297))) (node (node (node (lf 4764852231) (lf 112159850332176) (lf 4764852231) (lf 4764852231)) (node (lf 8707709974640019669132) (lf 936833943771676680) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 5167996939) (lf 114359142055956) (lf 5167996939) (lf 5167996939)) (lf 1085498367919587504)) (node (node (lf 1171471) (lf 95669054717996) (lf 1171471) (lf 1171471)) (node (lf 1482805) (lf 13154607172) (lf 1482805) (lf 1482805)) (node (lf 999917328870719638) (lf 129753513033766) (lf 999917328870719638) (lf 999917328870719638)) (lf 140203706269886)) (node (node (lf 99516071190675) (lf 98967589650476) (lf 99516071190675) (lf 99516071190675)) (node (lf 106115288703129) (lf 7231754255613330292744) (lf 106115288703129) (lf 106115288703129)) (node (lf 7315726437) (lf 9076680879959936892964) (lf 7315726437) (lf 7315726437)) (lf 3391789)) (node (node (lf 855771350710796430) (lf 8855301945472603127860) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 106115624304824) (lf 675616918509633548) (lf 106115624304824) (lf 106115624304824)) (node (lf 13429734148749316948012) (lf 9003074065242245660740) (lf 13429734148749316948012) (lf 13429734148749316948012)) (lf 3539315))) (node (node (node (lf 13745036271623) (lf 95667712540696) (lf 13745036271623) (lf 13745036271623)) (node (lf 131404458746023) (lf 891797947766325260) (lf 131404458746023) (lf 131404458746023)) (node (lf 8707854109071898132676) (lf 7305739396888977145876) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 2007221)) (node (node (lf 783713206245908618) (lf 131953073193006) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 103915996881045) (lf 1062939680268189732) (lf 103915996881045) (lf 103915996881045)) (node (lf 1827037) (lf 130854232637496) (lf 1827037) (lf 1827037)) (lf 3326211)) (node (node (lf 100615582834835) (lf 7896107278036934131756) (lf 100615582834835) (lf 100615582834835)) (node (lf 1466539) (lf 130851011411976) (lf 1466539) (lf 1466539)) (node (lf 16443547845) (lf 7231952435987167510576) (lf 16443547845) (lf 16443547845)) (lf 3506491)) (node (node (lf 125356406513796) (lf 131953610063926) (lf 125356406513796) (lf 125356406513796)) (node (lf 1468220762355195910) (lf 8707601870102859120652) (lf 1468220762355195910) (lf 1468220762355195910)) (node (lf 69826572574767) (lf 1071965571556163654) (lf 69826572574767) (lf 69826572574767)) (lf 83572547584016)))) (node (node (node (node (lf 1089541) (lf 7379472327789397770256) (lf 1089541) (lf 1089541)) (node (lf 11745452171) (lf 117661166649416) (lf 11745452171) (lf 11745452171)) (node (lf 4899528713) (lf 8781587004781436207116) (lf 4899528713) (lf 4899528713)) (lf 62129856946225)) (node (node (lf 900803498022609030) (lf 6715398556030482104350) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 11216124835161333678096) (lf 698140415546802196) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 123709085556881) (lf 9076536757075279380502) (lf 123709085556881) (lf 123709085556881)) (lf 16577896633)) (node (node (lf 97316511015049) (lf 1638472) (lf 97316511015049) (lf 97316511015049)) (node (lf 105015777091751) (lf 891813891691561016) (lf 105015777091751) (lf 105015777091751)) (node (lf 8523603999) (lf 134154378182736) (lf 8523603999) (lf 8523603999)) (lf 3490067)) (node (node (lf 31337759301641) (lf 9371765740242601426990) (lf 31337759301641) (lf 31337759301641)) (node (lf 4362592287) (lf 7674737322161552801800) (lf 4362592287) (lf 4362592287)) (node (lf 16040911015) (lf 1044931879163985968) (lf 16040911015) (lf 16040911015)) (lf 3178833))) (node (node (node (lf 11074117765) (lf 7084369458605781860368) (lf 11074117765) (lf 11074117765)) (node (lf 130303739125925) (lf 96767426125872) (lf 130303739125925) (lf 130303739125925)) (node (lf 114912455614601) (lf 135249460641806) (lf 114912455614601) (lf 114912455614601)) (lf 111225898279995991998988336)) (node (node (lf 81000834017446539126980612) (lf 9371810767442782191646) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1080969475564880016) (lf 891797948437413910) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 958485) (lf 114360215797796) (lf 958485) (lf 958485)) (lf 15839494332)) (node (node (lf 10134659219) (lf 6715398563727063498796) (lf 10134659219) (lf 10134659219)) (node (lf 35737953558581) (lf 1044949473161969744) (lf 35737953558581) (lf 35737953558581)) (node (lf 843877) (lf 8707610890496253411364) (lf 843877) (lf 843877)) (lf 3195173)) (node (node (lf 101165338624136) (lf 131953073193006) (lf 101165338624136) (lf 101165338624136)) (node (lf 17114325167) (lf 1098953084459974664) (lf 17114325167) (lf 17114325167)) (node (lf 15638241481) (lf 8560181070686570725444) (lf 15638241481) (lf 15638241481)) (lf 3228009))) (node (node (node (lf 9597689991) (lf 117657408552976) (lf 9597689991) (lf 9597689991)) (node (lf 61026184060967) (lf 1107970729612066824) (lf 61026184060967) (lf 61026184060967)) (node (lf 59928820162629) (lf 135249863294996) (lf 59928820162629) (lf 59928820162629)) (lf 111830139851395719213236274)) (node (node (lf 81604190059559036492267526) (lf 112161729380396) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 33538930286629) (lf 15838961772) (lf 33538930286629) (lf 33538930286629)) (node (lf 9076798001593970114710) (lf 107763951239216) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 70927023611969)) (node (node (lf 98966248267922) (lf 7379517379178834346028) (lf 98966248267922) (lf 98966248267922)) (node (lf 864792845495992472) (lf 81372987424776) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 7315693637) (lf 9076843009546522525732) (lf 7315693637) (lf 7315693637)) (lf 3178801)) (node (node (lf 8191210140077751713934) (lf 112162266251316) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1613893) (lf 101164465455116) (lf 1613893) (lf 1613893)) (node (lf 15906726061) (lf 1071964472044535876) (lf 15906726061) (lf 15906726061)) (lf 3449251))) (node (node (node (lf 79791760533807327459983364) (lf 105563317338136) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 8781442908838841073806) (lf 1071941932861472780) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 8707854109071898083468) (lf 8781532965983954173972) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 69826975031351)) (node (node (lf 9346855575561) (lf 109963242962996) (lf 9346855575561) (lf 9346855575561)) (node (lf 9002857885867424759972) (lf 792724804284579878) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1827027) (lf 114362363281476) (lf 1827027) (lf 1827027)) (lf 3547567)) (node (node (lf 118208171548823) (lf 7896125292435443646508) (lf 118208171548823) (lf 118208171548823)) (node (lf 1548349) (lf 738665114269679624) (lf 1548349) (lf 1548349)) (node (lf 7449944167) (lf 828759097049808944) (lf 7449944167) (lf 7449944167)) (lf 3408193)) (node (node (lf 1324114368627269638) (lf 8855337980866691924032) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 127008023060679) (lf 8707610877302113878028) (lf 127008023060679) (lf 127008023060679)) (node (lf 132507192090799) (lf 1062977063999078504) (lf 132507192090799) (lf 132507192090799)) (lf 86871082516496))))) (node (node (node (node (node (lf 90119) (lf 105562780467216) (lf 90119) (lf 90119)) (node (lf 100067236438150) (lf 117660629778496) (lf 100067236438150) (lf 100067236438150)) (node (lf 1035945575462789254) (lf 8707655913298387664908) (lf 1035945575462789254) (lf 1035945575462789254)) (lf 140203773452463)) (node (node (lf 84122371432583) (lf 100066161770526) (lf 84122371432583) (lf 84122371432583)) (node (lf 35737416622125) (lf 698140415144149006) (lf 35737416622125) (lf 35737416622125)) (node (lf 53331750395921) (lf 96767089967126) (lf 53331750395921) (lf 53331750395921)) (lf 17114783975)) (node (node (lf 44533509398543) (lf 105565330604086) (lf 44533509398543) (lf 44533509398543)) (node (lf 31339772796967) (lf 1071947981182058534) (lf 31339772796967) (lf 31339772796967)) (node (lf 1663131) (lf 135253084520516) (lf 1663131) (lf 1663131)) (lf 3293449)) (node (node (lf 100615985488007) (lf 131952938975276) (lf 100615985488007) (lf 100615985488007)) (node (lf 499765) (lf 8560081958509419560968) (lf 499765) (lf 499765)) (node (lf 7449927751) (lf 8781532981377116962864) (lf 7449927751) (lf 7449927751)) (lf 3195205))) (node (node (node (lf 1409392645) (lf 7084333429808762830864) (lf 1409392645) (lf 1409392645)) (node (lf 59926403964965) (lf 131955086458956) (lf 59926403964965) (lf 59926403964965)) (node (lf 7047028805) (lf 81373390077966) (lf 7047028805) (lf 7047028805)) (lf 70926084202545)) (node (node (lf 9597722763) (lf 7084360459103108497438) (lf 9597722763) (lf 9597722763)) (node (lf 106114751783057) (lf 828747553519894548) (lf 106114751783057) (lf 106114751783057)) (node (lf 132506252353681) (lf 8707691947592964833302) (lf 132506252353681) (lf 132506252353681)) (lf 16510779576)) (node (node (lf 114910844559501) (lf 1671244) (lf 114910844559501) (lf 114910844559501)) (node (lf 100617327796375) (lf 936856485035114564) (lf 100617327796375) (lf 100617327796375)) (node (lf 14967038111) (lf 135255500439656) (lf 14967038111) (lf 14967038111)) (lf 3391773)) (node (node (lf 3825410069) (lf 8855301942174068244526) (lf 3825410069) (lf 3825410069)) (node (lf 4228243487) (lf 891787501600555016) (lf 4228243487) (lf 4228243487)) (node (lf 1908841) (lf 7305793459875714990136) (lf 1908841) (lf 1908841)) (lf 3293529))) (node (node (node (lf 1105927) (lf 105562780467216) (lf 1105927) (lf 1105927)) (node (lf 130304007577741) (lf 698140414741495816) (lf 130304007577741) (lf 130304007577741)) (node (lf 128107132035209) (lf 6051207677487115059220) (lf 128107132035209) (lf 128107132035209)) (lf 132507192074417)) (node (node (lf 112711552868493) (lf 9371864810638310735902) (lf 112711552868493) (lf 112711552868493)) (node (lf 7717953587) (lf 1107970730551590934) (lf 7717953587) (lf 7717953587)) (node (lf 5839052823) (lf 135250937036836) (lf 5839052823) (lf 5839052823)) (lf 115457138711704186634616894)) (node (node (lf 1220629) (lf 7895990184446622285868) (lf 1220629) (lf 1220629)) (node (lf 1405158271937331224) (lf 1108016360619688046) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 1925349) (lf 7231952429390097743908) (lf 1925349) (lf 1925349)) (lf 3162407)) (node (node (lf 19059408908) (lf 9372026949020989390894) (lf 19059408908) (lf 19059408908)) (node (lf 11806208975238779568176) (lf 8707502790911056789516) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 16040960235) (lf 891820486949388356) (lf 16040960235) (lf 16040960235)) (lf 3162479))) (node (node (node (lf 11208351879) (lf 98966247473176) (lf 11208351879) (lf 11208351879)) (node (lf 91277957943850287122169894) (lf 10403020812) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 130305886871749) (lf 9002749779680795328532) (lf 130305886871749) (lf 130305886871749)) (lf 1108019665060905138)) (node (node (lf 96216999387271) (lf 98967723868206) (lf 96216999387271) (lf 96216999387271)) (node (lf 101716973740197) (lf 1269888) (lf 101716973740197) (lf 101716973740197)) (node (lf 6510272537) (lf 130853695766576) (lf 6510272537) (lf 6510272537)) (lf 3187075)) (node (node (lf 47830836387863) (lf 9371765739143089799212) (lf 47830836387863) (lf 47830836387863)) (node (lf 1564861) (lf 7231799291609604079624) (lf 1564861) (lf 1564861)) (node (lf 15906709733) (lf 8707745999584586399782) (lf 15906709733) (lf 15906709733)) (lf 3424567)) (node (node (lf 1315106069726666756) (lf 9371909858729212428340) (lf 1315106069726666756) (lf 1315106069726666756)) (node (lf 125358017413317) (lf 129751768203276) (lf 125358017413317) (lf 125358017413317)) (node (lf 132507057627309) (lf 8781695123058330501190) (lf 132507057627309) (lf 132507057627309)) (lf 3383707)))) (node (node (node (node (lf 1106053) (lf 117657408552976) (lf 1106053) (lf 1106053)) (node (lf 1035927981531652230) (lf 9371909865326282195008) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 4899528773) (lf 8707745985290935238668) (lf 4899528773) (lf 4899528773)) (lf 1144046262788374702)) (node (node (lf 110510650499205) (lf 131951999451166) (lf 110510650499205) (lf 110510650499205)) (node (lf 62126769446959) (lf 792718756098211854) (lf 62126769446959) (lf 62126769446959)) (node (lf 12396644407632368042000) (lf 135249997512726) (lf 12396644407632368042000) (lf 12396644407632368042000)) (lf 16577781943)) (node (node (lf 44533509398537) (lf 117659958689846) (lf 44533509398537) (lf 44533509398537)) (node (lf 65424767508519) (lf 882802294390292528) (lf 65424767508519) (lf 65424767508519)) (node (lf 1810637) (lf 129755660517446) (lf 1810637) (lf 1810637)) (lf 3195149)) (node (node (lf 7896026205551489900690) (lf 9372026947921477763116) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 1581245) (lf 828737106817253384) (lf 1581245) (lf 1581245)) (node (lf 6912794663) (lf 8707755012281399296048) (lf 6912794663) (lf 6912794663)) (lf 3162439))) (node (node (node (lf 4630683653) (lf 8855220860888101011472) (lf 4630683653) (lf 4630683653)) (node (lf 59927477723173) (lf 8855446073854818779212) (lf 59927477723173) (lf 59927477723173)) (node (lf 5436416009) (lf 96766553096206) (lf 5436416009) (lf 5436416009)) (lf 62129722695729)) (node (node (lf 1155085) (lf 9371756724247253647390) (lf 1155085) (lf 1155085)) (node (lf 132504104607917) (lf 1044920335634071572) (lf 132504104607917) (lf 132504104607917)) (node (lf 1080987069898653840) (lf 9003074039953478221846) (lf 1080987069898653840) (lf 1080987069898653840)) (lf 1040507)) (node (node (lf 7674638247921714299016) (lf 1966192) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 7010591510958326464662) (lf 1107993270875504708) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1585337444088922192) (lf 15838740588) (lf 1585337444088922192) (lf 1585337444088922192)) (lf 3359007)) (node (node (lf 101715094462601) (lf 8855337970971087274030) (lf 101715094462601) (lf 101715094462601)) (node (lf 12953575599) (lf 8781695088973470040072) (lf 12953575599) (lf 12953575599)) (node (lf 1621353597059760200) (lf 882806690624864312) (lf 1621353597059760200) (lf 1621353597059760200)) (lf 3408225))) (node (node (node (lf 4764803079) (lf 109960827043856) (lf 4764803079) (lf 4764803079)) (node (lf 8707709976289488486564) (lf 828747552714588168) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1044945627757707400) (lf 101165002326036) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 132507057660081)) (node (node (lf 918828891648401546) (lf 8855401012569777553438) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 12282388627) (lf 11141341222) (lf 12282388627) (lf 12282388627)) (node (lf 122609976533143) (lf 108862791794726) (lf 122609976533143) (lf 122609976533143)) (lf 140204243271902)) (node (node (lf 3556974613) (lf 7084360466799689891884) (lf 3556974613) (lf 3556974613)) (node (lf 106115288719513) (lf 5460866824533992112136) (lf 106115288719513) (lf 106115288719513)) (node (lf 1990891) (lf 8560172045895129923620) (lf 1990891) (lf 1990891)) (lf 3309863)) (node (node (lf 1288081174635470862) (lf 7527136372163099492404) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 11806492703664571351088) (lf 7305577262904345001996) (lf 11806492703664571351088) (lf 11806492703664571351088)) (node (lf 59930564993069) (lf 9076843027138708570180) (lf 59930564993069) (lf 59930564993069)) (lf 3342703))) (node (node (node (lf 13356032135) (lf 117657945423896) (lf 13356032135) (lf 13356032135)) (node (lf 97318524477583) (lf 792718755963994124) (lf 97318524477583) (lf 97318524477583)) (node (lf 130306155323533) (lf 9076590799171296296980) (lf 130306155323533) (lf 130306155323533)) (lf 16443662517)) (node (node (lf 6420178585566483398790) (lf 112161863598126) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 101716973625493) (lf 882795697320525860) (lf 101716973625493) (lf 101716973625493)) (node (lf 598041) (lf 107764488110136) (lf 598041) (lf 598041)) (lf 3260675)) (node (node (lf 47832447049751) (lf 9371810775139363586092) (lf 47832447049751) (lf 47832447049751)) (node (lf 1564851) (lf 107761266884616) (lf 1564851) (lf 1564851)) (node (lf 16443613413) (lf 8707755006783841157158) (lf 16443613413) (lf 16443613413)) (lf 3359035)) (node (node (lf 98967590576260) (lf 109963377180726) (lf 98967590576260) (lf 98967590576260)) (node (lf 125358017388676) (lf 6125057699778824273932) (lf 125358017388676) (lf 125358017388676)) (node (lf 15906480301) (lf 9003074066341757288518) (lf 15906480301) (lf 15906480301)) (lf 3539327)))) (node (node (node (node (lf 1204359) (lf 6641602564839673528336) (lf 1204359) (lf 1204359)) (node (lf 11745468587) (lf 112163608428616) (lf 11745468587) (lf 11745468587)) (node (lf 57729796874311) (lf 8707754992490189996044) (lf 57729796874311) (lf 57729796874311)) (lf 62129856946281)) (node (node (lf 7379382255801213173892) (lf 7895981169550786134046) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 62125695672337) (lf 1044920335231418382) (lf 62125695672337) (lf 62125695672337)) (node (lf 132505178579145) (lf 7231862349700968775702) (lf 132505178579145) (lf 132505178579145)) (lf 135805189939383)) (node (node (lf 79724190736521) (lf 1572928) (lf 79724190736521) (lf 79724190736521)) (node (lf 93696104730989123407855638) (lf 1071953478740197424) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 6510338079) (lf 13288603718) (lf 6510338079) (lf 6510338079)) (lf 3326223)) (node (node (lf 1253401) (lf 100067235512366) (lf 1253401) (lf 1253401)) (node (lf 1564735) (lf 8707745983091911983112) (lf 1564735) (lf 1564735)) (node (lf 15638257831) (lf 8707908134668730171440) (lf 15638257831) (lf 15638257831)) (lf 3293511))) (node (node (node (lf 11074084997) (lf 98965710602256) (lf 11074084997) (lf 11074084997)) (node (lf 90673421238059478307651596) (lf 139652339056726) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 128106595147973) (lf 127552879132686) (lf 128106595147973) (lf 128106595147973)) (lf 70926084153393)) (node (node (lf 42334217707533) (lf 7527136360068471586846) (lf 42334217707533) (lf 42334217707533)) (node (lf 1080969475564880044) (lf 747682760361295894) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 680005) (lf 101166076067876) (lf 680005) (lf 680005)) (lf 16376496348)) (node (node (lf 1204243) (lf 139652339056726) (lf 1204243) (lf 1204243)) (node (lf 9076653869361651826838) (lf 1071965573368102982) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 123709958095056) (lf 16375611508) (lf 123709958095056) (lf 123709958095056)) (lf 3490079)) (node (node (lf 101165338640532) (lf 8855355985369596788782) (lf 101165338640532) (lf 101165338640532)) (node (lf 12819292319) (lf 1062924287440945160) (lf 12819292319) (lf 12819292319)) (node (lf 132506789404873) (lf 936849886153408568) (lf 132506789404873) (lf 132506789404873)) (lf 3162467))) (node (node (node (lf 2617434119) (lf 8265060158517142978576) (lf 2617434119) (lf 2617434119)) (node (lf 8707709976289488437388) (lf 1044920334828765192) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 15772262603) (lf 127553281785876) (lf 15772262603) (lf 15772262603)) (lf 1085498367919390896)) (node (node (lf 25839664226311) (lf 98967589650476) (lf 25839664226311) (lf 25839664226311)) (node (lf 31339638579237) (lf 13288824902) (lf 31339638579237) (lf 31339638579237)) (node (lf 1108007568553951382) (lf 130853024677926) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 1148553160883421374)) (node (node (lf 99516071190661) (lf 7896017206044386557996) (lf 99516071190661) (lf 99516071190661)) (node (lf 12953526453) (lf 9076428662987640897544) (lf 12953526453) (lf 12953526453)) (node (lf 7852597349) (lf 882795695508586532) (lf 7852597349) (lf 7852597349)) (lf 3457325)) (node (node (lf 999886538786652302) (lf 9371810779537410097204) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 106115624304816) (lf 90169349013516) (lf 106115624304816) (lf 106115624304816)) (node (lf 13429734148748914294828) (lf 1062957272789778500) (lf 13429734148748914294828) (lf 13429734148748914294828)) (lf 3277173))) (node (node (node (lf 40133315338247) (lf 9371729699350954491928) (lf 40133315338247) (lf 40133315338247)) (node (lf 131403384938639) (lf 936833944040112140) (lf 131403384938639) (lf 131403384938639)) (node (lf 8117504253868195217548) (lf 8560117993903508357140) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 16443547829)) (node (node (lf 783713206245908614) (lf 139649654702126) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 134702859460757) (lf 1071946881670430756) (lf 134702859460757) (lf 134702859460757)) (node (lf 1810643) (lf 135252279214136) (lf 1810643) (lf 1810643)) (lf 3350935)) (node (node (lf 118207768879251) (lf 8855337969871575646252) (lf 118207768879251) (lf 118207768879251)) (node (lf 1466523) (lf 135249057988616) (lf 1466523) (lf 1466523)) (node (lf 16443547813) (lf 7305739412282139934768) (lf 16443547813) (lf 16443547813)) (lf 3522875)) (node (node (lf 1026919682631049348) (lf 139650191573046) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 1468229558448218118) (lf 8781388846397831544844) (lf 1468229558448218118) (lf 1468229558448218118)) (node (lf 110621361578709332567834670) (lf 1098987169320435782) (lf 110621361578709332567834670) (lf 110621361578709332567834670)) (lf 6641512492847125954576)))) (node (node (node (node (lf 872488965) (lf 94567664025616) (lf 872488965) (lf 872488965)) (node (lf 15772016811) (lf 123158724870216) (lf 15772016811) (lf 15772016811)) (node (lf 57729259986953) (lf 9076734909961325903884) (lf 57729259986953) (lf 57729259986953)) (lf 70926084202601)) (node (node (lf 900803498022609028) (lf 95668115193886) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 11216124835161333661712) (lf 10403086356) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 132505178579089) (lf 738672810851074070) (lf 132505178579089) (lf 132505178579089)) (lf 16577798329)) (node (node (lf 114908697059465) (lf 117661166649416) (lf 114908697059465) (lf 114908697059465)) (node (lf 105015777091735) (lf 936849887965347896) (lf 105015777091735) (lf 105015777091735)) (node (lf 15101321431) (lf 135253889826896) (lf 15101321431) (lf 15101321431)) (lf 3162391)) (node (node (lf 1677910025) (lf 7379562416274619760686) (lf 1677910025) (lf 1677910025)) (node (lf 8523358271) (lf 8560181037701221892104) (lf 8523358271) (lf 8523358271)) (node (lf 16577781959) (lf 8781713125362212110384) (lf 16577781959) (lf 16577781959)) (lf 3211601))) (node (node (node (lf 13221601413) (lf 7527091316375616405520) (lf 13221601413) (lf 13221601413)) (node (lf 103915728511141) (lf 107762542403652) (lf 103915728511141) (lf 103915728511141)) (node (lf 128106595147913) (lf 9530507278) (lf 128106595147913) (lf 128106595147913)) (lf 132507192107241)) (node (node (lf 95117487743115) (lf 7527172388865490616350) (lf 95117487743115) (lf 95117487743115)) (node (lf 1080969475564863632) (lf 936833944711200790) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 7852302357) (lf 127554355527716) (lf 7852302357) (lf 7852302357)) (lf 134156258083004)) (node (node (lf 12013707411) (lf 7084333445201925619756) (lf 12013707411) (lf 12013707411)) (node (lf 31339772813337) (lf 1071971070926241872) (lf 31339772813337) (lf 31339772813337)) (node (lf 876645) (lf 7231916400593078714404) (lf 876645) (lf 876645)) (lf 3227941)) (node (node (lf 1302683) (lf 139649654702126) (lf 1302683) (lf 1302683)) (node (lf 17114325151) (lf 78074720927756) (lf 17114325151) (lf 17114325151)) (node (lf 16175145161) (lf 8707755023276515573828) (lf 16175145161) (lf 16175145161)) (lf 3260777))) (node (node (node (lf 10134560903) (lf 123154966773776) (lf 10134560903) (lf 10134560903)) (node (lf 61026184060943) (lf 85221279006728) (lf 61026184060943) (lf 61026184060943)) (node (lf 44535388872717) (lf 9933160468) (lf 44535388872717) (lf 44535388872717)) (lf 16577896691)) (node (node (lf 9961448974183116652550) (lf 1409068) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 31339638464533) (lf 15973179502) (lf 31339638464533) (lf 31339638464533)) (node (lf 794711) (lf 108863462883376) (lf 794711) (lf 794711)) (lf 70926084087873)) (node (node (lf 810731505810817156) (lf 7527091331768779194412) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 516157) (lf 7231790284410349322248) (lf 516157) (lf 516157)) (node (lf 7315693605) (lf 1062939680603734052) (lf 7315693605) (lf 7315693605)) (lf 3211569)) (node (node (lf 1351717) (lf 117659824472116) (lf 1351717) (lf 1351717)) (node (lf 5167980613) (lf 107761535320076) (lf 5167980613) (lf 5167980613)) (node (lf 130307900154029) (lf 1098986069808808004) (lf 130307900154029) (lf 130307900154029)) (lf 3187075))) (node (node (node (lf 9740205138888510980100) (lf 117657945423896) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 8781505959783715651726) (lf 1098963530625744908) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1712209) (lf 8560181044298291658772) (lf 1712209) (lf 1712209)) (lf 13798700558169410289718)) (node (node (lf 26939175854093) (lf 1474612) (lf 26939175854093) (lf 26939175854093)) (node (lf 9002857885867424759956) (lf 882796796832153638) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1827019) (lf 127556503011396) (lf 1827019) (lf 1827019)) (lf 3178761)) (node (node (lf 100615582834823) (lf 8265060173910305767468) (lf 100615582834823) (lf 100615582834823)) (node (lf 4362575925) (lf 747672313524437000) (lf 4362575925) (lf 4362575925)) (node (lf 7986815079) (lf 7305793455477668479024) (lf 7986815079) (lf 7986815079)) (lf 3506497)) (node (node (lf 1324114369164140550) (lf 112163071557696) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 127008023044231) (lf 747674512547692556) (lf 127008023044231) (lf 127008023044231)) (node (lf 140203907735783) (lf 1071984263253835880) (lf 140203907735783) (lf 140203907735783)) (lf 86871082516496))))) (node (node (node (node (node (lf 155655) (lf 109960827043856) (lf 155655) (lf 155655)) (node (lf 126456052433063) (lf 131954281152576) (lf 126456052433063) (lf 126456052433063)) (node (lf 126458200121478) (lf 792710508821479436) (lf 126458200121478) (lf 126458200121478)) (lf 1144046262788374758)) (node (node (lf 110510650499207) (lf 105563719991326) (lf 110510650499207) (lf 110510650499207)) (node (lf 26941189365777) (lf 10403037198) (lf 26941189365777) (lf 26941189365777)) (node (lf 62128917192777) (lf 101165136543766) (lf 62128917192777) (lf 62128917192777)) (lf 17114783959)) (node (node (lf 26939175837705) (lf 109963377180726) (lf 26939175837705) (lf 26939175837705)) (node (lf 65424767508531) (lf 1098969578946330662) (lf 65424767508531) (lf 65424767508531)) (node (lf 999920077649821850) (lf 13154385988) (lf 999920077649821850) (lf 999920077649821850)) (lf 3326217)) (node (node (lf 118209782210711) (lf 139649520484396) (lf 118209782210711) (lf 118209782210711)) (node (lf 499757) (lf 8781442887394336833544) (lf 499757) (lf 499757)) (node (lf 7449927719) (lf 9002893910262034235440) (lf 7449927719) (lf 7449927719)) (lf 3227973))) (node (node (node (lf 2483134469) (lf 7379481334988652527632) (lf 2483134469) (lf 2483134469)) (node (lf 26941055082509) (lf 139651667968076) (lf 26941055082509) (lf 26941055082509)) (node (lf 4899512329) (lf 82472901722126) (lf 4899512329) (lf 4899512329)) (lf 62129856716849)) (node (node (lf 11476787339) (lf 98966650126366) (lf 11476787339) (lf 11476787339)) (node (lf 132504104607919) (lf 882790749048438804) (lf 132504104607919) (lf 132504104607919)) (node (lf 1080987069898653896) (lf 828744803398647830) (lf 1080987069898653896) (lf 1080987069898653896)) (lf 135256306679992)) (node (node (lf 114910844559497) (lf 131955086458956) (lf 114910844559497) (lf 114910844559497)) (node (lf 135801968418967) (lf 1044942876092203076) (lf 135801968418967) (lf 135801968418967)) (node (lf 17114587295) (lf 15570305128) (lf 17114587295) (lf 17114587295)) (lf 3440925)) (node (node (lf 3825410057) (lf 9371810776238875213870) (lf 3825410057) (lf 3825410057)) (node (lf 8523341871) (lf 8560226073697495678984) (lf 8523341871) (lf 8523341871)) (node (lf 13282160193960349040712) (lf 7674728341350577111096) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3539291))) (node (node (node (lf 1006706695) (lf 8855301925681393827856) (lf 1006706695) (lf 1006706695)) (node (lf 130304812884133) (lf 10402988040) (lf 130304812884133) (lf 130304812884133)) (node (lf 1044949476249747652) (lf 8559964871516177481748) (lf 1044949476249747652) (lf 1044949476249747652)) (lf 132507191877809)) (node (node (lf 774698310208405636) (lf 117658348077086) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 12282405043) (lf 85222218530838) (lf 12282405043) (lf 12282405043)) (node (lf 7986667543) (lf 11006902308) (lf 7986667543) (lf 7986667543)) (lf 115457138711704186097745982)) (node (node (lf 172051) (lf 8855220876281263800364) (lf 172051) (lf 172051)) (node (lf 1405158271937314840) (lf 130852286627950) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 1990885) (lf 8560118002699601379364) (lf 1990885) (lf 1990885)) (lf 3211559)) (node (node (lf 156134677839884) (lf 100067638165556) (lf 156134677839884) (lf 156134677839884)) (node (lf 11806492703664705601592) (lf 5534689831825006821388) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 15906726059) (lf 8707800059272789360708) (lf 15906726059) (lf 15906726059)) (lf 3244399))) (node (node (node (lf 13355835527) (lf 100065759117336) (lf 13355835527) (lf 13355835527)) (node (lf 91277957943850287122169870) (lf 9396248588) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 121510062301381) (lf 9076536755975767752724) (lf 121510062301381) (lf 121510062301381)) (lf 2007157)) (node (node (lf 96217938927759) (lf 100067235512366) (lf 96217938927759) (lf 96217938927759)) (node (lf 99517816152213) (lf 747687708499165220) (lf 99517816152213) (lf 99517816152213)) (node (lf 5839069209) (lf 134152230699056) (lf 5839069209) (lf 5839069209)) (lf 3195139)) (node (node (lf 47832447000599) (lf 7527136367765052981292) (lf 47832447000599) (lf 47832447000599)) (node (lf 1548467) (lf 675614719486377992) (lf 1548467) (lf 1548467)) (node (lf 16443580645) (lf 8781532975879558823974) (lf 16443580645) (lf 16443580645)) (lf 3178809)) (node (node (lf 1315106070263537668) (lf 9371954894725486215220) (lf 1315106070263537668) (lf 1315106070263537668)) (node (lf 112163609419908) (lf 130851279847436) (lf 112163609419908) (lf 112163609419908)) (node (lf 15906676941) (lf 9076843028238220197958) (lf 15906676941) (lf 15906676941)) (lf 3408255)))) (node (node (node (node (lf 1138821) (lf 123154966773776) (lf 1138821) (lf 1138821)) (node (lf 3154485291) (lf 8855446067257749012544) (lf 3154485291) (lf 3154485291)) (node (lf 57729259987013) (lf 8781532961585907662860) (lf 57729259987013) (lf 57729259987013)) (lf 1144046262788341934)) (node (node (lf 110511187370117) (lf 139648580960286) (lf 110511187370117) (lf 110511187370117)) (node (lf 62125695688721) (lf 882790748645785614) (lf 62125695688721) (lf 62125695688721)) (node (lf 12396716465226405969936) (lf 10067378198) (lf 12396716465226405969936) (lf 12396716465226405969936)) (lf 16577650871)) (node (node (lf 10035389090457605750796) (lf 131953610063926) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 65424767508503) (lf 891809493645049904) (lf 65424767508503) (lf 65424767508503)) (node (lf 1826911) (lf 130855172161606) (lf 1826911) (lf 1826911)) (lf 3244301)) (node (node (lf 7896026202252887867526) (lf 98967723868206) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12685058221) (lf 7305793433487435923464) (lf 12685058221) (lf 12685058221)) (node (lf 16040927463) (lf 8781541988576371720240) (lf 16040927463) (lf 16040927463)) (lf 3211591))) (node (node (node (lf 4630814725) (lf 9371729694952907980816) (lf 4630814725) (lf 4630814725)) (node (lf 59926403915789) (lf 9372026965513663807564) (lf 59926403915789) (lf 59926403915789)) (node (lf 57729796874249) (lf 107761669537806) (lf 57729796874249) (lf 57729796874249)) (lf 70926084186193)) (node (node (lf 3020005387) (lf 100066161770526) (lf 3020005387) (lf 3020005387)) (node (lf 132503030833297) (lf 1071941933398343700) (lf 132503030833297) (lf 132503030833297)) (node (lf 712787) (lf 1098960781041369110) (lf 712787) (lf 712787)) (lf 1007731)) (node (node (lf 936845489248256140) (lf 2080894) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 9076653869361651925158) (lf 107762542444612) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 123709958095056) (lf 135255903092846) (lf 123709958095056) (lf 123709958095056)) (lf 3408159)) (node (node (lf 101715094446217) (lf 9371846805035894243374) (lf 101715094446217) (lf 101715094446217)) (node (lf 12953575583) (lf 9076842994153359736840) (lf 12953575583) (lf 12953575583)) (node (lf 1621357445551800392) (lf 7674737348549831868472) (lf 1621357445551800392) (lf 1621357445551800392)) (lf 3490145))) (node (node (node (lf 1543626759) (lf 7896107262643771342864) (lf 1543626759) (lf 1543626759)) (node (lf 8707655931444491223180) (lf 882790748243132424) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1044949476249747592) (lf 107762072190996) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 132506789224625)) (node (node (lf 918828891447050372) (lf 9371909846634584522782) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 16308953267) (lf 11812429872) (lf 16308953267) (lf 16308953267)) (node (lf 135804116066455) (lf 114360350015526) (lf 135804116066455) (lf 135804116066455)) (lf 140204243271870)) (node (node (lf 172037) (lf 7379508371979579588652) (lf 172037) (lf 172037)) (node (lf 12953526455) (lf 5534653800828964536328) (lf 12953526455) (lf 12953526455)) (node (lf 133056612319460) (lf 8707745998485074772004) (lf 133056612319460) (lf 133056612319460)) (lf 3326247)) (node (node (lf 105014031999119) (lf 105565196386356) (lf 105014031999119) (lf 105014031999119)) (node (lf 869299194305118384) (lf 666609719254876172) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 62129722466349) (lf 1044942874280263748) (lf 62129722466349) (lf 62129722466349)) (lf 3375473))) (node (node (node (lf 7305658333200028598407) (lf 139648178307096) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 131403519221927) (lf 828747552983023628) (lf 131403519221927) (lf 131403519221927)) (node (lf 130306960629957) (lf 792714906867990548) (lf 130306960629957) (lf 130306960629957)) (lf 16443662517)) (node (node (lf 711647915559436422) (lf 1425454) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 134702591025317) (lf 891802896575283236) (lf 134702591025317) (lf 134702591025317)) (node (lf 1549291054145536024) (lf 108863999754296) (lf 1549291054145536024) (lf 1549291054145536024)) (lf 3285391)) (node (node (lf 84023517546404981246148614) (lf 7527172396562072010796) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1564843) (lf 108860778528776) (lf 1564843) (lf 1564843)) (node (lf 15906676933) (lf 891803994274971686) (lf 15906676933) (lf 15906676933)) (lf 3391803)) (node (node (lf 125356406571173) (lf 7896107283534492270646) (lf 125356406571173) (lf 125356406571173)) (node (lf 1630279) (lf 7305649320498383061004) (lf 1630279) (lf 1630279)) (node (lf 8855504637150434525356) (lf 1062958372301406278) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 3244417)))) (node (node (node (node (lf 1204363) (lf 6715389541134645952528) (lf 1204363) (lf 1204363)) (node (lf 11611234443) (lf 8855355999663247949896) (lf 11611234443) (lf 11611234443)) (node (lf 44535120453641) (lf 891789700623810572) (lf 44535120453641) (lf 44535120453641)) (lf 70926084202605)) (node (node (lf 900799099506311300) (lf 8855211861385427648542) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 62126769446929) (lf 1071941932995690510) (lf 62126769446929) (lf 62126769446929)) (node (lf 114912724066449) (lf 8560027923010472411158) (lf 114912724066449) (lf 114912724066449)) (lf 9372058511608756486326)) (node (node (lf 97316511015053) (lf 139650862661696) (lf 97316511015053) (lf 97316511015053)) (node (lf 101717107957927) (lf 1107982275759226928) (lf 101717107957927) (lf 101717107957927)) (node (lf 8523604055) (lf 127557308317776) (lf 8523604055) (lf 8523604055)) (lf 3408145)) (node (node (lf 13745439023113) (lf 7896026214343152943150) (lf 13745439023113) (lf 13745439023113)) (node (lf 4362592311) (lf 9002893888271801679880) (lf 4362592311) (lf 4362592311)) (node (lf 16577847527) (lf 8781695110963702595632) (lf 16577847527) (lf 16577847527)) (lf 3342663))) (node (node (node (lf 13221568645) (lf 8855247882485865283600) (lf 13221568645) (lf 13221568645)) (node (lf 97318390292645) (lf 139654083887216) (lf 97318390292645) (lf 97318390292645)) (node (lf 110514274869385) (lf 129751902421006) (lf 110514274869385) (lf 110514274869385)) (lf 62129454063665)) (node (node (lf 3020005381) (lf 105563719991326) (lf 3020005381) (lf 3020005381)) (node (lf 1080961229026328720) (lf 792718756635082774) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 958533) (lf 107763145932836) (lf 958533) (lf 958533)) (lf 16376496316)) (node (node (lf 1543675923) (lf 131956428636256) (lf 1543675923) (lf 1543675923)) (node (lf 9076653868811560468630) (lf 1098987171132375110) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101313232) (lf 16509829238) (lf 15101313232) (lf 15101313232)) (lf 3522847)) (node (node (lf 828746454143238280) (lf 9371864819434403758126) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 17114325175) (lf 9003083039456151584776) (lf 17114325175) (lf 17114325175)) (node (lf 15638257865) (lf 8781713129760258621496) (lf 15638257865) (lf 15638257865)) (lf 3178857))) (node (node (node (lf 4764917767) (lf 8855355968876922372112) (lf 4764917767) (lf 4764917767)) (node (lf 1433647) (lf 1071941932593037320) (lf 1433647) (lf 1433647)) (node (lf 13758980235) (lf 130851816718356) (lf 13758980235) (lf 13758980235)) (lf 1085498367650955440)) (node (node (lf 25840603766799) (lf 105564659515436) (lf 25840603766799) (lf 25840603766799)) (node (lf 31339638579221) (lf 13959913552) (lf 31339638579221) (lf 31339638579221)) (node (lf 1108003719927611542) (lf 135251071254566) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 70927023743073)) (node (node (lf 810731505810817156) (lf 8855247897879028072492) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 12416622745) (lf 78074452492296) (lf 12416622745) (lf 12416622745)) (node (lf 7047258181) (lf 8707755005684329529380) (lf 7047258181) (lf 7047258181)) (lf 3408175)) (node (node (lf 999903581552459926) (lf 7527172400960118521908) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 106115624272048) (lf 91268860657676) (lf 106115624272048) (lf 106115624272048)) (node (lf 16175177963) (lf 9003083072441500418116) (lf 16175177963) (lf 16175177963)) (lf 3252619))) (node (node (node (lf 40133852274697) (lf 8264952076524132401176) (lf 40133852274697) (lf 40133852274697)) (node (lf 7010555477762724118670) (lf 1044920335097200652) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 8707800064226900869260) (lf 7305793440084505690132) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 2023543)) (node (node (lf 783713206178758790) (lf 100067638165556) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 134702322458773) (lf 1098968479434702884) (lf 134702322458773) (lf 134702322458773)) (node (lf 1810635) (lf 12349079608) (lf 1810635) (lf 1810635)) (lf 3482023)) (node (node (lf 87421443301511) (lf 9371846803936382615596) (lf 87421443301511) (lf 87421443301511)) (node (lf 1400987) (lf 9127854088) (lf 1400987) (lf 1400987)) (node (lf 15369543845) (lf 7674674293757002055728) (lf 15369543845) (lf 15369543845)) (lf 3350935)) (node (node (lf 1368103) (lf 109964048269376) (lf 1368103) (lf 1368103)) (node (lf 12027736550504451858438) (lf 6494001588452941152268) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 13503521126143666995246) (lf 1098992666878574672) (lf 13503521126143666995246) (lf 13503521126143666995246)) (lf 7084234350616960499728)))) (node (node (node (node (lf 1409359877) (lf 8855211853688846254096) (lf 1409359877) (lf 1409359877)) (node (lf 1417261) (lf 131954818023496) (lf 1417261) (lf 1417261)) (node (lf 5436416069) (lf 936825696897597452) (lf 5436416069) (lf 5436416069)) (lf 62129856913489)) (node (node (lf 1138699) (lf 7895990176750040891422) (lf 1138699) (lf 1138699)) (node (lf 106114751783085) (lf 738675560972320788) (lf 106114751783085) (lf 106114751783085)) (node (lf 132506252353737) (lf 7231916392896497319958) (lf 132506252353737) (lf 132506252353737)) (lf 16443580601)) (node (node (lf 114910844559503) (lf 123158724870216) (lf 114910844559503) (lf 114910844559503)) (node (lf 101717107859607) (lf 1071957876786708536) (lf 101717107859607) (lf 101717107859607)) (node (lf 17114603743) (lf 13959692368) (lf 17114603743) (lf 17114603743)) (lf 3277079)) (node (node (lf 3825410071) (lf 7527136368864564609070) (lf 3825410071) (lf 3825410071)) (node (lf 4228309039) (lf 8707754990291166740488) (lf 4228309039) (lf 4228309039)) (node (lf 16577781927) (lf 9003074054247129382960) (lf 16577781927) (lf 16577781927)) (lf 3244369))) (node (node (node (lf 11074183301) (lf 100065222246416) (lf 11074183301) (lf 11074183301)) (node (lf 97318390243469) (lf 698134917183275016) (lf 97318390243469) (lf 97318390243469)) (node (lf 128107132035269) (lf 8781532962685419290638) (lf 128107132035269) (lf 128107132035269)) (lf 132507192107217)) (node (node (lf 112709673787531) (lf 109961766567966) (lf 112709673787531) (lf 112709673787531)) (node (lf 1466419) (lf 1044920335768289302) (lf 1466419) (lf 1466419)) (node (lf 1761367) (lf 129753378816036) (lf 1761367) (lf 1761367)) (lf 2089087)) (node (node (lf 14161191059) (lf 7379481350381815316524) (lf 14161191059) (lf 14161191059)) (node (lf 35737953558553) (lf 114359612211280) (lf 35737953558553) (lf 35737953558553)) (node (lf 942183) (lf 7305703376888051138596) (lf 942183) (lf 942183)) (lf 3260709)) (node (node (lf 1269907) (lf 8855401021365870575662) (lf 1269907) (lf 1269907)) (node (lf 9371810785588483047582) (lf 7231763265011608305676) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 1080992019110461640) (lf 8781541999571487998020) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3309929))) (node (node (node (lf 11208302727) (lf 131951059927056) (lf 11208302727) (lf 11208302727)) (node (lf 25841409253391) (lf 698136016963354636) (lf 25841409253391) (lf 25841409253391)) (node (lf 59928820162573) (lf 6789140490831622602772) (lf 59928820162573) (lf 59928820162573)) (lf 16443662547)) (node (node (lf 87420906365067) (lf 117659287601196) (lf 87420906365067) (lf 87420906365067)) (node (lf 64325255864357) (lf 16375832692) (lf 64325255864357) (lf 64325255864357)) (node (lf 712777) (lf 114361021104176) (lf 712777) (lf 712777)) (lf 1729453183866896448)) (node (node (lf 98966046916740) (lf 100067101294636) (lf 98966046916740) (lf 98966046916740)) (node (lf 516139) (lf 8559955857719852957704) (lf 516139) (lf 516139)) (node (lf 7852564549) (lf 1071946879858491428) (lf 7852564549) (lf 7852564549)) (lf 3244337)) (node (node (lf 29140078338053) (lf 123157382692916) (lf 29140078338053) (lf 29140078338053)) (node (lf 11953940561512800755716) (lf 108861046964236) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 16175177957) (lf 8560226107782356140102) (lf 16175177957) (lf 16175177957)) (lf 3219847))) (node (node (node (lf 9740205143286557491204) (lf 123155503644696) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 8781505959783715618958) (lf 1107970729880502284) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 53331750395977) (lf 1098959681529741332) (lf 53331750395977) (lf 53331750395977)) (lf 17114783987)) (node (node (lf 44531361898509) (lf 117659824472116) (lf 44531361898509) (lf 44531361898509)) (node (lf 9002839869819446395028) (lf 891803996086911014) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1826971) (lf 129755526299716) (lf 1826971) (lf 1826971)) (lf 3211529)) (node (node (lf 118207768879239) (lf 8855355984270085161004) (lf 118207768879239) (lf 118207768879239)) (node (lf 4362575917) (lf 6789194527430081380360) (lf 4362575917) (lf 4362575917)) (node (lf 7047274567) (lf 7674728336952530599984) (lf 7047274567) (lf 7047274567)) (lf 3522881)) (node (node (lf 10847144912193109417990) (lf 7896125303430559924288) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 126458200129735) (lf 7231916387398939181068) (lf 126458200129735) (lf 126458200129735)) (node (lf 132507192058031) (lf 1071986462277091436) (lf 132507192058031) (lf 132507192058031)) (lf 94567664025616))))))
set_option maxRecDepth 524288 in
private def p28115 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3b1e05280c89d8b07040644ec3814a03ba760c21700313a7e0268e9e9d7f0c340fe4ebd875a0f3a75dc58d07e93ae602c83f68fab1f243ea4eb7858e0de275ac36b06ee092a759c59b0a9d3ac60fe8eaf8c1e1bf25aac10b021a2d52756c07d0e771cec755c7df0dfd3aa63dd875f8fae1d7a753c5ab1d4b07ec751c60f0f6d3a863ee875a9d3f0fd474ec07d1d371e343ee86fc9d33005400b80ee9d2f122c4054e95806e0faa749c381078d3a4639c8e8f8fba1e32746c4f90a0a11d2745c05d01293a2613b860a9d0f155c21083de9d0b1c3c39e423984720de2741c2dd0ab200ac0f34e758aae10942d6476786861d143ee87669ca704ec0ac4e3982f614940ed40d18a4e0ef436940cd819a003c0684e21876a3882349c5230d261b42673c67f0da1334e29683c90f5e1ec43be41d7837a075a668c3b10a3e1b442cb838d0a161aec641c5c502c130de28f8c2787621b4a612c50d0d75058635c86bb0cba15b42a7415b82b600440b043d9806a0f5e2ba82ef03e502761ec836507ad026e04e800d013521e602083e68dd31bfc373c00b0dd21b9a372c06b0dc91f1633f86d109f619923a1c52d0d8e1bbe70587aa8dcb133c72445f58ad20f92054c56b0b7d01d6310857b0b5d01ce024804b009a011c07c8073020e01d46188c8919ba3334022826d0152081207ac55903c902a607a817910d501d608380f90092012c023804500ea2ac46138c83190a09b42d080f5080e391429283b503ad01d6083810901f2012c0238045015201d466f8c33199e1d0c37240758152041c039807501f2012c02380450bea1d0c3e28cd50b321bbc201843319951f1602285a11cf23914372832b186a30e461d86470afa100c30584330b8a30bc71c8c368e871d0c615827119a91d0e137826d187117d66168cc919ca09d437240a9820e04240258047008a02a466f8c33199e09b4233c5a1041102a6039807501f2012c023804519ce02a42fa84671cf21b9461a45f59cca3342233c5a104da30d421c84671ce902a667380a900e601d407c804b008e01142fa874318561bbc07a8ccb086610040c3817b10f11d0e07c80450b421d0c372ce450b4203d40c384068beb15ec673810700e601d407c804b008e011412b8c250dde394c21984031cde16746698cd70b8618542a985b10f6e1b943e285f50d823362720c31f0415309613685a1008a1d0e3a1840288cf119c1054743886630bc3a18e41097230a42308c25186e3a0601f8e7f848215c40f84ce7820e01d4025804519921684732840319c210cc66d87431c8212e46598461096e312c6718ce7007e15c473ec2f703e539ee1db86ce9cf316541044e77859e0de273ac4391cab164c202476b8f461da22a0c7dd0f6d132e09d818e88cf060443441d18f921daa054c1070092012c0238045060607440548c27190632141368e4483a30c0c083804b009a011c0228c3119ba333413682048153041c084807300ea03e40258047008a39d46678acd185633242a080f501e2074400780a90dde332c21984030802150c26583e908ce141a377c0451cca334407c8e5519aa166420384cf0dde15f466b45419cea012c0228109199e011c6158e6519a2041c664807300ea03e412b827119aa39547298433080639bc2ce8cd30a82335a72ac0451cca33442bd80f90dde101c2a185490b3a335c72a845908c21d0c6698cb10c9a09042f746ef808a39946688557097e133c66b8e5508b211842d686ef19a539d618180451c7939ce02180189ce310d47314e6f88d219342554e6d8f6a16b2735c215049539a63ee87c49ccf2a5c28347b58f461ee233cc57700860fa22a0c5830aa618542e185ad0f6e1b943da87c50a8219e42fa47898f521e223d0c7a10f471f7c39d46ef8f7a193437784ad0f4614a42774e658872398e2c984029cc300fc17b815c8e8715ec2ab80011c8216b405a87c103ca1bd637a874281570704055426b84d609a41bc4e3988c238e272fc7bd1cbb1f243d14e5b8b4209e239bc7cf15191bee39b852d0df61eca725c20b0b2a1684226472d9c961cb272cc5f104f9395e2e286069cab15f471c4e53985e336c1368cca9ca316842014e4f8b3e082a726c13b0311392e3f287aa9c9316742034e478b42101a722c5a104191c3e3eb870e9c870e341ea4e418af638e23e1c7d70f851fbe3eb87ee9c7f1f7c3c24e3d8b42082a71dc7250f591d4e3f087528ec31e243d487408e4f1d843ed87269c7300042ab83df0b5a38de3c287df0f711f3e0de81c101dd18ee3e7863a8fc7150c2a286068f9f1f8c3f287ce9c130d4c7044e35866e38ce1b982809c6308541284e2f86d20a02716c3930bda1af2711c05b012e003c07746f7872e388a087c6f70e32043a715c77b0e4b1f843924e29852e0f22713c2c71c4b08541c783789c470b0418a4e21837a05e40eb4e1f8ae60faa38bc7390c1f1f743a2435d8e2e0d72306c60d0a92183a079c0f3002603d23bfc6fb0efd387637287b50a81386e36387e90eb31f443ac4e198276006270bc1bd03b1385602d80ee9c270734708c7791c1f1f943964e0d8fd61cd63d887349c171f943f14e0987120f3a703c3c90e2f1f8c3f287788df30e641c08285079202c43be81c50df21caa1e6c0b1038a0f2e08787250fc21c5a1aec3cd06ba0f2a702c3810385380e28a839b0395) (ReplayFast.packedGroup 6 0x13146404fd980c210027ebc0611ca93e1e01b8f871fab15a41f541db8a4e076a7c3ccbb1faa01847c34fd5997610047c34fd395de141a71ac3b31c693f46185830d19351bc6378874c9f9f11741ef4fcd87be14ec1fa4fcb8c7a16fa7e4cc2901fe2f527e3ce371f7d3f167518fbe9f8710ac20f8d4c9f0701447c14fc18b0207ea7dfc5570b553dee65d805d08023dec48d4fbd88ba3a1a7d9c6ab0cba1aa27a6c0531e993c967928eba9f2315bc1f44f87997a105465c4f7b882632e27b5c2a90b7d3d3675d858d04b23c927a1c13b1db2063c1da8f158a42385a77dc0dd1df607ea780c26f1deb166c1044ebf883e104c6a54cd18b42101261bc05b08051f860258ef48fbf107478043cd870e0f3233ec5810cf91f762c08f868faf160475f47d38b0a3e423e8c5850bed1f2602c8f148f6300c47d947af80b61f223d4c4191ef51e9e0238f828f4b163c7b5479f80963c9a3ccc0551e991e5602c8f428f03334461b46f786761bda361c6ad0d851b2635686c88d8b1ab436246c78d5a1b1a051c781014504e63d881388eef1ec43d746f38eee1bca38ac7770e291c1e3bb87068de31ea437847738f521e923b8c7a90f291dbe3e887988e331f4438c46ed8fc21bb238dc7d70f3d1c363ef870c8dc71f74371465b8fa6196a278c7a709e10d8e3b983628e131dc41b146ed8ede0d8a09cc71b0271028e38480a280171bb400546eb8dd6002a371c6e300151bc6378800a8de71bcc0054fbb8b320ffa79ec0531e793cae02c8f2a9da715747694ebb80b23aea71cc1bd1c7139060348e40815316540544143837e050a0eac1bd03a9076e0de81da83a706f40e94e4f80d2393a7b8c59d1ee13ca60348f289e8f01947a34693876e1a4a722c06d1c8938b62868e2c9f7311ac1f44fb786e60dbc1974fb582e200627d9c12101253ec629e85f69f5f197434b4f178b023e940fe42e985d20de212ac13b1e2d093e127836904a93dde21b84028f93046c049474b80aa3ddc3a587c89f5b028406e4fab802e031a7d4c0611f4f16642014f3f8afa3e9478247459e320fd22a0c57f0e8a15047714ea58ade3cfa713c3b31c4d1cae39583630f621dca3c6c2d302b91d3e3bb874e8e8b1d143c681fd07ee0c0c25f818e8e4301d412d8ea48cfb096c3108ea6848719f412187209d7f3afc7d2cea30b593e8e00780f09c9f0cac7274fa18dce1e3a190c3211f3f167c10343178416082418b826a9f3b012c2d68f9b9ef23e2a7ccce2b07893e5e09f85069f2b16047a54f938afe0fd27c8cf3d04c63c927c7c57f1e1d3e3607d807c9f17007c0d1807e9f1313141fb4f878c6a16ba7c2c31f1c793e0e2c08f269f03019c2034f7f8aae15ec31085aa9efb041c03e4f7b8aaa3b8a799c59f1e653b5e3838ed70b553de676b87069eef04dc0cc816e9eb306bc7ac4f759d5e01e27b9c5930812100a7b8c06b099e1012004c00901b93dbe2c98f6d80c2100a3a1c5130e853dae32285be8ecf0c343b38ebe8e231f7438847c78fae1f1a750cea105311f9628f85348edb1f943b683629ed33d4c79e4f679ec601ea78ac4c51e293d962b285c50c7a17ba7b1c7070eee1e5c1f94f618a9a182a78ac58d1e2a0c2c7954f5f8b2610f42014f5d8d1e0cca7adc1a901313d6601980989eaf1a3c26b4f159e2a0fda7aac3f51ea7037438987909ea315143054f4f8a0213f42684ea19d421d1238ec7dd0e393d3629d8f4b861607f279fc03d1e7d3cc60268f3100fd3d26178815a9e8f09b473c4f4584ae03c27a1c3131e063cac78acf150f293d062b2803d086a3cfe23883e89e7b16141fa4f3b8cfe153a79cc63d1e5d1f6621a85be84871ddc3ec4239848608e279bc0a5022e03c279ac017019d3afe2c58ebe810717142f74081810200040414f338642082a798c7070eee1e5c75d4f2f8b8a182a265c1ab09953cb631e858f0c153aae392872e8f0b3aac3c24f2b8b1a07f2794c5951c810a6e1e1829a9d63066c1858eb101013c9e12c81fa9e4b1e5478a81fa9e4700e47294f218b12130c1fb4f1f84de39e278ec3bd0a4e075a78dc7bf0b591f063e0874e9e3338fc3c74f1785e2057278ac7a90e993c4e122847101953c462a985ac9e1f1c1c3bb879707e93c362a686109e1716b4784ce8f0f6d3c1e12d81fa89b310dc74a44d789ae13ec26c4e5180da3942782c3130f911f063bb87c10b513c0e2c484c907ed3c06771804d0f7e3bfe03f87058f521c1219ac05d01310cce199836d06693bf601881151d993bee3a487138fae1c4a77cc011001a062277bc00d03153bd60fd8eaf00fd1f262c0805503f91d2e3a5871f8f921c7a779c06708050c06343868903190bfe180836705fd3bc628e85309c7b01b471e4eef82f6149426a4eed89e63bae1db86d0989b00c40498013019506460d381a3189906360c88015031939ee3448e7a9dd334d466382e118b93b9e7738c4d033e310a773c1a50332321a772c49f0a6d1d563e887549dc715fc2d64ee18aee07d2304c5c50c113b7e05280c683b30dac1b2852103b13b761da83b904193b6e1d9832c9db304ec0c54e1b84ce1ab470d4ed78eee1f0276acec90b613b4e013822f03c93b4609d815c9d9f02940784ecd814a032a29cc50907d914de29c84f30a6d1f6e3f6877586c61e043ba47658fb61d92765c57307d93b263db8e8f07e9)) (q (ReplayFast.packedGroup 6 0x107401090658ab23b5a831c01d1d3d4186011807ea0bf15642bd86211ffe404a7c6c01d008e3e3282ec13b05da057282dc04307d5416600e857b0212415e30f8ed79dae01f282ac26d1e6d3c6e3828f1aa0a7069c040505188663ee2827c57b0c3e3b52826c56307be079422c821f1d99412e2b4843f1f7141260218fdaa08f010470f4fb9807a3ee2822c0231d3d409e2b490269e0f161c7835043844e02ea820c56b05da07ca81fc06d1ce140f62c3879ea06b0b7c81a503b80d6398a81cc459206f158c1ef42e58b260b9218dc587003a03ec18d50358ac2079a7e7c5631f9d40c62c29030a067193c21f85bea06300740848e9e88ab11542e4502f8b2616fa3b5c76b068540b62c381faa0570ccc1858906a053161c02581030637098c18bc07d1d5e07ea175c1250c9e0af2172c4391de509ae0348fda83db07b418b854303e607c4172823704d60de418d820483db08f417581eca04f10d41f45025803a03ec811c0471e7a408674d807a9f473e8c04a501f8c6e10542d5501d8e36123a80dc40b1e99406622e8918992b32541ef501780b604540528cb4a02b102c75d5013804e089c0f25011805a403e16e81e69e9701547a5500d8aea07ca792cf250f71402e16383b306613aa614c8ea90b5d402627984d4a00f0e3c718417582ea050a802c05d035a0262801c03500be3f6a800c56b03e13a8e7938ea31ce93ffe3d187b90b553ff62d08f769ff71efc2d7453189f614c27fcc1a901253f9e02e80969fcb131420983f69fb716542b58fd1841608240f98e2703e13f362bb81f28d871f6c3614fc9888a3f1e32785be9f8b00dc22080969f4315dc0f84f95847e07c27c3c137014200947c34f8980ba06b40494f879f423192736ce830ab239b27a1c037012d1bce379879707f13cfe02f80929e4b1e8c0f34f2180c23d7a77ac0370886025a75fc33906660c2c4864e378876025a6adc02f0ab216ac3dc8e3f0f460f7c0f28459043e3bf23c6c02f0f1a079a6a9c5811f8911ee0258f8a88ef11dc27b847a9a8f163402c825b1e4932d62c680590c1e3d140fd4cb184ea166c1064c9184ea3bd2640cfc71f79319602b8f88985319ac2a74447888e30a25fac02908ba2fd2624c7550e112fd6247879d0f3638fc7478fcc9463014c79e825d1ea5286e2cf82088f6308742a7448d84ba20aa223cc9107de286c65883db088e123451884b718c9123664883ef143632c41ed8447091a32ec02f84091f0e3f2478087b11982065479e87930972397462481a91fb613bc2de848b146528c650d848d19220fbc65d805f00a6102465a8bf5146233147278d471fb63204048819f10f928c665a84c31a9a06540cf8fe5146232026a3c53710b928c67a18a30996332c450d8cb7088632f2658cc9119760fbc2468a1b08121694223857f00a60fd474787b718be00dc6588fc9197e330e2388d449963014c2bf83f51d1e1edc7f0857f00a60fd43c8871b1962187c5fa84909963017c6608f01196532466488cb88e973ef422e874a992b38dc2d34c91891a017c723448d985212346584c658d3e330a246ca1b081231947a6848d1965319e6488fbc98cb32c450d8d53091a286c65d8409196616c465e47d788b63a1a3a5cc91091d12366148cb10e96356c65d8a1b00a2102475d87931cba3afc632878f087a319c246808d02422f543eb80a100521b9c09a815898cf3f2401887b1002a01746408fdb17ea13bc0cf8199096e32d4624815d05e2330a246ccbb1436102475d87910e363afc6328d47091a116422e845b17aa32fc626c245189931962048ebb0f2639740ca8c65035232042628c9498cb2fd427784b70972130c632869918cd3afe2218cb69c9314242974d5b94361d2c6a9c43d1971353679084c31d7d1d2e3a58cb09a93142c35a4d4797ea32ea6a2c56f07d9331e2aa85a6992b2fd4277474b8e9632f262fc5530c56169a3a5c74b1436102465d8cb91d763a3c3db85af0c66331a3a5ccb10e9630a2622c0551f292fd62958cc68faf12e4624474b943610dc65d87d70e9601843d88cb7197a014403085811cea1ee43db8e3f0c1e3ef40fd826317ea219e2cc84068e97286c21b8061035a06bc02884091c921d2c6a684b918c51d2e3a5855709723c5c622831318cd1d2e64a8d5318c20c4c263874a8faf286c204843718be01847248d5b0fae0ccc4338d451a92351c2ab8f3e90cf3f440cf88669ab701846ad8f4309cb24ac43584e51251356e7f2886a98bf286c0308e4900a210dc2048c5f1a92356c6a98fe709723f440d48c6698bf10dc2048c5f0fae0ccc18984c71219317e0288437081206a462f830d196e3f9c65e4fc59f0618dc7e245b19f0618dc2d84ff79fe61e0a7fac7b71fe73a3c75d45b18c1e16c27f8c57f07ea155c7854fef877a3fb62938e169fd7155c2d64fe98f6e3b8a7f3c5571e2d3f9662481a519693f8e2aa85ac9f7b00a47de4fe18c6e16ba0b3c16707ed3f7e434891d02ca2222375c6eb01b93f7601b8fc38ad20fa27c3c10519653dee12c8efa9d7f1e4c72e84ee98bf351425c8c5e9937017c04b46eb8e261baa64bc4fd0a61324e02f8f0094373f6465d8f7b1d7e286a648c71b0f0d1f5e64b8c93192a326c648855700a21f5a75fcebf00c239547e145b18f6e16be2d8853b0b5d3dee7ec8f8714373dec50d8fdb9972) (ReplayFast.packedGroup 6 0x2d248378b450f462b1c3dc86350b5d2d2608381c1037e39cc2b78b490e0a1efc2d780750c6e2bd465d8b4b88d2020a5a4c01d037e06f4039807d032a069c0ce804b15d62acc8b68ae6968b156483787b5232d2b1e083801d044e41bc84e905f0e7a1d043d18005009a012c38787050f7202ec2d784590c2617bc56385c516692b0e5678ac322c92b1e56385990b3a2d12568c04d07ed2b0e56187050f7e16bc5a48e74958746845a58ac2958f13fc28181c1080e2b1c58484d5168a29fc84d8f8d15312b1e3728ac723362a02561c023097212dc56891a5020e01cc03e81951586012c5838f4915412b0e56191a594c229f4178815b032a06ac03f804914c52b0e0de810700e601f40ca819d009a4694886815b05e22b0a8d2caa91f0a2a6a8d0cb4b147e29348d0857d0b02296c7998a4aa343155c0df85ad09721ee452187a3096e42c452c8a4905e200fc0af4b4b8aae06fc8d085ad09721ee43df87a30e0a2d2c51f8a43216212dc5248a59007e468e17b815ea343468437f87b9169616bc31a8a5ca34306fc0e087a309722d242d787bf0e0a2d2c51f8a432162292401f80189697008c0d3807322a12d262c0857d0af618d425b8b49169615b432e8b471616467e2e28eb2a33b15bc8ca519b833a01ca8ccc5570ab22c340218ae8a32f15f42d6519588d20fa28c9c04d2323069c03f518f86ee0dc40e081bd0b1e165413c80f6a31b16542df518b8c9216fa8bed17d1da5462640d80b312dd461e024819700f1461605080fd0175460e20485aea30316348ad4ed7809a18b42a9841d0afe3b5a8bfc409085e424c599517d8e821c14039517b883610b45985179878625aa8bbc3df22eb1e1403e5173838206f413a80f68ebb1e8c3ae5171863e3be28b7c1bf037a06540d0819715d62acc8b6c31f031145ae7bc807ca2d34584094516784ba03f414c516586d613e435d5163a2c6097412c8b04a2c7141427f84f90a062a2c12d8e66a2c307040de80f6a2bf2bf412c8a8ea2bb06fc0e08018a2b707040de80f70f9e095c07c8316a2b33abc03e515787360f1a8aacfff01e9454e3d187b90b5145460e081bd010242a407c80ef14bd41d62d0806d20e907be17781eea29f02e40e2514d8bfe100a8a5c5250d1e061c26a513585ee44d28a4c21b04f919d62ef85d70a9d19be33786750a9d451e1da8525030e075a8a2c4510892164c2035143876a05e40e951418a4a05ec0ea513f8a4a05ec0eb4185876a06140e9513da27238ec296513b8a0213f426a5139870e02c40e251378a26145445d40838c7e020a5bfcd73084e2dfa896c37f050a44b289ac57503e944ce1dd91318d0e09fe29186d084f709fc1b7827aa25f15cc350512d841e08d2895c601224944a67db8278a24f147c892c3bb0da51f9628587e4a247142c35d5121813a447e1d682b6a23b00cc04b511b871a0d3288cc38d0d75445e1c4835307a544562f991138752146c3635111893614da887c3b107a50f3e1d682a5079d38261d68e08a21b0c7c0348e4c9cb3034c72c510b86aa0f4a884c0690409441e34486d09c130a947045105841e0a2411a4edb84023b6a881c39d0d8943e61c990f89c93126c72440bd818202f2880c21505420eec13e50ff8be61b1a05ec0bd003143f627e8478a1f70e4c28586b88ecb147c29947318eca1cc287cc50b21c543de032827ca1eb165c0b050f3894a14da878c35907a5432e2b881f2853f0e2c14f90caa1df14dc876c4a5125943ae28590d0a1d3019400c50e786b20272872c4ab0a6d438e2f186ba85db0bb401f81f2a1c30314128463b8c761b1a86fc3ab069e0f3a86ec5211c41433e356867b0582433a86dc3ab069e0f4a866c38d2199430e1dc90c2a1b316741ff50d78292070a86ac3550139434e33986b888c702e423150d18a3a14ca867c7db0d91433615290cb875a0f52864c67b0d891dbe160876c88c70f74863876f08c5431e1c180b9218b05440e350c381ce3c52841c7e321051dbe3b78728a183058c33b8330a17f15ac0f750bd930a02e451250bb87560d3c1c683d2a173003410450b780d610021a6c3ab069a0f4a85ac7190e6542ce025841b0b1a01fc74d83f6a163158c8094ed983523b62857c56b215b00d40f84fd7887a3f5a855d03505be1daa854c047020201e2853c1a120221cec0404e1980c63862852c58d03f5428e80981071d594286382808099630194658509f8ab2008437f86fd0f46183c07a81e71f820e0c1078708a13b00840838ead20dd426e6588275030e03da039c07f00e60202384c58100963f040fe82c1073e099c3ac8708a13316042ac86370b55425e07c8e9ea12b147c368509380ce3e9a848c58f0ad6421a847c133101132460328c90a11b16042d6508b8b0239d2844c0a103f2036c0b486e68ea315640108581008e1bfc37e87a30c1e03d40f387a71f8207f4160838304be09843b6875104693d862a58f60a10f190c2df5085885e16ba0f0c2dd03c1420e2c785be8fb315a43ec505b8aee416a840c56105c201e483fc73b03cd410601f90408f1b158c3c6507d8a4a385a83dc66105a141e61e18346a0ef00e40af50758aee010c7e842f3807e0bcc7684e7d807e15d473e5073807a0f9a838c1011d3d13362668406a0df1564809506d8aee010c1f65069a0d20202835c07d20d31c147fd50678afe))) (q (q (ReplayFast.packedGroup 6 0x283a49fce630a0a02a427c8e7108ea2b3c51f8a5314ae293c313845d0b7a29341b5837114ba0f441e18a0091cb069c552429b91ca3dcc52181bf03820a6c8b288e5127e18f42e280a90aca14141bb836b09f2092c55884750bdd24fe5218a4b015228fc4728acf06ee06fc1b58371038209e452b825b1c9639cc21a824b1492089c49f4e4b94a628fc28284f908ea293c22e88ec95bf15941ba85030b8a153c34f869d0cc9290e56780a9213623942c991650aca2b7c535804b1c96290c4238a7100fa1bf43078f0714f6171425b854f0cd629f2521ce4b15be29ac0258acf0152426c0df81c11ce6290c8d88a7b1d0b01f47578f069c972b7c054842d14e92b7e4728f7315bd290e472859314864592575c04b1eea3c1a56fcacf0152426c472859322ca15941b584f915be2bac2e2854f1c8319ac35c4aeb803a06fc0e08aeb003200fc720804b00fa1bf43078f07165212e45574e4195d607040df8019007e2bf425c8aa095d700745758b0115fa2b9c85887611f9d2bae00e804b00fa1bfc37e87a30c1e3c1c57a90b116512b7e73888e49563164c521c63d0fb123961f780a915862b3c1bb81bf06d6070453b8a5516762c0c00e8107009623945a08a43164e39cc1258af1044e1ffc096917f214614ec8ad4a438096041c00e845d084601f437f86fd1c7e183c1ef853b0f3e07ec8cd8a9491cb012c083801d037e0704313825b1e0e1d243a6875f0e0a0a6403e822708462bc47398b2683df04a440040a995862b641bb836b03de092c05481c1037e0a6e739915d007e290c25c8a4e81532b3c054837722ce0dc413e829b0b2a458c477429b85362b3c0548ed106ee459c1b8827d038206fc1b581ef049639cc42391650c921594558820922c600640f4803f15a2012c472807d0dfa05443078aaf207a2a0a568ca6b160a2bfc5a28a8a956310e42df429b838206fc1b5837703de092c73991650c921594204902f236502a61b5837703de092c8b2864922ce0dc414d84090152237e13c9160908f00740118a7085370b940e081bf06d60ddc0f7824b1ce645943249167159e2b4c56a8a6500460134083829b1d3a2b741728ad50b0a06fc0de8ad1097e062c2628ab0853707040df8e7315a60ddc1b881bd01ee09e40548e4b06a212dc0dd8e7d15bd07be8b28acf1c8207bc833916722ca39040f7829b108e19242b2837706e2237c8c6827891bf459c567916922c22baa423c49711be3a12409c813148a20641448846948b0a14146881e9027204c522882c9d0b2b3c768837706e209f4575c8011cf2458a14dc36b09f20a6c35c4a458526209214dc1c1037e459400c801b1c8207bc8b38acf06ee0dc40de8e85081210e48bc916104ae09e4522869f15d60a6c07751b594d22bd45778107235b161474f429b881203e48298ac90e021d7c8d68a7b1502189414d51ad8e021d7c37f87a3044e42c414c8b290c4a2cba575ca6f16362c64575804d0ac6428a8bcc12909fe459432484f90a6612b2742d1650c9215942f785490b7d39062b28469087e0f920f7d167147e45940f78ace94b73a1405d4a5984fa082246fc4970f9d07be5278a570aca0ddc1b888df148a09e452d81ef2082296425e8a4294b719245228a4b04b629341b5837114ba0f4431283c3134929161b583750b2a42fc8ae820b0ce600fc1a582fc91bf295c8da8649149246b411388df149a0dac1b88a5d07a218948bc48df89fe140c7998e4114b6291426a84c711bd46d6524822714ae0ddc1b88a4b04f2096c46951ad949215e42ca85931496294412d805921621c5c0fd5167a2ca171431f91ad22cd46ce20d8427164546c6010801d14d146be8838606a35b163c1b584ff06e213e430386b90d321b428b3cac315b144d601f91349cb712fc5684ac3a2ca0ddc0df836b03822b0c72d9167235a39cc1258b4aa35b10247d3843114a2103c5275167a2ca396c5618409159e06fc0e091a90ade39cc8b38a3f1492294c113802720de105439e8a510e1e424c520918508b20f928b3c4311585396e56181bf0382396c8b38e73235346a4214842f164946a65298421149d459e72d8ac3159e07040de8431147e295c5248a530c42089c837810b0e7a1d7c8b382991482095c09980ec9cb72b0c2048acf22ca46a48d68429083a396c8d08a709cb746ac72d91a11651396e72d91a10c422bb48d78a8ea34315bc8d051af844e41bc3ae9166a357141427f84f90a063f4c8d58b34a35b46a45678a3f14ae29248d5c6210af615648a9906ea3532b0c0df81c11ce610c42128a4ea34f02e44094e5b86ee0dc40e081bd01ee396c7794feb8e0a1efc7f551a594e22d2e2b78b4aa34311a41f2519b84ae45828cbc01d22d545b65918f5515d945ae2bf8e9ea2a345ac7df509b821a041c53a5067820e299282fca6914e63d5602690669e9301f40268ad49da304040838a5e9ceb04cc3e74b4980b219f25a2c0a101fa28c2563c0531ea90f8e1f1801895872b3c0df81c115862b1c51f8a4f1ce62924837905f0f46295c3dc81c1037e39cc52485590b5e3b8c31b8a51168a294a563cad3159e45941bb81bf06d60704739824b158e29a42ac802116921ee43df87a30e0a079c8a882d3032a06740d18a6314c201047684b49838206fc7398a690ab216bc03a8ee30c6e29ec5398a75168b10cc7d34ac78ade) (ReplayFast.packedGroup 6 0x70414e81e914ea2b3c1ba800519222a4c07e80a914862c9428284f908ea0ddc1b5824b127e457446d8a4b149b0f7446c4a2d8ec20f7a3a5d06f0ab23ffa0f4c0a9148628b452681e9082a108459141e9838206fc00c8acf145a18dc28284f90152290c23a81e902160ddc1b5803504961d2c5284a4d959e28b41ba850509f202a45218475000a166c10481e902160ddc0df836b0382006401a824b149a29447de878b0dea41bc5644a51806a1e2452588d8949b18dc2048421229a1e244704a2da2ca0dd428284f90152290c23a80050b36082c5168acf03d20ddc0df836b03822c9c22e8019006a092c578822711b528b62cd85c509fe0dc431e91ae83d302a40df81c10032290c538803309722982002c0a9037e070414e8acf015200140f4837706d6092c46e41e983d224fc5218789145a1084520ca77044e2bc2516ca430f1206fc0e08019003600cc5168a6914ee29ec53085631efe1ee43d1815103cd28b6085822708ba2bc457a8c67145900160548acf000a087c8578a40927f29d41138cba8f1324fc538400586ee0dc41ba85950152082413e81c1037a03bc0df8005011a0062002d16501520dd42ca856504120ddc1b8827d0f1207040de80ef01f2290c2df861315ae299456a8ad308ba00123c4c43d186d0dd63c4837511bd29065208a6486eb02a45218374947f10dc8494375959e02a456b837506d60ddc1258a3f0a0a13e423a8a6515a62b642108a4c949f141427f84f90a0629cc1138fd2947f28fc3c4c37706ea2b5c0548acf22ca0dc413b8a4f14a2458c5298a5514ae41bc3a0878914863ef48af4a57952a09645814a5595ce09645444a538b8a3cb2528c37106ee09dc4774a4f86e20ddc13b8acf14d6297c12c88ee949b042c8ae8a4b20322b4a425c84b0172206a525c08d1493202405c87fe948700dc8ae4a41844e2b2251fd16506d60ddc1ba824b015215948c78f650c7a3a3422185be91bf0ddc1b888de927f089c5764375838206fc054829d806a00620f4c03522b902a6567837706e207040de80a9053a294c84d8375167a07a413c8b0101ee096c14dc12d105507a656780a915860a6c0f4859506ea0ddc1b882091cea09f21bac93f22ca17145678ac301520a6c0f4863d0b1e182c14e8a53166201341ba837706e228fc13b9181160128fe8b28acf158602a414d81e90b8a1594526493f81520a6c14e917b14a516262c68e9e853b24fc14e8375837e07048d88e73108d0a7649f829b053a29cc20b8acf0152426c8b2836b09f23a7c2bc85850b1229ec6418a7e853b2b3c56180a9053607a414e845d06ea28fc49f8b23082e4594520863d20622ca2520c0a90536112450f4a3f959e18e45974375927e007456780a921360a7422c8ac3053607a48b28377037e0dac0e08e7304963d9451f90bd0c4e120457a8b35009a0dd251fc1c1037e39cc28284ff09f2140c51f83e31fa528fe20b80b90b7a25c249fc29d037e070451f845d149e39cc49f8a48853b45945678ac301520a6c0f48505037e13e40e0829d147e290c5248e7308ea293c5258a40800b102c014848f17ea1e74002870d0175292e31e8a250c722972520ca51081600a408581c1037a295c3138585168a28b4520879d0f3603dc71f8e6904ae3ec41ef4a43853a24fe1b5837703ba092c51f8acf07c7089c46e429d81520a6c8bd8acf0152426c561829b03d20f8c539804d037e070449f8a691ce6211c538807d0dfe38fc14e493f809a45942b28acf004201f437e87011d1e1c6c5168a7b0b8a293475d8a6a87c702a449f8a4306d60ddc0ee824b037e070446d88d907c63a32521cacf01522b0c14d81e922ca141427f84f90a06290c7e9804d003a426c2b2903100fa2bd437e85c51d1e2952521c1c1037e39cc28280a909f211d44924a2d8c4e123a49fca2d0dfa3a3c37f8acf044e0074054909b22ca2b0c14d81e90aca290c49f903114962bd42e28a55949a3aec5734a4d86d613e47208eb2949740c471f821f003a14140df84f9038239cc23a8f6516520a7614e83de927f38fc113821f037e07045778e7316460f7c2af8b37226a2aa4057893e94872b3c054909b053614140df84f9038201345778e7308ea423a516cacf044e02a484d8ac3053607a4516804d0096012457f8aef15764574794803f16362aa40d08080945b2b3c00e80a9213601f2507caf5163e410455741e9837e070453b8a5516762ccc00e909b082e01340f4822715e202bc00c803f155a24fc37f807c927f051c37341e994ee295459d8b33213624fc20b8505037e13e40e08a0f15e239cc23a844b12de006401f81e9155a05444eb4a0f927e013420b801d038206f4818807d21462d0437f853b0e1a461454a915b01ee09d4581493f809a105c00e81bf038211745938e7315e20dd6851829d8a763a7a14dcac315b20a6c8b2829d0aca171475983750a0638f434189278cd6199214ec29b015213fc2818e71053a3e1479984d5228a395214ecf73053914be213842d16490a7673185bd159e02a449f909b0a0a13e4738847506d613fc1b883d10a5e283c14e8b1d163e2c64590845d0c4e14ac516429da0a61c043af8927167a2cfc31283c30539249e49386270c722d1a493c7010ebe0a741e18b2f08ba249a14eca0101720a72507c4f909fe14bc53a8a7b14de2a0431383c30a56)) (q (ReplayFast.packedGroup 6 0x15ec31087951efe1efc382807d0102011402481951576062418f8b1b03423c8c554479595b606fc0e08b23007a00643ca804520c9297e1248cba949f11b42388b2494632b6c0df81c10036000c0118021149e1e5451890e910211e5628284ff09f2140c0e08fd30f2a2c8a527c1c116521e5457a481183822a3c3ca8a888f13036c56d81c10f120c6e00d881082d704643e740e581b62b6c0e080e5009616040b58b0f162a1f4c546831b1d3e20460118021161a2ba43cac4710e430924067431b8096003400d915a82d7039456e858100961c82072c0db15b62bec57f8b050c423d547e58ae681b72b6c00280a9008a0c6c06d806500c603940b58795102229ac57f8ab5003a15fc03e86fd1d1e3192408c00501b601940728adb063605ac3ca8063008a02a42c08811003a29b45398a6314be29ec5a48eb10aaa29bc34d8a7c902316040028045015201f437e860f1f82204412d8e9f161d20462c080a91d3e2cd23cac005008a02a45898a7716062d0400e8e8481cb0c6c56d80e502d7204420d8a4f1665039606d80e515b61714002806300ca0c6c02280a902d61e545398aff1576007403e86fd0c1e3f0478282571eea2ce23cac0a9000a011418d80db00ca018c56d85c501ca05ac8cb8a6482d72ccc53b8b03157e00742c6879500fa2d0c37e8f2d1ee9039600280db02d60394054880a94bf29dc5318a6b14fe10743ca416b81b62b6c31f8071037a2c7a06dc31b000a01140548adb01b605ac5998b0f152229cc0508a4f1f1a1bf4382860f0e221efc7c18aff01ba095c12e8b350b363cbc31f8a5e94d3058427f83710da1297e5878fe11661293e2178b31081210a48338b2282d7001402280a902d610742bf90630afe107452f8f0f211d18462ab83de82d7001402280a9162629dc54a801d083601f437e860f02d62afc0348b0303df16343cf416b95b62c4c54a8a77000a106c5a28b410b8a02a4022801d00fa1bf474780db0ae20c6c03881631e0601bc5a1859b1d6605ac12b867f0c2105ae20d8045003a01f437e87111f59036e18d8005008a02a456d837706e206f475a91b1102201f437f86fd0f463a3c52781ef04ae09dc13e806901b62c4c5788a77152a2afc851822701421b9c29d888102d60fda06dc0a9000a01148d8807d0dfa1c447478eb50afe0fdc53a8a8914d22acc05080db02d61b8a53ac0a9000a011403e86fd1d1e15fc1fb87110dfe29d45468a6d156e0284373816b01b529d67aa857f15b6427431b9045234a29d2527cb33161e293c07a8aee90233ad458e841b166629cc217842916622c8c5a591aa83df46c475a831b015207bc3c488110836293c46e481181520c6c8d881ef0f123ad44084a4195123cf457a4811a362237447791b5044e0a245564789963a2c3c5898b150af63a7a0f7c0710636203c8d88eb5000a01140548adb0b8a18fc5a581ef163a2c4c586807d0aae1bfc71f83df0c1611642a1808283df01c44078adb0c7e02a40f78eb5015201c40948788863702a4002807100ce0c6c82f47898ffe0a24408431b800a01b418d837100ce0ddc13b8045001a2b6c857909b0f122c0c5738afb14d6290457e509b886646723c4c005008a1e2458a8b4115ea29ec5948a41885242723c4d1b11d6a001402280a921ee1d34382807d2136098c469914d0f1210a4520514d962610a458650f78b0e3c1c0fd8263151942fe5818b051efe2bf285ec43320cd42be2e285990c7e182a84dca9508522a3a847cf8d14c90c6e0028067015201c48478b130636417e096880a863729b40028067151a01b457d804500e22b6c84d831b20be2c5284dc4090852419c586508f800a0dc4033837700da09dc054807120be458c0f7506788d219e282fc371000a019c1bb806d04ee2b6c2e285990c1618fc407c12d101d4166580825915252b465688afa9f9700ec7e54f3386ee0dc419090f71e6539fe0218e7ea07b090485f502f8c8240ba004c00902dd40c630f8a1ea05f166c1378f2ea03306040da4fff8c9616545214fcb8ae209240f84fc788da3b127d8c11502360012562c4ff06ee0dc4140850309a62a1455a8abb15822b14261826313713dee01a8e7e962f192c2b2902e89b70dac27c85ef0ada1ae2264c4ff02c6140c26d837106ee09dc5468b0f15f62c5458b8263099226e27bac5970c153cb612b860f03f53bee18590aa9da309640cd830b21523abc0fc4ead8ad63f1a750c64f024e12aa74ec03d08d63b12746c41107e939d60918e558062025a322c5990c8a1f62725c1bf038201b400c4e118ac600bc75681e49907066c0404c6784c6161c77d4c37885e16048324bf58a3607325a3c06722c12cfe00680f69677154c2d54b37a35245445924b2796222cf47838b00964338441e34b1f826603ca58ecb13083a2c3a233c06d08cd2b5e3bd83c4958710bc2ac90589563458c415480f81522ac44078ad70a562b92558c4ff09f214d2556d05f14ed2a96837875d8eba0a62540c3c3150129c612d8ea11e0d29762b28a518b1e3f2a525c30b11cd290e2b285be83d3067426290b2815300145678a6501fa041c543805b148d00168b280a9000a0a740f44a2d805e158c51690b0927f290c212893e94872c8c20c8b26927f1034599437580a23dea14ec56f006e11048ca41e9815245740198ad309722a72002c0a9037e) (ReplayFast.packedGroup 6 0x8c0108a4f0896033c3a88a5e829b0b8407280db15b6053418d832b02d60c6c56d8a4f1c9645cc01e803900762a3c5928b0d154e2bb4023810100fa068c37f90810f4616c4595432b81b60394170814d06360f6c725803d007200ec5868b290c420cac07c81010f9e2a3a1edc0db01ca0b840a6831b15b606fc0e083db1ce61d4465d8b3d16222c042ac874487b72c3457e873700962c34547810107b601f23a8c56f20a10f6e58691630f110c6e56d8a4f015a0704006804500da019c0678ec50f4e092407c909b15da01f451e8afd0ea22a3a0a6c2e101ca036c56d837706e207041ed814d06360034022806704ee1e9c23690af1f8e033c07c821f049201f47088ae914aa1e223d3cb110f4e2c0218dc14d05c2039406d8adb063605ae0b58b0100961ed20b5c37706e242bc0b582768f6b20442c087b522b61e9e549810122b21e9a3dacadb06ee0dc43da481195b60ddc1b88afb1622012c2c087b5a15e456c13b431b829a155c1ed82e101b60c6c8ae803909722a8a18dc73722c60c6c02387890f2b040403e47898dfa1c1430787bf1f8242fa18dca8b06361d16025867c8e6f01c406987cf063603e408c857b0c422c040258b36829b039406d806d1c9600e40a680f9159e040425c87cf15051bd60808a9289b72a8c0808a82829b036c0728e4b007600e4036855705c22b6c0a684b915462a7c5558f7f08da2abc2e291730c7e2a0c0238e11043e136a2d8c0f50ada087c041457d8346020218dc50509fe13e42818e6702d62cf2170c0db063616c4006803d007200ec37a8737159e18dc17091730656155c2d7814d801a06f43dc87bf0f461c1403e8081009206540a68a9b22e223920a6c14d22dd0cae0de8aed154e1564594857b0b561ee43df87a30e0a3a0c0409187163206548b88ab885c318dc006803d0e6e00ec01c8adb06562bb45538a8f0ab2011c03e86ff0e0a1e8c3df81e70b560b842be857b16562cb43a28b28865718dc0068737007600e423e807115b60cac74384590262033410f87950dfe1c143d187bf01ea3dfc7df8a9f0afa12f43c4479580fa011c543432b837a1e2c71f87070f7201f40408fbf008e01240ca857d150a2a641958ef8829b05340f3478995ea2be457b87458b8a19742b68eb28e6f06f407c810d02063b0c54646f58b62003437a80f9021a040c39b46f581b616c401c831b0dea01f4040804b03462a8237ac0db0b6200ec01c803d0636039405687050f7e1bd43c4804b0e891e2638287bf15b62bec57e90bf154218dc2e28599097a3efc583857d0ada2c2432e854e8e8b156437f87a303ce03d41c187050f7e1bf43079099186e3f0451d861f041e1d4438446f595da2ba457385570c6e16042d545b18636039406d8adb037e070472585b108b211c43a286f50f2a01f437f86fd1c7e183c3c48e8715fa1e9c00c806710211e560df81c1008a006237ac0db063616c43a280e51c961e5437a474595b6070407c810d018e1d143b087888f2b2b6c23884590dfe1c1471f87bf0f123a1c84c8afc8b630394725831b01b607040678ec5043e03e42d880f50e821c1437ac07d00962b322d8cec501f22b6c0e080cf0492392c5748ae70c6e012c2c0807d0dfa1c1430787bf0f4e3f047df86f48637039406d8adb0382006c01180210636392c0868637089611c4067821f04922b9c2d88ea90deb204412b8b4688973f2c57640e581b62b6c072844b0dea006c01180210f2a11c456947958382033c1248d4515d91bd656d81c10f2a1ed451880f901923f1c0638a65043e09243c586f5197528c63da879522d628c2532c4590c22293a518cadb03822cc42368fc70232033c548821f0492011c577807d0e7603d23dac795021a1ed437f8f488f6b043456d850509fe13e428181c11c7e1e8c3da8ad31d0e1164067821f049203d48b58fd28f6b330c56d479595b61714006803d007200ec518879508b2030c3da8e3f0c222c8c5278aed14c7043431b8f54946300ec01c800d043e03043da87a301ea2b223dac7b5037e06f437f878f00fa01fc080819515aa15fc1fb84bf0f9e062c541819715091ed60e081bd009a012c0238aff152209d40764795807600e401e81bd019a03e43ca86ff00fa0204026804b009206545918aa915de2bfc55d8557214e45c458d479595b61e8c3ca8aa722da2bb4309855903ce17bc170856d16551e568b584b91551112e56d81c1161e0134225831b00fa1bfc3828e3f0f461efc3a28789019e4664771478988b211b42388b111d0e2c323a2cadb043e092407a8ae88637070418d444b809a2b6c0e080f90896006c01180c908e22c32225c0f915b6070422580c91f8e031c22c84711622087c1248b0d1d0e2ba43c586f58dea03d2225c0f90afe00ec5748795007a2c348cc857f08b21d141ef40e581b601c456d80e501f21e245878b15009a112c00d87b488972c540e080c91f8e031c2388b110896179481847b58afe2b6c01d919915d2413c588846d0f2b033410f87b48f1303e456d850509fe13e42818101021a1e243ca8e67167a3f1c00687ce8f6b03d474883f48f2b15fc56d86210f2a293c76280cd003600f401d821f15da15648aa47958afe01347648f7e8f132b6c59a8b3108da3f1c74e80cd003600ec591821f15de3dfc3da80f481cb036c0df81bd01ca1e24518916b166a)))) (q (q (q (ReplayFast.packedGroup 6 0x1cdc8ae800508121cdc56d84ff0a06018402f808900b6017426980e501521234762872108e216c422340e586e20ddc13b81bd10021fcc3fd880d02ca036e2648ab6800b2b6c1bb84ff06e2140c06d80050152018402f805b00ba09dc26980e51002136c5898b0f156e0a6c262884e89b7036c00280a906e2017c1bb805b04ee2004072806115b6295c14d880689932ad412c8a84853724fc14e842b0a09039606d800515b6162c14d837100be0ddc02d827701ca2bea14dc00500b60dc402f837704ee02a455840db8e6e2b6c27f850303820a6c06387211d4a087c06d915d008a018402f805b00ba134c22385b1127e163c2c884db09922b122d8c1c1018e087c762845915b61c842d8831b0de9036e56d87371d4a17ac06d80968637158c18d40db8e6e3b1456d81c1018e177410f872101b60a6c022806100be016c49f860b09b616c22f5c7371d8a2b6c0e080c70bd61d123a8c73722b91d1606d85be8e6f003401880048e43070412480c68deb2c8c57e8f4d151d0c6e017831a8b632ba4586802f0b61197602c87d28a5f021c00c4505a0b22c4226dc50515b60704063824909b5141628284ff09f2140c5828b29167a2cd480d8e6689b7458c1bb837104f220ac26d852f02d61ce43078f07164e0414545452f964a041454744db99760414544429b82463f1a0b5c02f0ac60792072cb1500b62a3413188ee81b7070406385e50191033e56d80e5019e0a6c06d91b302d645ea246c0f91f8e02a214dcacf01ca036c0388adb06ee0dc472584db000a02a403382770cba458c246829a89b7033c2048adb1d4a14bc246c0cf08122b6c06d8593065715948c540cf959e039456d80db06ee06fc1b881c1091a19240b584db0656392c21c82e504ee42bc8b189ad0032011403586f508da3f1c06780f9043e09243c446f5a2c602a403e86ff0dfa183c38886f521ee189458546f58a0a13fc27c850314f62c14733908915811236246832b86562b52305c37706e23a22246c0e5038206fc00c848d01b62b6c7a080e51c962b3c1bb8371008a019c13b865d1f96182a32ec5931e71182e32e86f50c162c94593802322b11bd60e08af516520084708807d043e1bfc0678e3f2071182e0e086270c16087c06784590dea3c1c80e87488deb2b9c57e802122ea40da305ca7115ce384457e448d8c162b3c19580050152011456d80db00e229cc00e807d0dfa183c246806515fe3c1c2c58b34891b02a41bb8371152204b42c58b3504fa1232305c00500e2019c407432b959e039406d81bf0656007400f860b015246c4530904114de069c040870303a2057c1698a81068d182e195802115923f2c56d44db8042008c0e0816b108e2bb423687208657013407280db15b6070439b860b065605ac2368fc70232033c07c821f049201f437e8e8f148238445478f3d16510cae3058737009a2b3c0728adb0dea3f2c26d865d00fa1bf47478a41009a01f437f8e3f15b6070474f832b0b0a087c067845908e240dc59444db837a019476180f909b51bd61bb8371037a09e43a886f5212e03ca37ac7511d3e197608686f48c17036c2c78adb0c7a171439b804d01ca15941bb83710cba1d1407c807d0dfa183c3058257214a1d8475982768f132b4c7088ac88ec309d45664745838203242f680c68cbb163c31e85c50cb91cde56d80db0b160134054807d0e06074437e8e8f0c1e1bfc0028acf01ca2b6c06d85650a0a0ddc27f837109f2140c39b827d0e8a16540348e9f0a76161453d8e671582428c0508a410dce07cc09b820705a6283c181819b06851cde054800500ca1cda3a8c5850b1a2c123a2c3ef15a2458c85247378b123a7c2c28b048cbb181c27f837119cd16c656d81c10192031c22c821f04922ba42b1831b87be1d840f2416b887e4672072cacf001a036c1bb837102d6165418d80e514b1112e22581a11dfe1d02195c6ff0dfa1e8c74783f50a7616140f28af481cb039418d832b001a006c3e780f915aa136e8d68adc86570034002803d23650c6e06d816b0b2a2b6c31e831a82d705ac0728adb01b6162c0068005007a2bf457f841100362c1446f858520e22a2a0b5c0e5001a001401e80db15b607dc02591b302d60cac46f916309b61bf43078f0703f6163459a44db801a001401c801b00fa01fc0d184da86571924195416b801a001401e80e523662b6c06d856500e205ac2248a508b1718f4195c58f063717141b584f914d2181a0b5c1f70036003446f816b1522351c54b416b8096040403e86fd0c1e3a3c7838ebb16690396006800501b62b6c072814d0096164c01d8039007a006c0068adb0aca14bc0b584b9153e2aac086807d1c221bfc37e821f1c7e183c81b8f0708b23d94557416b8a5e012c56d8aa715da2c940d1810d1f162bac84086fd16522cac30785c50a9e1974596858b0f3e456c54740e581b60034732800d000a00e401e80e5021a05aa072c0db001a00140728acd007a0c6c19581a301021bfc38187a303a216c425c8b188b630034002803d007616c425c8aec8b630b742259079165d112e2b1901087b705440a587f48657140c006859315b613fc7948adf1e661354723431b801a001401c8a9c85c31e2c383808082d72c9425c8aaa829b164c3248439148503960068f7301b7036c2188ad881b72b6406d8adb03820394170814d0036) (ReplayFast.packedGroup 6 0x3a762f18c810d6d3a363548faf0d553a2600b801101912b9e1c08ae69d0f1c946684e859c563342171c15105c539d62f086b48fc3106c2c687e09c8f14347234e67895a2f8272cc1511791391e2f38e258ce21ad2614c50d184a1ae42ec85e71851312616e82d7189208c255ec0391f5641da1b0c38306c12abe8828aaf229d1bc602c86f1127d145e1cf85f30a2e433a1b0c7230e521db43aa836105aa08c2390d14302f22af43904d45849615c46a24e0d840209da6a9c2cd06f109a61348fb69a8b00d40f94acf9c1e382c56783731581339e34781811eba119c26b4cd1870a05440e14cc9872e0f1a560c3a915812a161d08a848e631f3c391472780863f3218ac16d0a320c5439881ca854f0a9c75e42e38e4e0b8a661c011002a024a640c251049a00ec8064c67807600e417c4c37875a0a9c7214bf58722442a5a4c3ad14a908ce1bf8232951f180c5474b47801a05625a1c2fd007e0bea5a0c013001a032a3a2c3a30e8a1c8a59ec51b0752072a59dc3a90e892ce60188c9a966f0ea45fa4b35875a445a599c39707892cc62f880d304f52cbe596806904ed0c461d1851b0f120c440e54b2d84fa09dc2cd820a965700340784b0d8a1a30942ec8b0c96530dfc1e44afd876a2bf2567c51b0752383c7058ace876f0edc8834a9b85f615c454d4b258a1a2c92593c39d07912c962f086bc96470e1c0588287041e2c7e89c8235955e08d20c4c06303112c762de86aa9637116c5074267874e17cc13346e98dd201fa55ecabd06612c662fe86ce95331c8c1d38e0f15312c5671583c682230e840884b138f861eea588c381161f052c0e1417d82fa3b6a586c73721ea0342585c3ed20da00f4125466d89621a043368a9e865b0b1c1964b09999230b41318ce4960f096c697425f860a097a55ec59f15792b463f387608fd71cd43f587888d8714641d4876102da2b4212fc39f061a097c3614b0580be286a581c27d04ee166c580c05f041516b620485ac95ff1a2439b4afd8d1e061c1984afb9f3e3914102806909ad2be62868af78722434a57ac6770f1117561c88ada8ba7178c37a453d8baa14f42e94af18be21942577c6891dda1ae2576c5070da12ba62f2824e95cf2aac2d84adf86de094a56dc5e118492b661c085b095ab13d42694ad39c7a135a568ce0d03952b3e3c490c103952b36392829115892b260ee82fe958b1dec1e44ac1a22639645fa45278776149c06882711c2d2afe27990fc95530a8c5544abd80ca082255dc21906f12a6628d8a98957305dc7da4ab780b6025a399c3bd01a63fb2087c10f0e652ad60dd8fe703692ace1d281cc81d706fc1648e2481d303ac0744ab1a25a2abe3aa8728955b149c7104aab9c560f22554c58b0d0a180473d83bb042a09e2553c5431ea12a8e0348208954303bc14040e981d2006254fc2cb0cc92a6e17d82fd007e07c213cc279153609f254ec03b20012a6e032820a9533035c0e64a978f861cf254ac03d07d92a4e2568d1e9523017c10246d58a4e0ef436a4a8f8c0a153a546c7250b612a2e0b181b4951308642e44a8780763e52542c16d0a32072a541c54f150329fc101832e94ff1a0c346854e94fb0afc17e45fb8bf617fc2a74a7b8056420253bc5811d451d0e356874281ef111407b40cf882a033a53ac04b1da129ce2c08b3a94e3012c8c84a6f8836464a536c02722f929ae0298f6894d315fc80f4a6588423202530c4211aa5297e2078ff094b30e9c87f450380da140a522c28b1489295e0268e8c94ab0e348784a51870a435a039c01d00e511ee218847a83c300ac0f04a4f8ad240ca523c0571fc929060138fce947b00f478946af80a23c9a32dc6af0cb528ee1c3914e8f13146c3c4476187461d8237ac3910de928c60329054888f01842234a0f805e40da49fc059214924c61c6910e8fb3164c3ec44cd8b321332478c1ab2219239602e8ed891bf142c3b2484f875e3c52423c61b0b0a09742e185f688df15c4237429b8ae60a6a408c0431f41203e1c69122901b110c7ee47f580da33423f9c0431dc11f3e1d48e0f1c161f3a3e9c3af227d1f3e28d8789039619dc0b184d48f6b120c29647a79f32453a3cfc3c71c56453a3c6c6791d4a092a3c4c3a90d891d8628b90c88ea3147c77547458a36383c70581cb061e1b12088c1cd216a04420b2c51902ca072a1e6c29507991bbe37786c48e6f149c1de86d08e4305e41da832c8deb19cc35b460b871a0ebc87845eb8d0e1a922eec5ed184916c605981c48b170eec30086ce8a0f1a1479d41db877a076a237c03b049207d2232c46508de141a282c56d233d140e2d084070a4a3b740eb44db804215643ef44c980723cd483b448d80963f02223c43b1ce90dc63d1878c853701041f6418f88863dba07bc595193612742df40e580ba04ec0d4818e81b717142cc8606819f016482740a98c0e1a1c86c408986163c5a043c06301ed01162958930800b033c5238005008a016c7d8404595b60014043875100be017403080f9008a0a74044404589fe140c269837106ee09dc2048adb01523a940228b310a0a2af426288f0808b011456d841308562a445398aff166602842c58c67166902a60548b31083e2c8a054c40d08262c92044cad3081a2b52043c0050ea20ddc27f83710a0606f4030808700be0174042827709a623ac7ef80da800b)) (q (ReplayFast.packedGroup 6 0x111c0548db91aba37542768e008153111c2c882eb0d321a742a885bb0ad615942b48fd3126e23641a387690f46031c7eb868f16021a1c7b888ff17163f4c49b82eb0d321a742a885bb0ad615942b488d9068e1da43d180c71fae1a3c34388ff088e16445808f710b7215145a987d50c4a24140548db6920b0c2c69d84ed1ae1111e2c882eb0d321a742a885bb0ad615942b48fd3126e23641a387690f46031c7eb868f16021a1c7b885b90a8a111c4828b78888f111c48c8d54888f107c22340c79766031c7e78919081a00bc6d990351be924666d68ddd1b120b7c11481e2818f18bc31889191722361c69e8d7f05be031a5d9cb97176610346d88d5709da37b25d9cdbd1b52360c6a78dd308260f0c80982df1b8e30340f18123052a20121a3c8d90ad2159434c8669068e33fc2068ba1896e37b25cbcdd5081a37ba1a3c66911b215a434c83471a0e2e5620684b71be90d1e33488d9126e15a42b2856b0d3a1a643188919172234f46c382df068d031e69e8ed303c62ffc10f80c69723103425b8d90971736a46548b7f861635925bcc6170c6202a46c24447888e350c054861b1abd111e017816b1da6079c1148c07088e32ea5a9cb7916a6329465684ed19312de66578ca709da32725a9c63116a5241630b8631123223fc482830b16a712dc65149058152358a47fc9050db224423eac9191a82367c6508d61005e067c77d46698b220bac2dd8f6c8a7f133415e40c78246031a276c02f20690bae46c89371fa615a42b285b90ad616ec2a285510d3a1a642c88b7f0a7e0bac20684b717762e8430b80a9176d0bae2c886990d3a15442a285bb0ad616e42b48fd3126e23642b28b7f0a7e2e645c58b79172e18c431782df17022e44175873f03a20d1e27684df068e19a436c86870dea240a334c6f511fd0bae76981e316a6087c175453f8836109c33487d50a7e36b430b8da5015236aa29fc1a70a7d1f566ee8dc10c2e02a46eb46699aaa352c30b80a91aa114fe01082df03ce42ac39c873f0e820c0c30787d50e0a19a429f8cf91ee238f45ca8f4b009632ac03c81fb0c6203e412b82bb193d2e566b486170152359a5bfcb7f0836109c6de8da91a9e374c7b881a7004232a48558303061638f46b24b7f976612dc5ca491996fe35cc6bb840d123235d26bbcd7b1af218bc6bb491f8b763dba48cc0611cc923667e985bb122624dc2b485650b761a642668e470d6a236448c850b0b9e247c36e8df695572aac70249378aca16e42dd8699126d3f860938096926f1ad4285892109d224da7e9c5650d323f1a6b6cd65081a35b272acb81081a2e0a6fbcfd31c0136d676d911c818f031c72a46ef8a261bba65dccbb1bee0b7c6da4fdf824e02727eec7f50d1e38f25a3c015168d2e360ca809b171a069c2138dac971b2e645c6840d033e2e947b88b669fa712dc6ea4fcf9ab210346aa4fc7871a1ada0b2ca511d5605927e0c29316513efe1c68ada8d9f0eec3674fb58b260ffa624c5d908a91f6e356820f0fb6296259cc385038529be0108a6e899b0e4c624437782422ce21b5c06b099900161bb80050b960dac1284f0f80b23c3a2a0c0590a813e1e017904c9d7f014c7c3499182c63afa3d3c3870f4d0e8e1d18990962b0e0458a4fb1922e241436188869f5f0e741cc839713353eb61c381c49f57144c28a888e962b2c540e2417582a605d2749c39b1d25268e4c889a70d86268a559c0d715653c9e35686ec93f313744fc440580d61012063c013001a031a396c72d0a592d5e28a87230e4a383c3d681cd020a14b2595cb2b1e4e2d5c0838bbc952b11c454a4e4f9c9e13427d0c4e909ba24727cfc51319a53e561c08cd29ee70e1c0e146ef8dde14b27b4c28712d93d56145829112913d461b6836505f53d261ce8742814f029c1bc427986e60b1c13c479f870e1e7a7a0c03d07d53cee1c081c482eb12cc0ba480990123c0c4034f358cf20f9443c857305fd19be410882f050a2122239c3910cde1af2164c50d08e5030e061801882eb0b240ba4f338e4a28ea796c56f07c92a562b78a949e4f040407e8b509e47018478bc035012d1cb639681ca9e2700d455b4809891211fc4044eb5867206e2196c06300ca0cb2542c9a3150a2642400c8011d693bfe12e825919a93ad64748eb511ad200677f88009e1b018c02d81b69e0b14541cd852d0e5a0732065c0a50062032a575c10715d53c0e24289189d6b0a1c40248019d6a200277fc2910516234a75ac2850ffd2b067058e0f042a0a841d98ac0955f33443abceab1509146e51d8e2b16510c4e05c85cf155d09962f9851b05820e8c35682891d6a083c3f3872f0eae1b240e5831304c93bae1608eb48e7715942b686a28897008c225432780fe1cec0f241f580c6062a0c4c57103e9005e00b818882830c9c0a04b2b97b22da407d8c2c81df003c59540ed801e00340774017802e00540764ee183663b6e00a800d02bd31262f482d18ce21ada0a0c1410cc60b4218ac2c107420c5228bc385218906c61028a9100d206c21b0c20f0a2d071e1b08c49038d3b6674283c4959f0ecc5674ed1a23e0f4a764c2c105c53b1601f824a9d7b2e1420c8b829d6b083c1c186ec9d67152c78645dd87261772720c3931c813ac61c983789d53187467042e3870a0b8c6684ea3895a30ca3b7c017002a03c21cfc39f0edd) (ReplayFast.packedGroup 6 0x3ee05080fb14d52f3e2908532979b02c44014a2d88ba28b254ec55b15392f16619852b18792f0e5e18c89098e344a5e1c4c5098632325e0cbc1189e12dc62c4bc1897612e46814bbf890628525dec679018a20425ddc47f090e28923e8c40b1fee2c6a2e1c6190b861f425dcc4430ad21e925dbc55914d1154628585509627010c72590748b4f154c2d38b130a792df62c0810d0c6e2df25dac61f0b4d2ece02e8ff89753012c48f4ba184ae123218bc10700960c5a5cbc43b024e3c8a54ec02915392e5618184bf01c92e46026801f034201fa5c6ccc302b92e2e093809a971328842f98a1e8e9f163c84346f18142096437841ff8e9e07fa237c2f708dd2dfe01f905c96fb16ac7bc844696f3045c76647df8aa61f7a5a8c04323452bae00e810900f92a7623083de94ef10a483047bd80a229da38bd05b092641b2370c58d0d5e1c5c0b54551871a1ae204ac499094a190c0668be30f7a129424c80cd16a2129424c80cd15d618fc24f86130a523ea454e855100b63f145bc809518462fec60685570dc102560668b7900b63f142a98b7d182e2ff4608857f00b2247c2d582570f6e03c4747800f012a12e46328bcf03522f4a5bec553019a2de402d8fc50a521b845be8f1317d91b8602d80cd0b0216ac3db87bb0fde1b845bf8c0909722f3401981af01292dfe02d8cb5001e2ada370c0cd17b60f0c3704b7980b63f145c44b67845207922a8ca9d093e3ea42528499019a2bac31f861316ce2de45c4803707d22dfc2a88c1517f615fc3e04b8997be103c5ee4b7f8aa63ea45bf8bf90b021f025bfc40f16a62f723e0c7c11f052de65e0840f16a62efa5b3c4a50932033424f861316f215645be8b5916ce2f125becb6717f52de624c849f0c262de45fd8bc517e62d6433c855718192de6309855316f22fe45e08b5980a22d625bccbbd0aa6184c0298bd716b3096448f4a9d893e3ea42528499019a2bac31f8613153a2d845ac8b7917aa15fc06685590b561edc747897104522f145bdc0531f252de65b08c1517de2d9e114897096b32f7c2078b5896c3017c78b4b59993600dc5ee4b53806e0f9a575c64717b12a7602f8cb104ea03cc86e8fa28f7b129424c80cd0c8618fc323849f0c262a745758c0317ee30143de841d085230045ff8fa7001a0f9a3dec52914e61ef472e8b53180216647d383ff00d612fc5e8819d09dd2d4e7fa8a7295d72a742528499019a190c31f849f0c262bac0268b5316b221345f28bd70aa6247c143897096b312642528643019a2f8a5a9c41d17c52bae2528499019a190c24f8aeb17be3e9c0068431084e0f9c6054aeb894a1264066849f109a04045ef909317792a762528499019a127c7288bdf093e126425286470c7e190c0668613153a10742bf804d17ca154c76a4a9d9ca230846018c1319222f0c08087ff100e08a42088bf10cf2302a525c6db220524de2ab840f1dc5174630c85c3045e174248fc5811d4d24661c582ad07a924162f9874291cf0e6c28a8cd291b323643eac5910b7d1da61c8850b21a50c9e11483268e7f01740198f5a8cd31da449b8ba4868f1e8c81a40c78d5e461438787488037102405485910b7e19a40068347006e006c7ee82090416241453f86490c86087422a85f48037031c3348347008200dc47386990d3a010c17f803d003600340548591081216fc48c8a4f0c92190c12787d50e7e247c5dd8bb517120b7c11488d4923f106c6c98d6f182e2bac6f9491991ce0bfc20489051ee206dc4328cbb085a2eec16f8b7a920b241420d842d1bc124165d484131749239e0d381a516c11cfe5bd841b1ab10d1e334800d0b22102439f8403068e378420f8dc48e7f19a439f80310152164420485bf0c9e192401a824f0d321a7401982ff001a031c3ea8fcf11ce241416e82df18fd241646a82291bed239e6c9840d1b111f562c884028e7f16442048669001a1da448c8403126d19a60548591081216fc39f8669120a190c32780c70faa246449b82e5123e3f747b8827b084e376c6b48d891956097418588e70d1e436249bc4271b89247e2138c40923302a42c885bf0c86193c0638ba505ca2ee45c48b5904ba3dc45b390d91ca21a3c5be827b149524164828b99083e2ea2482c42d084e37223eac40907d61da6206841b17311cfe334873f081a341a1a3c3ef08260d1a39fc59108123db468a4669815215ae20483ea8a7f00747be44ed804201f2223c04b00f90d0e11f8a9c83c7163475c40c78d3a33da054c69d0ad2236433481e3015236cc2068dac8153078c33480c701520bac46c89371fa615a42dc869d0c5e0d0c6d7840d1b4d078e34c85510b7615ac2dc85691fa60bac05480c70cd224dc2c8869d11b2078c3178447099a0af40938cfa888f103425b8d108687049c29f41e39f9e13b41a3812705760af45c68257043e2e546e28ddd05be078c39c873f0c1e074449f8343088e35a2276c41f082637121a3cdc9081a3782063c0a905d6236449b8fd30ad215942dc856b0b76154434e86990b22031c1a38da91a9e374c16f84ed1ee23f5c654868f0d0e2c045bf88fe89db36f42098dc7024e026c15d82bd032a095c10f81e30e721cfc30781d1127e0d0c6b6844786062c021a3c8d90aca1a6420686691741031e17588d90ad2159448f8b96815315a42b2856b0d3a1a641a387690f46))) (q (q (ReplayFast.packedGroup 6 0x1e0c7c38ef51a0914f66a38d2f0b1a016451682271a0a203422184590c721d2c39c873d0c1e1f0c0fd825714a614f4695474b804e2d9c52e8d2a8c7318e469b46e18c6e1d2a063c58d024604745f48c3b044e009c35780c70dc21d1c22c8d050f46203407a8d249bef07f45cac4b918b507f62c680591ae61d1c3c781fd172a078a278cf6f1fce12d626b8bc31239114e0308221886e025a09fc10d1aa5028e0108c3b014a02b457180650032370409a813f152a32346828049084601f470891ad0dfe08846898e3f0dce283c22980a31c1a135428784b509e1354e2768eaf1bed2efe08c80cc952f046c49bc57f126e12e43db8c5b1d1e2ecc6328c8c943f1e142258be91b82316a393c1a3033a316c6e08c8c8ba31a0c167833080371a9400d86aa86e3159c2b286b4800f008c09a800706e21bfc03f427788be15747698a970ba108063938476800b0a841d9821504ee08041c98005017a06fc6a9400587260ecc10a80051cee2efa044c36d06ae316202ac0550111285e50f8a16982f0e2460b453f809614fa574c2af15d1357636b8d5c9bef012c7834cf186a233c25d9c03317652dfe2928df6835706ac5bf4b7b882a2dea77bc43b1f51071e1c381c684bf098c12f4a8387662a0a1b0c38306c126460fb899084f30db413c4d4f804e428a1d8c3b1226117b61c985ed21c12ba60628ae898572cdc12e911294b7009c52d81e49613353c5848c3904b630aa64fc481193d0d76146835d222938b63398e2c9c270e041cd851519560f2407f8e1295570e040a88aaa9dab1b6c56647a786761e9a087c0b3021d339e1c08aaa99670e7465945b1870a16c2659c6db1f3d24162458904821f2acc06b810e97cb0d446734bd599662f94117c22f17aa08a45ec4ed1850a0f12598cb371662444a73ac50d1ce93b3628a83c7162a1de43be80ad1c1e1ddc0e6852d01a611f40964ec98a261b1a559c51515653ae639590c69d4f108464a4e9f89863452678c1811eb92b5e3768ad699c733dc2958cf0997f124c29b476b85ba3a0c0d2876a996708bc65f822719c508be117822b19650c5619d83149c9b175c72686d309e613f435d83690b9139361b2836f0d7638ae27b85c89c530cec7644e0d8b263e0213ec27d233e09da700c48b11910326009800d01912c8659081ca98930e64142851a843b087462441d38772039c0e94ded877237b26fbc4b30306135258fc0b1163d2b361c080b1159a3eb25dfc2151ac20a8413b8e31177e092a6fac35703691c5638a85f698430e046108bf69bdb148478a8e1903ad378621187849bbb0c7c54842478476091c1bc46638b22198c2a74dd78a3e1832576c6b909e62bb26e9c68f0302135a13ac06504e937260118423009645da6e3c22b01750b862ad842305c20f7a6e0c0a5007238626dcc42720a536de1c98e41099a1aec6d9c5db0a9d1d4634487508f2b011c3ca4db180ce10026d7cf831d5e42a26d6c5c50b32153a6d4cd1d1876040c5ba4da782323b326d2c5730d792c6e2118b1a867b16040258559004236940fe8da700fe0cf4792908c9b4f156478d4da58b0215647d24b79848a2de26cfc04b213e13b2291c5230d0e1b3255bc11d156d36460308f769b0f040c74f4d7f807e3f6a6bdc069039e0ca47264d798c6e04348344d779aee2dbc2068b6c9aef109c20d8cf89437286c19882049aeb0084024807e9ae704ec0d4803306e1332619d8cc88fc3069c3f04d718b2a2c023c2ca410f0a2baa6a6c04d08363532276c04b09d935be1318051123d35b62bf8bd29ad318b42ad802f045245525c4ca35137217cc51949ab971226aa633c0fd15492d5e1cd8381038a1c945ab8ac4865b0a5c2458cd281d70ecc10a82c71c4e03ac0e0800518ce00641968e0c85f30dcc1b482f89023010c40890071f992a961138aa485d7164417585be94d7028453540c3817e030a432c14910c92efe2b8919e80072b1c0018e9e9777004477b4a1797762efc50b4a1f88b211fc5df8a1e86930d248054d6586722b3a6b1c0e72285358610a82a104f9357e28f86cc96231c945884bf787022fda6a7c0d31a9d241636b89049ab31b5c6ac4d5d8a2629626acc3a71209355666b8d2f04c630ea6a7ceff161130462898c109a9716f43544d439da202723edc3a70fb5350652a8359224134fe06284749a7b1b6c7a44d3b84520c6a5fec0e717f934461cd8fc09a0702b40964cff87320f2265dc38704560712189c387062532be1cd83811c5132b60738fee99570e044734ca98762295264cc3bb1931329e79987ac994b0ef48984ca38726178c35b4ca18726438a64fc3dd19f532767558cd09937178c88c4c998c0209f263fc3bd227d31663398c4187220bf261ec41116e1308e04881ba984338ac0e14c17875e442a609c5bd0cb13046242852c981b058c7014a4b8a26292a605c51d09a530261d7907c9803363469f822f18011f3615890e68e2b1f3438a80dc980f0f0c66e4b678aba2d9a602cd8b084a35f2601c22902d509d613a80f097ff0ee489f472d8a2a0e843964bfd8772385a5fdc4a10a6d2fe61c483d497ef0e741e343278aba0c9a5f9c5c50b8e09f25f8c5430a9217ba5f6c5950ad23dac73c4865829621925edc05f1eb12f5e0238103085e01f25e8c04917a1059e3078e8f02ce07f25e9c5590b552f46010819b00fd) (ReplayFast.packedGroup 6 0x106c7b3403d98b600f4031805b00ce01946468b751a26335c00f81e8807b39c4689803d198a07845ba8ae12092335c62d81a3003e106c79841e18886416a01ecc5b007a335c7a38ce90442347482582e5087e2fa4689807916ea00dc55b4079844e00ac08381a3009a29ec03c8d330dfe1e8c0f082778d3e33d2110cc5b007a335c1108f4719d209dc1478f4316e90a3e086842d100d09de62d8f4719d200ac2048443086a2dd4689810d235a09666488d2e844311f47a38ce9005608842048443086a2dd40998d1303460134193822d952a34aa110cf4719d216540ee856904422dd40c78115101a16fc6898be915d2104c1138970844303e423e802b00e210b40d1813301023a9437f8d2b0f462d9a01ec05119d20884689843521260b946978d1d007a045c5f48277162e34aa110c05119d200ac2b4814d1a3a047c825843f17d208846958ed30e72183c49f825701e2003c1f54221887e047c737414d80a233a40228b75007a105c07c811709da46b45f486ff1a5e1e8c1388a531da634aa09fc05119d201145ba802100c6019c64681e91a25033e75d8d12818f39c4689403d80a233a401e8d25008a2dd4010842d0096031c37e8aeb00fe032e3938be8818f0144674803d1a4a01145ba80c7086a344c2168ff2818f00f4692805119d201145ba842d0ad2201c0848f4117d1011602d811b1de900f60288ce9008a2fa401e80a5022e28f4695862b018e2dd402d80cb0812025a065c05b00a233a408b803d0b0215642d587b7202e088468940c7808a2fa40288ce9022e029451e8d2b0c5615640698ae3004210bc5398ba90f721edc12b87a30c1e03d40f3822d044a1c240678d1300ce3b3a022c0d300a22b8c0228b75009610bc0848ac31b3d01160288ce9006e032c3d78d13082a11f40638cf5035a135c5e18d370a6e0112063c5810f9239b406340cb806e0144674811b00b60882063cc5b03523232028c0c71a2604fc5ba80511a0a063c69280cb1a3a18dc0a68c3b147e34bc12d825901f204545528be884b30144682813f16ea031c6898167806e114a0a6c13f16ea031c68980511a0a063c69280cb1a3a18dc21b82591f06319c082874917d21d7c7528299045234aa065c13f16ea031c68980511a0a063c69285810ab23bdc697862101961f0461d40cb827e2dd40638d1300a2341401b8437156d014609f8b7500a230ec0a68d1d023a032a0a6c051187604fc5ba80c71a2605346979093081210f45168d2517d2160431b8d5a829b014461d813f16ea031c68985870c4e05345168be9006204546ad8d25087a13c20a6c0c71a2604fc5ba8061081210847318d248197014461d802f027e2dd40638d1305ca3bdc6928d2f019603d43d187b9084a3dfa065c21f0452089c6958be908da032a028c0c71a2604fc5ba8061029a2fa4018805101f2041471b8d1c80a304fc5ba802f018e344c03080511a3a29847af8d2480a304fc5ba814d17d2014412c80d3018e344c14181f708763bdc0918d2f04f63c1c41387470f462d9c695846d07ba20a20a6c0510ac604fc5ba80c71a26089c85880fd01421ce452d860f08ba3c1c68e8ef71a5d04fe0b38d05084e0a3c69281671a0a158c010804b018e344c6a78be9029a30ec1728d1d021a04fc6e48e111a5e116422d821f1eca34aa0a6c10102990a3e0b38d050ac6008402580c71a2616042148d69051e19f45be8d2b04ae34bc8578d1c82cf008402580c71a26059c69285590b0212d47838f831a5e30ec849840908662df468e44b580421d1c30787a30e7a41bc5b3840917d23a9469541678042012c0638d13086a059c25a8c3b04b21e5437f86fd0f46183c5b381fb1a5614ec752901317d112d60638d1305ca424c68e813f1a5d059e0638d1302ce30ec172822f885a34720b3c0c71a2610d42c98071050607740698101085a34748258be90252089c195824f0ffd053612c856302ce2d9c0b58d2b043e08bc1478d251eca05346978d1d0846354a147c04b0b0210a4246860f0e790536063814d1a2508be22c846d1b9234720b3c7410e0a109c3ca40c7818e059c20d8b7482cf031c0b3840d1a09059e063840902ce00dc7ea40c782ce163402c828303ba15745ba853d1a3a031c22284b51a0a0a748258d2b049e2fa41178ed310361ce43078f0703f634bc147864312e912d60b3855d16ea14f468e844507de37dc25a455d82ce163402c80210d5e347431c8be91a9e041c18b855d1aa6095c6958a531a5d1abe01081670b1a01646a3810d1a5e13b42c786ff0dfa1e8c3078b6703f634ac12b8f388c7300840b3904b1a0a158c31c86fd0e721e0c3ca81e5141e30ec10f8459177d18e62c680590c1e3c1c0fd86af1a5e095c61d86430c1a046405280f3196a018c78e416780b234942ac874b0c722dd40108b7d1a9e059c68e46399a4a1d2c29e8d1d0c7241bc7f987388e9734942c68409083a10542078b751a3a34140638639006e025c837805b0e7230ec30786ae8c7334945f481670812103c682846b20e5059e5f4858d00b218e45ba80210e7a183c0f7848d1876095c08c80a501e2018c64681671e1e01fa39ec0210ab21bf439c87b700fa079414a85aa8c7315647f4860f202e3e0c61d453d8b1a3d3461d853d1a4a156453486e10f6e405c5f4453d9e9a30ec02d853d17d200c480b81150e72)) (q (ReplayFast.packedGroup 6 0xdc0018ce918ca32348028f890882046c68e8b7b187500ae03c8cc518b600f4692800319d200dc07a8437005633d473685791b2100ae030809702422fa408d8c3b014202642ac802b200a323409b804f06a21b9c71e87b9211a335a07ac037000633a401e8d25081210642158d131a3a01847f04079800633a401e8d2500f210642158d13172e347203cc079020a344a03cc00319d23dec6958577150e2fa403c803703e2087c01e8d2501ea3474315857f0b4d03d601e8d250afe15dc0018ce9150e2fa401b8c5b0882049c55b80971876017475f8c8c80f3116422f867908823472001c03d1a4a000c0978d130afe03d425f841900f2110468e863707e21dc47fd40f5825e000c07a8cc50aee010c01e8079088234748368d250c6e344c20c857f18b6073c6468bc3148e06643b887bf198e34cc1ec81b510d9073e0f981e91f1219cc35340a781e2073c05341e9812232fc27241a1897634ca0c7cebb19ad01e607a8078825f000c07a81051989000e07a8cc5000630ec01e8c5b16ea007c09781a11a26063c204905a831f335c5ba8d25044207a40c785991a5d08865ba8cd70096088469241a183422dd2110cd1d0c6e043483541a1807a349420e803d1a4a316c0978cd708f61c1469b87bf0fb9063e2c0804b0086096c33e83170aa62fa469584710492369a097c03d1a4a316c0d08d2b0aa618b41108d2f0af604bc689841d009a3e6c2d5412f807a34941108d2f0af60684695862d0aa6000c61d8c5b0b42063c0f485ab1a3a1efc382812e8443000c6488c3a83d310cc77941a1800630ec12c803d1a4a03d4662862103421c143df81e9210a34720f4d18320cd068601e8d2501ea331462d812f1a3a42f48338d13081201347c5412f885e04342be40f5800630ec01e8d2518b600ac07a81a11a5604bc3dc87a320de2a545f4412f96ea014466b8d2503d2344c20e8bb7009a04bc68e909d0c422fa469780a5023209d20f4c05119ae34942d0818f192207a20d0cb7500a2335c692802b0c5a2d9c3d187b9025e344c2d0818f17a615ec12c418f88123bca097c41d1ad903d60288cd71a4a03d43d187b9025e34ac316818f0342344a0c7c0651ff904be0288cd70ab20a7468e8a691a2616846c840f5a0de03d45b38be9043e34ac2388efc800700f46928003198a1564097818f16ea10dc2208d131a3a2dec7848a68831f04bc2048003198a00f46928047213a063c1168be883d334bc2bd862117a504be0018cc500a2335c01e8d2518b600ac0978d2b0c5a2d9c3d187b9007a34940cb81a18ab215fc2d4418f807a34940018cc518b600ac5b387410e0a10c43ca412f800633140288cd7007a349462d802b025e0974697859b04ae15642b78ea517d203f4050822714b6116485c83e8825f04bc5ba8047020206846958ea517d2319c84e818f0c4210740068d2f1f4e344a0d0c62d16ce08a43ae412f80a2335c01b818f17d204bc0cbce511a25063e2ac80fd0142319c1138a5b0c5a11647c88d2a825f15fc2ac8ea51a5618b48a98b66800700f46928c5b0aee000c0008025003e2fa45ba812f19ae3e0c3a68771020a344c5bd8d1d08823ee2097c5770086034c1418ae100be2c4c7e58fd11a2634ac2cd862d1a5e0974423812f0f9610243b88f92800715dc02180d3050600f46928ae100062dd40c7805f16263f44689859b00a634bc310825d025e10247c98b450f222fa43e38fcb108e34aa097c67916c22ef4097829d093a20444dd418f80062dd42bb803d1a4a335c7c187470e9a1c343b881051a262dec68e8441053a19e47dc8d2b08b22fa407e80a11b8d04162bb84d8800715dc021803d1a4a316c080806f0342065c67a8c8d0006335c7c1874d0e0a15ac2234003863e3e1403482050416344c12b8579083a000a037c06f0812041468984331af23472082c06f081242a437e8e8f1b5e335c080807101a60a0c76b902316f634ac6978d1d169617142cd84690c7e0924303812911be12b2037d0a90dfa3a3c6d78cd7020219e47288d131dae2dec69584691a3900f60378ce9007a344c21a903f19ae014403cd05b198900f60378ce9007a30ec62d81051a3a412c21f8be9004a063c406867916ea01e4662418fa0962fa405080fd087e15a422c84691a56371c3858e690e9e211c6974105807a30ec029806f19d215a462d8105031e3a5462d806f19d200f461d8053020a063c01e806f08fa04c45ba828f19d1063e1f78ae10812110c5ba801f0b12068c66b807b0dfe1bf43d18e8f07ea0fcc29d8bc300d23ca48248cf5201e331207fc4171b0d01be01e8c3b0ad2316c0378b75031e00dc22187a51a2634bc0298585018e412c0938be9012e0094050805d191a2f0c09b86f2818f30ec0c78d130ad2110c3d28d2f1a3a104c79e87910f8e031c5f480ff14d621346aa805f17d9031e6978ea506ee34ac6aa85c280df00f462d801f034601bc61d8569018e193c825843f0e9e1f645f48d2f1a26106c81240c7987601c468e8da9085a031c0f0c04700f61bf47478ebb2046335c78f8d2e80df316c0d1801f007a30ec023807100de323403580691a26335c20d81e11b52408475d41e18ad2412c21f874f17d24094697406f98b6068c00f803d00e2058c0d9807103c201bc2c9843510d2293c11741e19876011c038859500da293c6898bc31b52) (ReplayFast.packedGroup 6 0x15dc00e8b750056102400f8d130afe000c0208ae1027601740d48e73013e008466b809303e207cc17980f91d820b9c1bc83291af62a4461d8257158d008600e8b750056000c09d81a91cc234cc2aa805d0812007c2a08d12803f00745ba84370055007600f8d25007a323400e8d1300d639c200ec003003e34940108cc5208233d45708041007a32341358cd70096069c0a28ae30836010c61d8dc11c322fa404f801d00e61ba43f090b30dfe1bf4260870d0c1e3cac18483050272416c836843f08b2347408480bb070e083c1b140438042331400f8d2515c2000c020803d191a09ac66b858d0836410467a81a70cba34bc2c7804319d20d0c5278be91a3a007407f404383de0404850874c807b000c00f8d25004233148208cf5034e01c40b181b9007a135c5e1886c807b000c00f8d250ad2010421a83ea8043007c692803d1a2610d481f8cd7004204fc73140219876007c692803d1a2640fc66b805119d2164c0108a4f1a39008600f8d25007a344c81f8cd700a233a4010842d20521914697403d883601341f78021007a32345e1819d1ec601fa01ec05519ae000c00f8d25083601340218459004201c4020813b1e5201a467a8019034e29bc01e809f0dfe1bf43808d330e1a1e8c388871b208e10fc68e806f187636a407f81e101ba123c29d8ce905120792037cf471b8233a45f48b5520850156001801f1a4a15a402080551a3a10fc1f540558042007c02a8d2480870084001801f1a4a15a4020902707d2344c21f8d1d0086335c02ac58d01fe053461d40438006007c6928041204e344c14d8d33007a33d42b483e908123ca46468bc3033a01347b18d74807b15840108a6f05be41fa00fc0030056102400f8cd7007a344c2bf8043053634cc02a8cc509b61ea40d3819d0f6e33d46468e8f00d20c7c72d84ca80ab41b4021c01f19ae00f4689802b081201c400183e100aa34740218cc5039e0bb4032806919ea30ec6d48c8d16f63a6c6414043803e335c01e8d130afe008407f8c3b00ca010c5318ce880ab00ac204800308d611a45f48d2b00aa33140378a6c80ab00ac1f0801f19ae01c40018041039e0bb400a80690372056200fc02b0812000c2c08055003e1bfc37e87a31d1e01d4074843308d611a46898be91a5631947698c8d03563312074c02b00ea0f8402a800301d20bb466240e99a3a007c38287bf0b0200ac20480f517a501d600f87050f7e00ac2048003053634cc2aa908c803f012c01584090006007c662802100fe01be0ca819d191a0104729401f80aa007c0014055805610240018cf500de0cf46748cc501d201d45f4823f226a34cc2aa8055191a37040d0840900e236a482940e98b0200ac20480030dfa1c1430787bf188a3f8c6468d3302762d4203ac01d081229c2037c02b081233d4001807517d201bc66b8581067a14fc66287051cfa03a2037c01d0056102401e8d13009a427466281cf00ca01a461d8c8d033601ba03ac02b0812000c07d8075007b01b401e40fb99ea335c19e8cc51cfa3f2c6998d2b0aaa18b402a8b59191a370461d40759a2633d403a8d2f192203ea0e7c04319d200f4689804d0afe00ac204800315c215dc1768cf500ea34bc0e78be9003a041c76b807d1a561c148cf87bf1fc634cc14d91350cc2197c23282470bca1b2c139860c839f01c401585a5089e0686235906c81f730ec0808d130afe01c401584090b4a000c0d3844f010211ac382829b01d31efc7f18d3280eb15fc01584090006069c03a87b70f7e3a3c3828c651e7a01cc64680791875010e0218f011a5d010e01e8d130afe01c401584090b4a000c0208ae1089e010c67a81ed198a06845f480e9191a06746328e9b1ae903a60018041027623c418f820504ae03a407d8c3a834300ac204800308d60a6c69987a909b61edc3938e8f020b3cf461d40438006069c26d8cc50aee2a1c7408be91a5600743ef403d8056102457084331a3a00f4697857b0c3e010c6749075198a00845e987bf0e0a2f5c61d826d08cd01e66e08be8808700ac2198d1d007a168420482831af2000c02081a7033a33d4646813b11e20c7c00c8edd041a03a48a4403d805610cc68e85a10812000c01e8cf51e0233a46bc819d191a23c418f836b1dba32c470b403d805610cc68e840900062b840d38d7919d241d46628559004240bc695862b14da16bc5f487b90f7e1e8c38281e717a20b4c646813b20ed00ae001804110f2391c1f5401f8aee0bb2001c00319d200f46928c5b15c200ac5ba843100f2344c0828cf5025e007c662804307ae41d46998cd70aaa3e7200fc03d1a4a000c67480791a2604bc0158b750862316c2ac801f1f3a335a00fc03d1a4a00ac5ba8559000633a403c8d13020a33d40978c5b034610c400f8f8500da32340d98f0110d2119c0248d2f086609b468e8da920ad04be2c0857b19ae34bc0368f00820b01e4689803d1a4a00ac5ba8431000633a462d8105198a0cf4736876b19ae15ec1818d2f04de3912082c03d1a4a00ac5ba80791a2610c462d8ae120ea335c2c0847b0e0a1efc78885af1a5642f468e80f58c6634da03ccc5b00562dd401e8d250862013403c8cf51f1e2e4203cc03d1a4a316c0158b7500f2331402183d7034101e60d184da805701e4662802b1a2600f4692857f01ea156462d8e6d19ea3c2c01e8d250afe))))) (q (q (q (q (ReplayFast.packedGroup 6 0x34940018d050876344c54b810480b3001c69280031a0a246c30f8d1d00af049c21d8045926e344a021c0071a4a000c52f8d048057000c68280331729001e0018d05000e335c0218b75008a015c662805119d200ac62d8059035e018c7ac809b171601840908d1d1a262fa475d8f191481018e0038cd700ae33140288ce900862dd40158c5b00b206bc02280031a0a111421e8d1d1a263aec3c787d11c7e34ac5078a4108b22fa40908c4c80b300ac62d8057198a01140218b75000e335c0018d0519ea016421e8d130f9207f46464059800e335c67a802b18b601140218b750e7e40ac64640578056316c0018d05009339f400f404580862dd40018d05081210347b78d128087000c682801f04ee001c66b80031a0a008c02180450e9a1c145384045800e335c0018d050046011402c878a808b0114662800719ae012c0018d050046015c6898063191a01ac73284b71a3a34cc034853b0ab607ec695804905ee2e52034c0031a0a0f7c25c845b08ba316c695846f17d1018e02b8d13008a33140038cd70096000c682802306163d2c3cc81f90b0e0f7c12b8d2f14a634ac54e845b17d234741a182e519d229d461d4057800e335c0018d050046015c3cb80598e0e29c200bc063014e005a02bc007031d012612b800719ae40f45298b0719d101160038cd70096000c68280230ac6010c2258c5b008a1bfc37e8e3f0f463a3c0b581e7206a087c16a82db0092347402b82e5019d015e6998567043e000c6828a0f08b23a3c307800719ae0144674856315c630ec02b80831a562a7411285cd17d204945a08e651a26163449f81e31c3a098425787750cb5015e66b8d2f1aaa40b2024c0031a0a283c22c800719ae0144674804b00461e1458d8be91a5600e47b28b791a5e40a461d4045800e335c0018d050086008c53840438006109c6824007800e316c015c00309723412010c06d1fb500766498d2e800f001c25f801d16ea00cc7eb8bc30352394a00ec0211a3a000c6828ae100e2008c211801d191a01240158cc5208235fc73e8cf500ca34cc0cd8da90abe01ec37f8e3f07be116c22e8d2b1f962fa2015c01d191a008468e8043005633d2021c0031a0a158c024842300462f446f086ff0e022fa471f87a30e362c6c1ef81e51a56116410f8f651a6e34bc3118043020614ac248404380063414011856303ca087c21183df08b22c6c6958f651a5e00e461d8f471f0e33a407c80a2803b001c25f859500d200742038d12803b2b840348d7f198a3ca467a85951546000c68280211a3a108c03883ef009a287c61d8449003900860038595000634140218b750046008420484391a262f0c0268f2900d233d410581a7060601fc37e87031d1e07441a28d37078633a47a38f1f18763cf4697402180862dd40018d05000e12fc3fa8d13082216541958d2b15c22f0c7948069154633d46bf8021034e331461d8a6d00f1010e00384bf088a3f5c39f8bc2800f001c015c0031a0a1a7c00fc4b71a65007668e810301a6000c682842300e20112003c5950006341467a801d16ea001c00f8c3b005634746d4842300860116403813105523ffc13789211a56186469740438006341421180470046119c5518d13191a066c7b3402b803e30ec003801d16ea33d42ca802108ce2a8c1038d13191a066c0018d05082224745f28868804333d40cb8595065634ac0018d05004610440108ce904de193c7568d2f0b7e331479e85670f1e0d1c69940218006341420880230f2a1bfc37e87a31d1e300c79e8cc5212234ba00fc007003a2dd42ca80031a0a2b840328f47192235fc6748d2f198a007c68e82e50656344c6958411009a16146018e9107ed007e6488d2f000634140118423021a46b40cb4007803a2dd467a80031a0a2b84204801f1a2610e40368e3d1a3a35fc18181a7198a00847a38ce9145a04345f48db91b8200e437e8c8d03721c74024800702dd00860018d0516ea069c68e8da91b721c0c72e8d370a5613ba00fc01d16ea01342048cf5000634141f987970e0e12dc5378d331cfa331200ec05f006639e412b801d0e7e04ec5d98409087a006407c80e11a26027c61d80531ea60fca00ec05f1cf2095c2ca8b0107662b848018cc5006633d40018d05191a0cc40cf82cd0032027c00e8409088a10f468e8d1300ae007c61d8f47014a33a45168be8803f000c68283f30f1e1e443c98e3f0e26397450780dd090a13ba00ec0031a0a065c1f7840d09ae2472001cae10006010400e8b75003e344c0108d250ad2110c40690471a6600ac66b8595200603dc5ed805f04122c046628d1d19ea026439f83491ba60b7c2098bc313b100ae00180211a4a00745ba8443003e344c0fb80590b1a1cfc6468bc3005633a40228bb9018e35545c581af07f233d43cb830b03fd00ae00f80030042349400e8b7508861cfc5e184d7191a01446629041132233d2010c01d16ea00ac2208d1d003e344c0108cc500861dc43df8bb719d21564204857f00de335c6498bb51a5d01be01580430ee21efc0108cc50ab20156204908c80870084662801d16ea00ac2208d1d0812007c689857f000631945bd8c8d18762ecc08d811519d21b845f4403d9dc6344a010c003004239f469940218056102400f8d130afe00745ba8021191a31943b887bf088234746638c5f0c6e34ac73f8ce88043) (ReplayFast.packedGroup 6 0x96e266850684b3141c367420b84162faa11bc23714161b5c5064249899a0344124873684ab13346db8e41151e1a14367400b82de1c7c00542498cfe2a3a123c6dd146508f62f48db2846f1b7436d8a38845f167c34b410f890a043a02bc6a50d56015c175422d8d4a006c46c86aa840b0e7410240518be60142112c359054d08867559138841b08dc11e8378841702cc058897a84130e741cd88ce840f0e6c1cc889e83c70e2c0f1420587322702085c39d159903f65ab8e1301fa042c78241ff9c162bd20fec5cb006107ee87381f98c9a14da0fbc39d051a381c52c41f18a4203ea0f7c28d0732334a0f6c5971e5e1bd20f4c3a90d5a383c70583110ed9079e65387b483cb0ea458a87451e75078e15690de835716740d541e1872617741f28f2d0ae61ada0edc6a50d52195433581d18b6619d20e7c2ab21cd06ae20386e500ce076a0d0c689076e13ec0cf8eed1cf617f42fc86751c4a153a0cfc2cf124d066e33686f50ce60d5c33a81978d161a920c7caf70dea0e4433984f509e6177c2eb8aed0a0e0db433286cd0bfa19d20c2c68b0d02153a0b6c2850f4d05ae5f88f2e82bb0e040b68519164105662fc8e4c829b17a435e40cf8732033a09fcab903ad04e62fe85228233038c08c412fa286043408cc0df00310436071818481270d2c04941098db60f1a083c655020b19ac2fd4103893214242f08e470a6a13f455f8f4105910406263878881ff14245e740fb8a1614ca07bceef09a61a2c77940f588fa1f92078c381068203a67cc8a5081bb0b1c57e40db852e2b9a067c28b15cd032e1c48eb6818f0e443398aee814f26ec06b88c8814b0e74356820f06fe2b5a051ce0f1c1630aa04fc28d0dba32aa049c2c718810206608807b9c7616c203cc2150546320203ac50b0d7901ce4a486db127901be2f1865480d30d540ad40658242086c0554063842a0a0202dc36d1c650166245913c80af16440548fc880a30e9c70d4049892e04ca022c50b094a14d2021c521007b142c29a403b841e099a018c0b9156228ea017c3a7120900b60588bea805738f4727401f871a30a200ec50d0d79001e32b85c50cb1000e02780a10dd500060038d250006341421280070006000448d845100022dd400e8d13009a010a00ec01d19d2001c692812f000634140038d250aae3e940038d25000634140008b75096e34cc00e8ce9003e30ec08f8067005600b45f48073032a069c0ce81a319ea323462d82f11f0a04ec66b848d04ae03c4007815c805b0074674800116ea001c6928a311e6e2e8466b402b800634140038feb1a49007e0038d250006341425b8d330aae3c6c0008b75000e34940018d05008e12e462d8f8d14ee2fa40ca81a7033a00e467a82551919007600080031236001c228800116ea000c6828023003e1efc38287951876001c69287b91c7e184422c87a3003a2a746018be9198a046401d8ec6803b007466b800116ea000c6828023003e1efc3828795187601940038d250f6e3a3c48d8d2b005a128c31f8d2f0af6295c68984b7097234cc62d856d0056041c5f48ec31b82140a016cd2b003a335c0008b7500063414011801f0f7e1c143ca8c3b00ca001c69287b91c7e184422c84b7097234cc62d856d005603e408384ad17d2029476180391bda03c2015c01f0f72000c68284b918b600045ba80230f7e1c143ca8c3b0f4602046dc872719ea2fa417690b11989007e0038d25000634147bf8d2f003e34ac31685ae803f001c001800112361144226801d19ae166c03684070c7e42bc06d827304fd00760018d05000e34942ab908d00022dd40018d05000e349402587b70f7e183c3828f8314ee14fc0658c3a8003001c69280031a0a007c66b908b000234740038d25003e335c2c0802e80030004695801d19d2007c66b8051198a00d40038d250b02000c682863714ca29845f48c3b022a092476f4001800e349400f8cd70b020074674891b000634142ab862d0b562d643dc87b7187638fc02d8a9d17d2405c08a80a51a2610ec68e87d700023d1448f401f803a33a448d80071a4a000c6828ae100be00b42bc857f1a2610ec68e802b006234ac22d8d3b198a3f442ba801e8063001c692802d0af634bc0018d05096e34cc3358504805b007467480031a0a001c6928557005a188431b8d2f1a3a3bdc017803c805b000c68280071a4a00b42ab85ab005e34745328be9192a1ee471f87a308b212dc25c8d3318b601a4662816b03ce087c16984c8805f000c68287b90f6e3a3c48d843b1a2612dc25c8c651a66316c64681a91ae604ec7308cc4805b000c682802f198a00b40248c5a803b000c68280071a4a155c0188d2b008a3474315845b003a3a9c532802d005e2fa462d8cc5047e44d400f401d800e34942c0857b003a335a022c91b000e349400180571a0900c60038d25000634140188d2f00b234740938ef7008901667bd8cc5006234bc6498cd7000e34942c080031a0a007c32085c50006341401780071a4a15b407a80031a0a001c6928557192a299422c8be9048a17ba018c0031a0a3dec662802f000e34942ab857b00b232542d584590f721edc3d18e8f1cd205ac10f80631a3a29945f480310242356c5a08c3b1e7a35bc6898cd70b422c0479f8209076612dc25c82571a66316c2fb856d035e35cc2e0854f0cc20cc2031c91b000e)) (q (ReplayFast.packedGroup 6 0x5761d0815c852b0a5406dc0f901b50c861908afa860b0c141a2403b851200ea065c3ab019501a61ac806880f3174c03c4017802e24a20cfc683033d0086725802084bf1ab412f4489870e2c7a23dc19510c903ae1c780ea88e70e641cd88a088e30e641ce882e88df28ec4b4446d940e120c4fe446b89d621d209bc137000511a628a88b688cb083c1fe445f87320a14594445389d621aa228cd591411112e2518c1287fb0e1c1608eb887f7280436b8a02852b25a4143829513490ab62f98a06853f280414a896685233da44d340db852e29141488946802f036c14f801701b60ab486a801701b60e2e48c836f055a0e2c74e43d597ca2bea00bc0db0762005c2ee83d48643119c190831f09ad09361fd85b704990f561a2882b10c2356442f424d8d16168a0d2c6790f1a09320a1c37302863b020c1c4f509e6134a077c2170155005e06d829f01b6060c04e84cd0306036c1c5835503ae005c64d85e3194613d42798c810cd61a7c26882190a9e1664329401781b60e2c0eb8183002e1a7c35c86b709ea13cc18b85db09a240ec0d282e6802f036c1c581d706b20d54266818321be1a8433583d501e61dbc07781bd075e41ec00b8abb1d62135c2a783fd1d810f5606d838b0bba14a425683050306437c57d84cd07aa0dbc585844a83af1a040eb42cf9196035c4de42639d562ce20d2c2cf06da0f520c1c0db07620e2c29482ad0306177430680f3095a0c1413181a508a216dc6db845305bf1adc16f86a488a713dc33586b115120b9a228c2ad076218340d285dd095a13342fa85bf0b26346467d8d0907db10344d54263860a0ec4306834f06b22bec6678bc51a32098c275887283af1a2c34d823d0d6d060e06d83af0716060c1e941a5899a1aa47d9868b030a08f46db82191c55060e06d87d3075e14940de82ad071614a41a783551812075c0c185dd099a01a40778017095a0c141f6907b19f6314c25e8d1a832306445ad81a516d5112e68b8cfb199e337c3de8c328893113c22480a907d9111e0c286a884eb09442b8824a821f122c24289b481b7043c13a80db099a328c335843705ef211436d8860821f09d408785d30bba01e422382f7134222dc54c845085ef09d42ee810f088e144c65084f709ea174c03c84cd0bc6112c777914b0cee061417b82190b9217c436487e70e4a11464fe85b1139d112e275887a888f09d42668ca30cd610dc504810f84ea036c36d85d30bba133465180790cd610dc22389bd0516289c08788ca888f036c13a84cd194619ac21b8ca109ea199c2e986db2296278c21ece2913e910de09c81590a9d09d606d8275086b2114217c6dd10bd09d62ee80db04ea0c1429484ad085e10ce50386d7141110be6529133082d09d606d86db0dba28dc06d86dd0a5212b41828ca52266029c13a43a38746349a0c3c5291525036e0c385d30bba036a153c4831ab1036e153852901b60cf45494421891227da20bc0f3071230ca1f9c48b140d0e261c488b681b70fcc06d44159df2394a1fac2190a9d0d0611e86f481b7036c0c385d3054f14a425683451a3d036e0c385d3054e036c07e8381030e0fd48998ae51c4e0d041e4829711190d061ce839711650a9e0c385d301b603f41c081870682105415383c9073a0e5c45180c71135105606d818707eb38b43bd872515b203f446042d5873a0e644de40db81b6174c0c340db830e03746528e2d0702036c289839d05aa0cb43d68a8d1449036e5138a3713ea0e5c06d43f39c5a061a16dc50d08e5061e0c38845030e20d41be8cd10e461c94705877b0f5a0b2441f86930d1e2184289839d17ee14b436383c9067211f42f882830c4e076c42f418785b6061c1f988b719a2145439187251c1e1eb4559852d1342122c03c8a0687e7061c16d8ca5141202042ee89fc85b7061c4e742a7851633fa0c3c187090a0a9c07e85dd11810a9e16d8ca5054e0e742ee8485060a01e40a889b10516339a153c5dd054d0b6e24283f4830f0fcc0c380fd1d0e1dec3d682c90a5a22bc28986931195061e1f982db030e144c1fcc52d07ef3a1c3d64187994a3344392877b059227d434781871eae0c5c1fd8db687e703f445383f70f5a0fca1fbc72515b20fd62ee89da87e714b428983f1994a278a1f0c6e30e150f7e743883485b70b6c274884c85b70f7c2ee82da87bf14a42ee834287af33444e743a3881e34521c4c0d7134105fe26a84d102fe3e9a1bbccd113a90dae0a88c2081ef05ec29280f684ef121413b434986920dac2078c3c86d7342c2148b6e869333e467e841d16d90d1e01b8041036505361c9867102990d1642f848310a50d0e2548d1e86830a5c14588a0867b122c2428a008657374c7288cf082130e743d587b316761dfc08440dd86960372193c283159e20aa18bc4f520110c462e4854e86131a54348854e860b122c2428a2486070e7417bc3a707450bce76080aa85db3d3c3538e6305cf16dc2dd854e85bf1a0411e42db89123c0a16ac513182214b42458a24859f12c433242c986fa3322153c485144d0a8e24289fc851f0d4c5fa86730dea439c1208f5084ff00fc12942778a2a1bec559427581e630ca139c9330dae24d2137c033171909b64c486d7131509ae60f8c1b0d82307203cc3930bc601e465142678db628d2130c6011c9a44ac279858b0d0a19fc12c86751c49) (ReplayFast.packedGroup 6 0x5ac47e41ab8356219c36a416b82d600bc22981d5097a077228ccd5d0ec227aa0eec1dd065b137450241d588a612f4017832d14120754422432d805e174c42289690dea083c143832c897b0ebc88b4489a28e2812196c5cb09110bf61c089e30a260bf2017c02f11f90bf64f181f713c100be01788ee85971b7436d89c4846b144c0fb402f805e05ae2ad818f072219cc35b80d1161a05aa017c02f0596139411a82cb05fa114c0ee8e2d07320e0451b828d07921df43bb8a27146a14443da42fd8596144c1c081f712590b2e2e982358782114c16582fd0dba1b6c29a8af70dea0dfc142820f0a1a172c11a8a2e85fb0bf41c081dd065a12f44c689811316120c28881ee897b312426e8a2a865b0d5c3398391073200744c385cb050a083c22f8ce70ef605143a985a885fb0774289838103ee137451942cb85960e4456d86db0dea172c4c38031144d0b2e22985d50ce60d5c69a8b1d1e6a341c1658a4d12f10b2e1cc8285097a339a0eec5c302aa170c0bd808b036500be01780cf89ba005a017c4530782033c3098295005e20ac36e81dd102a117c3bc8e0b1aba20e4119cca50bf107761ab867307220e6436e838119ce0f240a287790ef60bfc17e8e0b0e4a1d4c0ee82cb1aba3cec11980d10e6e1bd434285c50ae2153a119c8210742083c42c85b5046500be0678453005e263c24583c10c260a5436e832d070232cc28c432d8ce60e441ab832c8a33252416a8acc865b034458686f503fb3d94355402f87321b741968acd005e14444948ca5130d033e22980cf03fa20b406e882283fb033c22988350ce60e441ab83990782037414a881f041e146458686f503fa215a28cc3810a32218c5948ce70d5a1de40a28a7d0ed903760cd85f8819f114c06780dd131d042e36d810a81bb03742fc43f18db613a44d740dd8336329406e8947138a3ebc76a40cf88a6033c2fb86db07e217e626e89288bef1be44a940cf819e2bdc28680cd0dea172c36d867306ae0a2c1e085f70bf2063c15c897f01662f622fcc98d163a13a44bb45f7841e12222f2c031145d033e06786f90bca24a427189850ce60d5c2ea8b1d12dd17960cd8984865b1b741c0832c8403127406285e504022ba201cc039006604a2008c011001a064a2f4c11f1fdd1746621819d16b517365d38419173514be0078b3e811b0234297457f9e5a15fa1e2c3810789170e8a081750231167e1c3820f08be1de40f480b7870e1de43bd8e0f0e4a2cdc59e8f3b0386013c05b80af001515062a0859f04f517061a8872082b314342f086b50cd62b6c1b28e4702b2141c58c854e8af715ec20145bb8bae177c33a81850961041e154850d0bc2127472381070d69157e1aa838d17ea19cc2af45b58b960072278c35109e116c6660874f197916ae111876c81d30e5c1bf80e8878b0f14588877a892f024424b812a8b532b2411945a7829e000a2cec1451be9002e0a3800a8b37340c0e24259993a072a10ec3bb1c8e096461483670b362a3c10e854e8b3719ac3e242598a92181412c42db8bce0b6a2c5c091037103de07b91408a8305642c5912b09e6058216fc2a1042a0b7a278c18103710cc60bd81b8832f0e4c0cb41ff83fe13c216fcd630a8100660428018832f065c16f42558776095213ac4d7062e36b435d4141872606f40a0415382a6055400c425b8d120eec15082150ba20cc45478367059a09d212ac25509e64494368860304b50ede1db86891cf60d4427d84f30c0a180c0cf854f0ce21cec35a43418cda19cc1ab8197068115f627a85db047a1ac412d866481470e74391872501462b121ffc57d07fd163651d8723073a35943cf43158cf60c52052c28506760b040524589854238c22c3c5870c4a3aa22c3cce50c6a348a2c0c33b1d0a07b22bfd06d04a515f66d8857b8b32394413d457593fe1b74514410f821e20a22b7c5d30ac115ae41e80b112b912d610d8018877b1bd433983910ba60d5425a8bf484932664018896282cb0e6c0b241ed86fe0e64768414184920ef406887371e3a07b47ba81411575158e053882c8ac30e4433986f506960b1c54d455f896a1bd214ac295102515760ac8ca1194613cc266825b0cd61b342fe854e8ab70ef41c7c38f0ce61bd426685db15d913b610d84ec8aab23d422f88e28aa7259422f899a8a830ee42a0437386e60da417e41d5805e281a049c673012503960ea80e5025115060738b2f03a50cbe3548331065e16cc55144af8a2228d2003c44b095e001c2ef8675030a19ac350435f8b9e0a4c1af451b8a2628221afc37f0a360d7c11a453f8ade15cc7e344b18962249a29ec4d9111d14ee0668e668a6b14d44b686dd131914d636d86d712d5146636d86dd10c5141640c86db1041140e1ce8fc089e3382c7078b3d1662058c56944ed87663ada257c5ff095d13ae27586db0dba2342275c8b90dae22ea272c6db0dba28da26dc7b5140d03ae1a580ea89b31b5c46444d58906232213ac0bd04e9132e2418485105908d651d80b9046913263959138898f0e9c3568eea89831a3c1a78d4a8977144c46544b7871a19cc37a85d317f20d5425ac36d153509462538d1e83d702f411e8251049e086476081eb0a9d12be2da865689230c4c468448d8166469a1d0c0b301722082151c2a310890d76167886083af0e4c0eb41f78db207da1a2c6d906b9))) (q (q (ReplayFast.packedGroup 6 0x245c0aa896913d228142638ad082ab44fc1b28ada8077146c0aa914301a6268450483a7055a1b1c3f4875912d200ec50341558a3600bc4d08155228244fc069839514120ab436387e70fd21d640cd4155941226840aa87e70fd21c943ac8517015a063c069819b92d2131c01d89ea831f125c05f41558a36146452c8a3281972afc06182cd076a170205fc4e913f1024e3b08a0480370b4c00d8312803b2bdc27c84f315f21bd433986a50d5602a47b28c27003a192c25b401d97e217bc2a685c701961a5a00dc0bf037a086c229867306ae02fc00e819b00362c7426e8972803b02fc00e84dd1305007622980930a2a02fc0c7896902aa07444af85150a5a11f41c0839b0cda19cc2298357017e0e4412b80250e461de47028f3b07920514056828318b20bfc1b9836d046a0b6c286801d05ce09f42ec905b1e1a06141768474846b238428a81e78f6a25e20e8c98d15f21ed44c041558736114c28a87ab0f5a383c39281cb1c0a058c2ce40bf817e0e4422983570ce6074435b86ab0b2218f43258279153502fe05f8155046a079a128c4dd119908d657c888d06be23020f3caf902aa02fc10d818f117244dc0f388b4831f2d24229415582aa0e4422983570ce6066c2b0818f03a21adc1a085d70d56198c54d422d8c02150436741d1872219cc35c84f50d6e1a8c54f81d082ab08b410d845301260d5c12b8235146e0944487409386ae0e440aa809284a31ab4229835707360dfc01287230ef23eb47b991570792088c0a28c59057e1dd41b187ed0e6a1e241878e02804b03f41cd8024846b0e6c1498fc119ce1de40a28234845b086c28a845306ae13742748251058e08b47048a0b13f60b9c5008a3b0e4a1eb426d42e78cda19cc1c882db003a17640c282e70d4d0b1e28a9139227a1c8c2428af715f213d42798a2f0f9e28a2116c863045a216c57b8a3b09ea13cc398425188a614540f3805904a2382457c89fc84a32be4429422d95f2215a10dc3bb08a60d5c3398af7043a1bd427981fd0da5070650b8250837b02fc4494187903213741d8885a82fb02cc058889082ab0b1c0be8153038213b205fc453030e01941ab81d302ee05c45fe84fd1ac60ee407381bd037605540a98379043602fc05582a905d2049411686a50dca1122032c1d302ee05c45fe84fd1ac6039c1dc808b157201941bc42e985ea0ba2138c2710ca1061e57c867308a60d5c0c38305163a20220c3c67308a60d5c2948187163a0d0a228c0b30ad5038639787251ee502fe10d80e108ae02fc05543fb960209ea16dc5430a8a0b6a0face9903e90fc628984ae877f18b4470438f9d2e24b21bcc4b516590d4e2108842835701ac0d543418a8e150c34b431389ba00860108313002e0aac229835301390c4e2af802085f7058c2c541978042114c1a98673032e157a165c4550a9d00660458018806300c446541379b8206e2018c5f31191008605780210596281409b845306ae0e4433985d30d6e2c742e5803109d225ca09bc13714460b2e010819b08a50926624881c846f16f4048844f0d521b940db41378baa0086057802f026e0b2c010823714162be437a85750b9600c44c4810906ae114a010caf908a609241d283570cda0e443398af70dea0d0401085eb0d5613e42e58bf1077e14d42b2854f041e171c1bc82bf05f61b6c2f242fb9402284c05c86ad070e1cac0e2424986ae092427542cb8dba281457c845306ae1b5c36e8673068217ac4b6831307f5092633985ea826f04dc49442359c1e2a2c7014137826e24b20e1c38119ce32ac1e48145142e1de40488e0f181a06da09bc0af005e04dc57c81c30a2a114c1ab86730bd60e0404f81f70906289a0e1c16b08a60d5c14683990ce617ac25d8f9482d7120c4604137815e2be4236845306ae19cc2f58450821f0e0411a40c79c021ff2005c04f001502be057898e8093024402440af88a602bc147855e816f132c08740af88a600bc05780b706ae174c08480c70596269436b89a6818f220c4d08e2d0ba626ec1cd851501f204dc3d587ad1c1e1c9470181cd018e381209bc7b5136104263398af7071e1bd426684f306da176c2be85070d46163c36640b7805e114c44e80b7015d031e79d814f026d02de1ab8673016e031c0c78b1d07e213a44ce40c78dea172c1c886730d7214341ab81090dba0b2c4a389b5018e17ac51d82490eae26fa084c3910ce61ae42868357127a26944cf86d71476269c39180c70bd6383c54240b78ce60e4405b8b25033615840c789a309ba26cc4e0894505f6265a05bc0f9032a26840b584dd016e070c0108109128e26d44cc89c505f702e40f240218ce60e441ab82c71ba61a3c6788b4305f600843534109870214542ad89411276252408487b48ab70e6c688835f0ef226dc0128992838719cc1c8801d0bce17640e1448d828a339a05bc39b138226fc4a28d110ef2009405b41c387360d5c33681850d4e153c2c984d702c6380c707877907020f24479829311a505ae339835715f217ac26e89bf128a0d7c4d940af819e114c06e80ae82d3209436d882e815f0a5415c8af70a1a03345ec848d128202c441440258a2a383c59d8e03039a2c5461081690b4d002e1c38fad015e070c012800a805f00bc60b816b131d00be0b5802f134112f62458733079907764f086d713c5075624589e082d7) (ReplayFast.packedGroup 6 0xe041e48f05003632ec1118227015a11f40768bcd05ae1bb405181891595009600180d3037a14541cd8f05039a1cbc70787250ef2381474981450672016401280c7014a11f411b814f12f1029628a839b039a1cbc7078779018e1eac0f38984804b1454069839b039a383c3d5872f003602940f3898512a6098401288e2814b1c9400d8a3b19a2276a02cc51501a60e6c0e6872f0e4a383c3bc8059014a031e392845f19a202ba02cc51501a60e6c0e6872f00b21c94052c01b19a2254a02cc39b0a2a034c0e68e0f0ef21cbc3928735020e0162051c4770fe62bca02ccf3b07360e041e482231a223a4c70281db05ae0d8c356821d146d000e01d800300b2029405180590076000c00d80c701fa214c41a824902160984415410b8a2a0c141fc40c7819a1ff40be8bea8147016401d80030146029615184690a5a1eb4392812e80b302940ac8058814b016401d8003014611a445b884512d2282489e913908fa10843918e0b222617c42de85e10ca1028e01d80030146224c07e881c8147000c00d80c701fa218441a80fd014a20fc1a880fd07360e0466881510e46028c1938ce6818f00ec063810b1195031e01d80030ff9016600180c712d200ec2348058818f05e400181bf0076224c06387fd0df244f444e8511033505e601d800302f211a44b48059940e01644224179800600ec0bc81bf81fa217c07e801b103a03f41cd8fc107be1dea0bcc01b018e229c25d83f882df3c14473825d1a79053e23f8970828f26c40fb8a268007000c48a41018076221a065c01b031e1c943d680ca81b314544e78cd10e46383c7058a0513420e946ae81cb037e2822065c46d0a59002e7078e0b02022cf2004c72507ad000e07c8195037a000c309800b0196002406c4025832a03e4309800987020e6c28a8cd102a21c8c0518ce71c1e009470181cd09ba0a6402780090eb5036666887250ef60b2447181a112bd032e00d89528017032c00540a5814a0b24012877881970e04309839b0a2a03e40ca8cd102a21c8c3928ce71c1e1dec14182851c06073416484dd02de032c2aa81a11329032e0bc892e801703640ca801b09d213740a3800b0b3e14542968613015e0aa406580b90b1a07944e340cb88fa0e0407c819513ae032c04887230b35051e00d8147015e31244ed414780360aa40e840d988b2184c1cd851501f213a40e2845f050a1de46558ce7091e383c0a3814f0f3a380c0e6804f01b21b9a0e2c107015d032e70780250389002e1cd85150f561eb40658e0f0e4a380c00581cc83a305e4481416f9c16013c35686c70d8a160c0e8876d02de07a4162824283a308441098714838b0e6c28a8e0303a607320b7c6ad03d21db4161816e800706f400181c503a2261428a8cd10e4a1eb40f341d1837a000c49681c507360a4c55541c58702006c0e2895112ae120c0e888e6838b006c4f0835f13b5000e0de8003038a0e6c66881510e461c946738e0b0f5a238428a852d051a189c88988e3043a250a0e2c1bd00060e041cd8cd102a21374391872519ce1dec14182850526455c1648339038a08744cc8693137d074e027848f0f360026388871d001107164dd8939159e27ca001c01b12a6145400d81d30a5a11f410280f913c213741c08d1100061de43bd82571c1e1c9470181c502c602b44ee86870a46143489d84d70b323cbc23c420581f2006c0ed82fd0005076e00d89e080070e041cd85151a220a4c3bc877b19ce383c3928147029e380c0e680030389074e1cd801b0f661dfc59481d191aa0a4c48041bf82c61a1c2918e4722623d841b28274837b00ec445419ba266231a0c7c18f19a225320c7ca3b1ee605444e6417999320da411641778036273a0b8c15f037e3e5a097c46f13f904364108485130101ee00d88211302256403d852c81cf0e8442c40659ac60d4403240c3934e1f4c4e0403b8bf2329401d80e7021a144c0978cd10e461c9470587ad09ba14b4274817112521f4c422808108fa26841a983f313fa0e9c061417188fa0ee449487d31c720a8c1a9884507e617842de82710cb104be097801b0fa6273a097c01b025713744ee410d8bf21f4c50440e7807624bc289839d01ce33440a887230e4a30846738e0b0f5a0ce41418a4b1d9214b433b85f108fa076c1c740e780360434085895281970e7435683810f561eb43d98e0b0e4a1dfc52581c517ee2ca418385aa818716f476485e115e100ee01d860b195a00bc66887250ef62ab463f84dd01862812032c3b5019500ee032802f19a20e1439187251c161dec01d80e70c1604ba073c4dd005e05c410280c3078e05e419c84e901cd00ee032860b005e3344392877b0e46382c1c2812b007605c689f839502f645048a3802f05920f1c2a983390a26440c33b8b7f037205560458118825700bc668872509ba1dec1c284e9007608141e380c3067205e4073c1b901222472061c2c9132e117c4b040658c16074c0b8817717fe358c0738065018604bc26e815519a21c943bd82c913e1030e1f8801b0186125c095812908fa0a0c29680bf0f5a3e54392839d072e33444e5415580362772097c4dd14120554244801b025e27f44b483030d5a27a423289a082ab2ffc502412f805e2ffc4e8410d803620d2065c17903721c8404582cd025d00ee01d849d0bc20554710810d0195055601d802f1342)) (q (ReplayFast.packedGroup 6 0x2b0433b8e5102c627a426b8092805b000c03c8009805a00c400d804914121454001855d021211b429680090f59012602480310036000c35f8081094601ba040c3a9030d0126018803b89d227da018c01b000600c42ee800300762aa4044800300762aa41dd8215054214542948f050a5a034c3d587ad0f66440470787250efe380c79d8e051d26058c056814506720204253812d010a096c581403b8006157401d804905060224655404981220e6c28a80a50672021c0e1852d125a120c14688ec8063000c01882a1042a17b400180310092024400d82a10736029419c8515010e14b403c8089925a120c49240878f561eb470787251c0638140b1814501010126018801b0006085415085150a520e4c03c84a7142e3c1429680d30f5a00143928f3b1c0a02b40a28589049604b4042808b165a02248654031803600b4001804908fa01bc1c08049006224b2037c393055e174c2f1806f1946133432c8eb3190216cc1fa4081812206da024c5150a5a1eb43928f3b015a381465582831e0a034c1c0804902a202bc0b7809f146d012600185d30bc613340bb40318906051a00dc02d003622dc018801b0092024400182a1055e0e4c097860d010244fc8a083d502f20cc41b6836f022e09340eb810716fe08f413f81188103006c1964065855a2822024c003055e11b41508283072604bc28d80bf01ee44fc8a084b306de0e5408b811b023205e401f82530b96281c4d08a09055a18ea00dc00300620a84157804900060a8400d8081012201947f78f1d18fe17a406f80e3010e06ac8a2844f20da0104611869f1dd10196032800300360a841418faf1555020600182af007714a40e040318062000c16f888a806300ec018814f116e000c2ee804980921444010889d1192229c1cc828d155501261c0889d119205ac0404031806222dc0188fab00760e0444e88cb03ee2322018c0030062031401d801b05a6012405e860d1a6226ac2718b88806300ec001810f05a6006c45b83810061043e01d8003027e043c1c288b700633eac44e8031119607dc69e84d51185043e08780ae827f18340018155012204fc89f914106620db41b280e3064209340eb810716fe07aa09fc32d00ca0244001801b070a3ebc0b8813f0a260fc44de8a3702f20a3424641718f5a1ecc392877f1c0a0f1c0a283391845055629484a7142e05c205ec0f7228202f4259815482e3183468c84e9135500ee001855d0076174c001403b8006080401d40bd81ee44fc8a0852502f213d428084b306ca0dbc0718171017a3b1209fc0030a5a11f4098813301be02b40608ab91d6a2c5201dc0030076006c453403b8006178c22581e1194213cc0ca80f9031200ec045807b06de085c09f41899f5606241fc403b9a5a341c5bb83f7007614b4289842714410626460847f117d030e06188a2830f11b43a1817b855a2682087c01b1156229408788ac82f305ec0d940879572021a0bbc129049e022c0f941478a2a051a0a7c12f000504261ab8108828303e4228413ba0e615fa09bc3b3225104be2ae8140821b3d54148403b88b600ea085c4bf032d041e34084b080430b4c0104101832a114a065c0f9082d02961c08ecc81031b740f7407b87263a7201dc02305c100b62ee800280370b7c0174003805a06f4052803b003600b40de80a50076000c7df851509ba032c03d810701020404260810a810302044bc410b80060d64080881719a22c7416087230cce2cec171410790b602044bd40cb805a0294001803b09ba3efc06683c10762082c0c3407b821a01ea00dc0031f7e0e3400d881512a2089406540a580761f34001403b805a06f401d8003014a3502080c4e9103502960018a55072a0d64498838d21b6238c66880e10e4633dc2748163167606e4048895a8077006c4ab8003071a0d6400d8a5521b624c41d6894b12b202bc36182a71ab225544a8848701fa253a016c0a5007604040018fbf019a00b2080c03b101503f61c6801f1c8e30942ec85b7088d03667df853f07c9032e13b80ae814b000c1c683591a8600ee00187cd0075014609b81ba807713a401d80a500a2000c06583b106b20e3452a83cf072a03642c5816301c3145412c40d9924623ac4838265124100ee052805100060e341c1803b06b20ec406583cf111e3eac442888305821f6c4464051803600ec45380a50006032c1d8835900360e3487383cf05062bec0578901041e14541c38cf719b2240c47b825f00a10296001803b00360e3486d80a51f41032e2788cf11ba6024472840c786b206e2052c3591846024476d81b90276064a012c6ad1091000e0528025007611a4063800301a6006c080818f0e46383c59b81cd14120e9413089a0814b00ec00180a51d3203b400d815f1dbe00940bb884512d202c472c40a5814a009401d8469018e000c069801b020e056406581cd00121cba065c3a9074a269a063c025007611a40658025140e031c05280250036087426e80d8818f0294012800301a6006c4e7896914122cdc0a880e0814b009408040a38372016609d815e804b000c069801b070200940de8515073603f40e6872f1c1e1c943bc8e051e763a4c1e480a31476344422f822300b220cc414885704c20b5c7938858814706f407e80250ffd01660de803b004a145400180d30736073470787791d261cbc3928e051e76) (ReplayFast.packedGroup 6 0x278c36d89ce803b007c00e8b3508a5007600f8453002e042c14783550039007e00f803b002e077201dc017076204aa00fc3bd08a6007c00b860b114d007e1de84530716007c00b838d044a02bc4a982211565007e00b80071069005e00b86d70dba007c01d8a08802f01bc36d80170076007c219406f802e00ec51b40598b2a0cca00fc453169201641e080170076001c305801f00de01cc36b807b019e225a03dccd10e46383c55980cf128d01ce03980cf113101ce66887231c1e2acc067894880df005c01d806f09ba13640618491118901be89c87231c1e005c0038ab300de1b5c2b18b3680df001c00b80b70076271416783cc803f182c1ac838d002e00ec00385dd003e309472385d900de137413681850d520adc2c983d109ae0e540b180e1111a1b5c44c406f871a30942e5835900b22c8c26e84e9002e00ec03786d7135a03f44df406f935e03f44e04059800e00ec00b88610dae217a012c0b312cd005e01286db002e2452012c03b125d00861a88a80802f30dc00380cf007601bc36d805908d6016403786db0076005c7aa802500e644e4392877b00f60cec010407b89ba01fc4cd406f804a268402cc02500b21b6c037807b020221c203dc20f002e0a1c1c18007004a01bc02c83a70d5a0b4c89c80b109921ca43aa823105b2056c1598c4a80df016436d802512d2083c00b838300b20e9c36d86ad09920b04012807b13d1016602c8017007600940868a0905aa01ba02cc03b00b2261a03fcbe5125101660038093019a083c0ca8017007600940868613227202c4392877b00b20e640f68a67038d0166058820f070644e439487550462077c38c803b14061b7c24287f100b2044c38380d509d201fa049ce750cce009401d8a09087a01ee5f285f8804b23bc00380cf08a63efc00b803b0c1642ec012817d0a2e1c8c4408385041e223c44286ad073d009600b8c9d1565005e01d8101012602fc05e80ad000e0e146688723004a1ab426e8929002e2f94282807b041e0e7a012c03b0126009405f8101017a001c42c884908e21374494801717ca141433787a700f502fe3058452804b024c01d80071f7e2b6c73a85dd015a0dec333850509ba083c4948025228e01ea012ccd10e4638a4012839e814f0d44052ca7f0d51024e01d80930202029405e80ad000e1374494801717ca141403d8cd1014e1c8a05ec0070fee1b6c3fc40ad800e05a2053c0cd070a083c053839f01ce299a052c0070ffa114c003882b000e024c1e083a509ba216c00b8be5014a029e356838519a21c8c41f839f041e2072052c007019a184c01d88590dbe2084073884109d21fbc10788510f760ff42de85af14f1024e003803b1f7e0bda03dc00710821b6c41d403b807600b4003852900f6095410e80cd060a12b404380930dba2f8404fc0b3016225fa049c02d007601ec12a8007043a021c29484ad060a033404f873701a219fc54780a9012602942938cde814b18d414f80b31831024e0498be0813f00b401d807b04aa001c10e91331252021c29484ad060a03345f08453076e05f45578140812702cc5004087800e10d203dc233010e01ec01d802d01131b74003852901e6029c04485dd060a3a8a044c6dd014e001c07982b901b630b2043c007005a10bc03dc03b005a01ec0408ca5065902060038529140e122c0798389019612b42ee82b9052a30b203dc03b00cf001c42240598796145a01dc3b10bf100c602e818a805b01642fc402186fa2cca003c00700ce0274003803b006200b426e802080cf001c01d8031005a0d540ee4021854a00840ee403b88a6001c018803b005a0d6452a860b072a019c00f868b0d52164c26b816301c214f2033c00721ce0d6452a83950c1600c4016853d1f56019c09380c70376058c0a282630395019e0168031000e00ec1ac90cd071a0d3457d860b1f5614f452a839519c6054459c87231c1e072c0b181b500ce0c2c487858b121221e464f890680cf14ac66740318062001a01dc4dd005a09cc00384dd02021f3443e402d88a632a4003c067000e139403386dd005a001c26e91330042278401680670dba001c8998ca508e600ec0b180e11191019e003843300ce00b426e91330042273a033c007086600b401d816322620e5465280e1116d00ee898836d020e0d94343852304ea0c5c33886b8805b137400382470659001e00386db005a24ba003c067065a00ec15484a30b7a001a037c0f110dd019e22984dd0042019c03d82af00dd01ee48a86db005a137401089e3005a245436d88f5005a245436d88e3005a245436d806717ca1604488406f9946178c65084cd089619ac27a84f300f608642a781850b6605fc329406789ba00b4133832c805b098426e8021005a01644ee402d89ba00b42ae81590342016450282071372288c4c1816d13e1016609c913106da0d9408385bb05a210da016c4dd194a2bfc39b8f1d0cee058c502802d12190126008805880631f34229402d8dee3a1c3b1401b80ce04a2004c4530006073c0018009042a0a842f6804900361454018802d08da14b43d6872500060024150825500de0ddc075835713d20bec396406f80361454018802d08da14b43d58e0b000600241508ac113d207fc04940498006002412a80311412006c28a8031005a11b429687ab1c16383c001800905420ea43778b31167a)))) (q (q (q (ReplayFast.packedGroup 6 0x27a00bc149002d0146435815b0321011e023809100a204c2058c50b001102b605880b9016d024e10f80b11095023604681a303322d3a046cbc7033a2d32043c08718ee109463e40878832103463c407d87ca3cb46d2404f833a10c40d18c46809b01dc049404b8702021c056828b07323b62023c091094204ca014c02911dd00f601e842d0856104c5ce404380d60cdc18490d8807b1734218841b1bbd008e0118008805317cc497402385420abc01180f70052142c86884e1171100a601185f11abe1a1403f4023804603d407e82af054200a46808cfb154e049c250874f16da33f4016c431123500a601187e50052126c25082a1055e2a9c09380f9024a047c016803b884a246a016c74f16e22f8c61a84270e9e2dc4023821f142a118469082411c2216c2014c0230a3e0abc07c8d19024e049408f849b09422dcc5f38c39005210a469182eb0d9900a6023821f142a118469482410095008e07e80f7055e0a84155860d004613f42908043005200b45b9803b144a013468c84a1020e00f40d389f7135228641a288bc809b03f401184fd005a0abc01d8a25008600a4150860d16e6087c0268cc1048202fc694404d88460c6a01dc04305420abc306803b1a32116c22e8d29048a2f9a01dc0f7004614742908029008613fc15082af0c1a00ec0928be70212041c230818d063234a418e8238805b126c01640298086008c27e82a1055e183410f8121023603bc026808d026a046c090812701f234645f38c39021600a422e80a1191602ec02783e0809b03f401184fd024e00b409080430a3a0a84157860d1fb234645f38d0f08ba102c50a404385420abc30680fd1a0100f606e869f21f5008e15082af0c1a03f407b8d01007a010c0118d19024e041a011cadd0542087c07c810b16e6108c0118cd508ce442419283291a1e0834026804b9c223302011c023043e012c03e8e110dfe330471f823f04822f9c54e8d28821703e4090811b00ba2f9c61c802908ba028405d870b0e1e3a3c3c38fbd1a463c8473c810c808700f407e82a1055e183468080f700760aac10f80f9022634640218121023637745f38c3919aa00a422e80a101761c2c3878e8f0f0e3ef46918f210215010e15082af0c1a0aac01d80f7007a044c5b980430229044e3068127023e2dcc08981158346315c0ad834b0829044e78a83b5021f1da41ad410d99aa042e80a8d0e807b0a84157860d01ee00f4093810881fb03f429b410996e60674645410799e6069c5b9410189ea14c207ec49b0942049c07b80fd10f2038207ec49b0942049c07e80f700760f9c0208ef903220c8c1f285f5225d03f629b811f0936128478a81d906de04ea07bc03b10d503ae1b28ade81c71a9417586aa81c317440d1819916c500ee01d800881bf147426884f521a1036e731903b002a00340dc81b306ae057a03ac57300e900ee06d8393007503762128427175900ee28586b921a219cc01d40db85562452032c17b00ca269a06ac5370011034e042808b02460474179801880b30d446db814d0a921a3402c80a681a33954213841b1af9033e75e841b0862362a065c3af109e1484721811f007903163b4800880a3045402840c3888a3a8205fc62f1a6102f62218e948007000c6a640b78006215205ac00309dd02be0018876815b000c4f3409f800625f2049c00310fd02260018a10810f000c4e14081816202cc46d407f8a1636da03dc3bb212901ce004803b91be43cc01781f10a6e11f424d84a100de00ec51b8a270b9e278c2318a20807714dc250849b08fa43bc01d88c10b9e229c23188be80771b6401d835f144500be0178a3521e628cc36c89830a1614dc250806f21e613346db81e100e60a8403d808113b20dac19d89ee805f43bc29b84a100de00bc03f40818a920d44053868d0406163c09b407f89be288203dc39303c2085415086bb00ce19a2039c60d1a2a34c41f68d06805f142c29b84a103e243cc36c802f0076224a037d0b708023f64770402f8db20e4c0f086bb005e085415083ff0076019c33488be80cf048c6a2403b9a2a131426187eb167900be36c860d1a62137c4d5402d8a1234fa012c0031439007e05487d4803b2c7425440178006277a004c0031255001e42e80038006001c004400388a6001c0678002800f007c00384e5003a007c2198007800e2be437a867308a604241ab801703fa034200bc0070ce600b436e801f08a60d5c2f5802504a1001e01686dd003e009400b80070a5200ec455802f043a09540ea807a805b0074033802d04aa25a2016c02d003e007400b802f0101019e0338007043e2be4066801f005a01bc29480b11ccd019e016801f004a007400b89d3097a2292016c01d00cd009600f802509ca007c012801d0865009600f8007004a00b410e8304805b007c012802d00de072400e808880df122c00e8017067a2be44e9402d804a007c003803b15f20c12012c01f000e14a40378073005a114c01286dd021201ee066809f1ccd0096016800700e6114c037801f003a14a408480cd095a2f840588024805b005c00f802d0dba2782016c01f003a005c039806f039202044e68255129a02d40164073803e0074043406f95f2007c0e4801d043a00ec04480808077007400b8007106e1b74418402d800e14a400f821f0a75007e00f80dd08a5007e016801d002e) (ReplayFast.packedGroup 6 0x3766c080a31b1503660608d7c816b102405a40d7884e246a068c4291235033e273891a819b107448d40cb8836246a060c419123502fe209891a817b104448d40a7881e246a051c40d123500865fd8020810f1b642814045808a002203ec569017901b6065800880d30cfc07440678a92150c00a85ee80cb246c06885f5019d014e20f891a80a30ad401182ba80730a4c14688d2804300845d9803900a200f6226803d09260a6a028c6e500d21aa201cc0690d5500860348039075a2954010403f9116035c47740398b6e16f404e807f056d00be29c8ef0804f1684036851d080d005600480d5094200e400a90eb1fb1005606a8039023a048c0048023007e029400a85211e2a0ed40724015807e00e405288e50012035446f839309361284028811d0246005448d90f90162008c10f80af09fa03bc35d86b900a602140d780d302a639f409a813d00ce00bc1b7821500ca286c6eb89fd07ba303c6c28c3f1ace36fc6a880270de1014e0048021007f0024875800901aa00e446f839309361284028811d002a246c87c80b1043e1aec35c853309f613f403e819501a6028c0d68173014e085411d82f91bae06c4017806513fa021c34c803f07ba36ac61f8d671b7e354463d82dd00a61d9a043c08702a223e2053c03901aa002405883930d76008c3b480668147021404581b50286029a03ec0a30012035424d886b007202c41c986b90942014448d8ee70d3e01f2051c00901aa00e405885330a42128405f407d8296021a028c03700e900e603e8009072602bc29080b700721da40518050816f06ec0c8886a814b43ac004407d801201f487d403f9be210346ec4039804600fc052803880fb02c400480d509420e4c24d807d015e147448d87690d3e0d2420090b700de01e65a38078816714cc00440af81f60022056c1b300f1005600480d50942126c05880230726154404e8e4306de069405380ad0182439c72183ab0aa207c448d886b0a6614740c680e105e2055c00a84011aed02b61c980d500121544011809d1c860dbc05390cd03e2092c09482ef0a5e4032053c02302460f6412540a580460304735852e813f2fec0044029805224b204dc481123501d67c8807507d1025648d83a31a0d024e600809317de08a460a4093844e08ac6ab403d889e00f448d408d80d6219a044d0c3001101de1a4891a809f0f7448d404d809a18c43148ce0809b33ac3168d268097001c8738359101e154488d90e500462fc433885bf1d19005e1f28f2d0165001e00b804d06b201dc00380090a1607c43b4876521a224a426f804a809b013c03b80070012142c00b90f303e243e43b480950eca434429b804d1f661aac354867121b208bc1f280890c9a07ec494804b069202b46da827b01da2ad2044c009009a43cc87c8095101e194c15980070012142c35d836906ca005c0268fb321a21d94354822f00ee43cc0f88769012a0a040768e9902be2ad2026c0090a1614cc27e8537012a16e42d986490a160132027c07702060022026cd490d7619ac1b48310802f002477280070012142c02680890aa2005c87c8fbf0d3e07c43b480d921a2026c0c6804e81130134003810f001101de7728008809f21ac0ad808900ee013c5af842516b901de43583db00ee066425c8b6481130334435815b0126023203cc0e110d5013606a80090ed2005c24f80f4809727b4489892311f60c5444440438ff6200c0b28804804b0024010c76902b5001e0038017a1e60022003c0070bbe175c0048021014e17842f180cd003a29fc2b781a1012a0094354834f0566005c77280f301362caa012c0070bbe175c01080a70012001c0fc80070bc200842f180090a1615bc04a86571dca43448d0809b07fe0432010c0090a16001c32485b30cea14c40cf401782b60f6c00b401d83e2002200bc0cd10020acc6378c6b18da2f2c36080e6800f15bc0d080950042007487c81e300f2133465084f7151229fc012800706720d440ad801718ba315c00086c100960222012c095004200742668109194213dc544854f0b660292010c105012a0aa400480b1094a352435d86510d3e037200ec109020a15bc04a801d1f7e391c56d810706ce0d941b4865108aa126424a854f000e00845c5815b002e00940268b5a803b010c35d850b01fa0074338810b0ade029c04f404381fa042400e86710a9e02540858651020a15bc1b38365071a1acc010809f056602dc101849f00864344200409f819a001c04f80ae80430084159401d812a042c32880cd0ade3524003809f015e0d4400e40af82b602ba07ec0b10012025407e86ba821b056c066810c81fb0da407e410d90d60d2423d80931791042e0848105012a16e432785b30a9e42ec15980090f62142c64b85c8821319ac0cf84f50d6904160828008820f16cc2dc80951cea2b6c33583690595041604a86530b6616e42858d490d7619ac1b4854f01fb172407bc4fd0a65037634c836706ca0cba057cbc9002f005c0a880ae812b025400440bf97760cd204ac5370c7e002424c84a521f2127c04a80930a16037433883e5101e02fc321864701ee02b640080ac81ef43447dd409381264622056c0ad180903d604d805081bb18fc05d40bf8ce2041205dcd49001102de2d9868d0bfe080c2d140b38ce23522056c40d08323602023c4a1008d027e07c80b3015a)) (q (ReplayFast.packedGroup 6 0x124630803b18c5012625c8cb6805f00cc628802b097233e2002c0e7000a025c21d8445005e342c0158cf9032a12fc0d4818101ce001404b8557097202d43b987bf211631a45808579009100be073800501da025a015c037005615dc08b802e8057039c0028167197200ac073800502ce03a4677402b80fa039c00281671a1601f4073800502ce00dc07484bf032a156402f8ab5203206d422080b502021dcc01587bf00aa01ca02fc0e7000a059c0d48125020211047e2832b00be322405c8ccc80e735ac6348d391d061e8405a4049821e02d2009c00f0026025a023c003057900e6024862d0c3637940658bac802f006400b80768033035400c803901d200147ef80fb013a021404880e70802000c5038073008e03d200cc0fb007203a4002808b01222adc07380bf09fa002403a85bf0b2a164400c800304f62c240008939137e19ec4cc403981d202dc01c80758ace02a4352403980060244042800501ce100404e808b016e3f0c07d800900a6012c0748fdf156e16fc2ca800304f600e200cc1230116024455b80e91f6e0ccc05581730031012e02580750c2e026a05bc0e9000a3f7c0458091156e03ec04e808501ce100405f8003016e019c14e8e5701b203940848039802a00e2084c0fb013a019c001810907662fcc6b085ee81cb03a42b686aa816f03a4002808b0122027404280e70802000c05b80d907d215cc35540b7800a024404e808501ce10045a980b70c6218b46f480a31b9d00e601c88d7051223a2004c0e50011008e0118008802f005c00440ed81da0022092cc0b001103fe07f8008808f011c0044027804e0022010c021001100f601e800881bf037c004402f805e0022080c101001101fe03f800880f701ec0044121a24e002208fcbcf001104766eb8008823732fc00441198aa2002208bc7170011045687d80088207434400440f991be0022077d0ed0011039e28e8008817f147c00440a18a42002204ec49b00110266249800881271424004405380ce290a002c00901323924048808b0006014c2528123000a33745ef809301ea005480083e31971024e66e829d101a19e46868d0b0126093c1df40058012048c0458091156e1294074800301ce028c5a98009000603e407a80ef17ba027407280a11a0209742c2837511de24b448a8ccb052635c400288dc80a7000c08180531a12028c67d4053817e014c67c409980123924048808b010a14dc0048003094a2adc0918ef71ca23db42bd806701322c245ea824f11a503c62d280f1019a03446be41138eca0022087ce5f0b59043664384c519dd01de22680768217166400dc4030006018400d4109800604741fd41079b26029c6c440fb894a0022037cdcf00de2ec2078cb811706029c5c240c981923a240c540e7819603040518b6919c2203466d40dd80120374222864301cb163c2df90830152008a06ecef7016e034e250800881333db42a18fd900c200d485681f3013205d407280d2816f037408380c11b79027e30d8df30146376a04dcd890146364a043cdeb0146374203acd8301463632036c09b01ae032c67c4069861a0002025cd8f01463612022c6c106b9008e6af807b154d000e0258381000e0314022839b014a01b4001802300120a0c58783c50e4a03c419f877b13c225544e480870ea22792022c0c5009602940368003008a008c0048283112a22a403480f111621d44104406f817a37a2025c04b122901b6270800380124444004886b000601b406a84a1024e129408f84f100de012c028800911be01d43fa801700ed01d61d9809f00ee0fa40848074813f43647dd90b71c6901be006840100ee01041a880b680db002429b80090096128409384a5023e0bac02883b30ea20d4484182690502080c2df856701c5000e00490eb0005012608580c1005a2e7a001c09f0012005c004802310d6012404f80d5024e129403788df0a16039c086806d0006030401680fa8007043c00180a31725043e6dd80d71739043634f83710b7e019c35a406d80da379c5d180d11b8501be1ab806e82172eac0658de280930294024886a82130da43f182808093002402280c50a6e049c0dc8049016d041e06e8dca808b002429080450112012c028410581822dba07bc0f716e1040e8398b530265037601d80a31bc5036606e803b01b103f62628c8481f72e3c01d8b9c81ef00ec5b640b98616242a04dcb6f01462db2036c0c101463732023c0471e69012e004804b00461e0406290eb217601b448588fd125224bc1b088dc80db43bc004404b801243bc0048781054a23d407b82a50012012c29b849b11d9012e0048bfb08b2026c05c804b024a14da025c06d00122fec15882a5004603ec5f885510cd6031487590bb0096182434b815b10d60634135812701c103ee407800881ef0a94011894281d303f400481ad06a203ec01b83e707d614242a385430eca3db4074869701ed03ee00481ad035e03ec5e0869b12520c5c86840fb81fa03ec07a8357097e01ba07ec009035a06bc07689290a6e110421d8bc30d362f0207dc00901f6111429b40fb801206b434e80fb0a660c5c7eb80f681f714747da80f7978624a207ac0f51a16028c67e40f5818200ec67c40ef9862028c61740ed8a3a14dc299843b15a903a628e84d309ea14ca073c3410d3635245f885ef0a9a1a5a072c4f701ed) (ReplayFast.packedGroup 5 0x3f5c5e1400381aa03ec06980150012000c07d809d01a6014c00a400381a6027400683e501de000c00b804b0036008c3128086804737bc0518dd4803718c404f4017802a00bc0018f2105ca04a200ac0ef0006005c00a801b00aa00ec01c8d948037005400b80d3013a00341f280ef0006006c01d802300ae2eac6e580bd1bc500ee01c8dfb0c4a37e2011c0d3013a00341f2801501de000c02680dc8037005c0018ce0802b000c006801501de161c693801781a6027400683e501de03ec00180170b96019c00a805f0036041c310805a802b027400a8082802f03bc0698003002e008c06e805501e218d401d402381de034c00186290c5a0154083401781de000c01c80ef0006005c6ff86211b41005e31a861d1b39003600180ef01f600343f180230072005c2a1809d01a6017402f804f1a45017e31a861d1b3a46846c280d1014e2e1c7b68d8e809f18946cc8d950d8246846c0804f144d01760118d27000603bc07d800d0fc6008c01c854301a601743108da12342006c083405d800603bc07d800d0fc6008c01c854301a637fc8d0801b00b7376c0538df2807300e402d86150c5a368a02dc0391bfa186c6cd40398c2e18c43148d96804715942b380ba802f03ec00687e301de02740698003004600e48d08016807302a401180fb001a1f8c01c40238a86006a006c5450a8603ec05f800d00461b4c1b280b102c100e607780d30006161c04a40178bea2d4c01c8064801b015400680fb154e034c03d80a901e9003607d8aa70112027406985f516a621e41f3800d1f4e008c00b83010159015601780d30215005e04e80d3002d006e01780d3003500be02a812301a601b402d80f7005a00ba02dce632076036c03c403b807637a46e280d11749015e318862d00dd00ee01d80a7019a2e6202ac09d01a641ca024cb710196342a01dcbb1017a373a019cbbb1d1500be07b80d719f900ae00984c31a15004e0168104801f00ac00180d50956024c01785950b1e16442a485430a96014415e80df023e24a45e18013001e01b2009c01301d2385401d805b150500be019802b01aa0d642ca858f0006030c07f8e230bba00ba01dc05d0022025a019c06d005603541ac803301c600d682381ba8067000c01b80e9156a411c02b400f842a412c2ca858f23423f5482d800f001a03ac550402f80060adc6a183ad1c5d00ae32780d4800b00ac00280d48057039c02e8061024a13d40594005805603a4002808f006600bc01a8c7318e23c8401d8c74806b12e4676402f81d2001401981b5011e0cac01a802b005e38f42678f210092015425c805519fa1dac0348cca80ab315401d8c4e8093))) (q (q (ReplayFast.packedGroup 4 0x9ba00cc43f0be900460018cc300610036007886a8013000c2558093016602fc07a80091252006401b8041068e06ec00883230056003200cc0f51c3e0fac35586a106a20d02004c929019e21aa002c0f9000a003c48a86d9125d001600280a51251001600281b9001e0ce41a88fb111160574485400580060074002800901aa026421d80e91252007c090810d0032003c00389150162031447e833b00420af402c88ff121d00861e180fd180d007e494810d00322f0c01a8597001e001c03f80c5122a2af415e802d07862f6200ec00301d203146da81b4803334542628c8e8013000c0588113000e02cc08e8005003a03cc007800701d20354028892900122c145848019003e161c479401f888a007a00cc007005234c2002c00502060fbc0c1400980121aa2007c0d50032439c141800f01d201c423e80af22360e3400e850f07a60eb401f888b0222242a00cc00f0032202a007c3590042003c052802e80430d6401c400f8076001c1ac90e700ea06ec0dc8021001e16fa01dc03b0872035201dc593014a10140634039837600840dc4035815a03a40da401380260122017c6a90d56436401a8076805b0204524402381e630b40228ce4803704547b280ba802f42ec0c64015857a018c028400d801a2e8c0608bae801b032c0168de68013) (ReplayFast.packedGroup 3 0x3144f08cd100161c8a004c009000e24b2004c6d912290006062800110d6039c0ad8009000602840038001004e21ac0738929031a07d403586e5011a42dc20385b701aa046c354843b01920c7400a8b2b008500260708fd908760352000c86b0002035406280090176056c070829d178100260738929000203545e1869910d61a6c77380070142002400e803c8003035400180e701422eec7298013000e07d40c6886b125202fc04c80190022064403b8323063e1a7c0008e9f022a006c023827b052a008a008c0e70142004200cc09900323b2c35083230d55004e00180e701422eec019806d1faa004a00ec003018a)) (q (ReplayFast.packedGroup 2 0x405088b7000e001400080a1052e0e040048b270ef61c940628cd1114d002605f80a10002232a003c0a1000e000446440058002001c05088c90142000405f80050db2232a002c001014222da000c0bf125e000c40583a90002028428780090016245465787791c1e072c0b18004801700240738929000e) (q (ReplayFast.packedGroup 1 0x3400780251dcd000e06a80e70002003c050834f06aa0634001843b17861a6c08c40038142000400780e7031a00340ad80e08003000c00080a10ffa) (ReplayFast.packedGroup 0 0x15e039c4948001001a033c000800301ce003c05080170002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28115 : (runProg 6 (evenMask 217) (s28115,get4 s28115 0) p28115).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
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
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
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
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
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
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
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
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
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
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z4281 := (m.poolC true [19, 38] [16] 0 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4283 := (m.poolC true [19, 38] [32] 0 0 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [60] 0 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6383 := (m.poolC false [17, 53] [60] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h14 h16 h20 h39 h44 h62 h80 h84 h103 h106 h124 h126 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u78 := (R u14 Z671 14)
  have u29 := Z1466
  have u93 := Z1467
  have u108 := (R u44 Z2242 44)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u17 := (R (R (R (R Z4281 u20 20) u39 39) u84 84) u103 103)
  have u81 := (R (R (R (R Z4282 u20 20) u39 39) u84 84) u103 103)
  have u33 := (R (R (R (R Z4283 u20 20) u39 39) u84 84) u103 103)
  have u97 := (R (R (R (R Z4284 u20 20) u39 39) u84 84) u103 103)
  have u42 := (R (R (R (R (R Z5390 u20 20) u39 39) u84 84) u103 103) u106 106)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have u46 := (R u45 (R u42 (R u14 Z2336 14) 42) 45)
  have good : Claims4 f s28115 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4785 u20 20) u84 84),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z979,Z5721,Z979,Z979⟩,⟨(R (R Z1813 u97 97) u103 103),Z6973,(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,⟨Z2822,(R Z7847 u128 128),Z2822,Z2822⟩⟩,⟨⟨(R Z166 u20 20),(R (R Z5193 u20 20) u84 84),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1200,(R Z6098 u128 128),Z1200,Z1200⟩,⟨Z2042,(R (R Z7293 u16 16) u80 80),Z2042,Z2042⟩,(R u124 Z3028 124)⟩,⟨⟨Z359,(R (R Z5348 u20 20) u84 84),Z359,Z359⟩,⟨Z1359,Z6418,Z1359,Z1359⟩,⟨(R u109 Z2322 109),(R (R Z7449 u16 16) u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3353⟩,⟨⟨Z548,Z5480,Z548,Z548⟩,⟨(R u29 (R u14 Z1503 14) 29),Z6819,(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u49 Z2579 49),Z7646,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4812,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1096,(R (R Z5767 u39 39) u103 103),Z1096,Z1096⟩,⟨Z1830,Z7022,Z1830,Z1830⟩,Z2847⟩,⟨⟨(R u1 Z195 1),Z5231,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1230,Z6182,Z1230,Z1230⟩,⟨Z2074,Z7338,Z2074,Z2074⟩,(R (R u124 (R Z3099 u108 108) 124) u128 128)⟩,⟨⟨Z391,(R (R Z5378 u20 20) u84 84),Z391,Z391⟩,⟨Z1395,(R Z6530 u128 128),Z1395,Z1395⟩,⟨(R u109 Z2412 109),(R (R Z7474 u16 16) u80 80),(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3430⟩,⟨⟨Z579,(R (R Z5534 u39 39) u103 103),Z579,Z579⟩,⟨(R u29 Z1565 29),Z6853,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2617 113),(R Z7681 u128 128),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3726⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4848,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1134,Z5958,Z1134,Z1134⟩,⟨Z1857,(R Z7136 u128 128),Z1857,Z1857⟩,Z2870⟩,⟨⟨Z285,(R (R Z5277 u39 39) u103 103),Z285,Z285⟩,⟨(R u29 Z1255 29),Z6278,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u44 Z2191 44),(R (R Z7407 u16 16) u80 80),(R u44 Z2191 44),(R u44 Z2191 44)⟩,Z3216⟩,⟨⟨(R u65 Z446 65),Z5422,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1425,Z6658,Z1425,Z1425⟩,⟨(R u49 (R (R Z2505 u17 17) u33 33) 49),Z7507,(R u49 (R (R Z2505 u17 17) u33 33) 49),(R u49 (R (R Z2505 u17 17) u33 33) 49)⟩,Z3495⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5576,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1606,Z6892,Z1606,Z1606⟩,⟨Z2681,Z7738,Z2681,Z2681⟩,Z3800⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4882 u39 39) u103 103),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1165,Z6034,Z1165,Z1165⟩,⟨Z1943,Z7205,Z1943,Z1943⟩,(R u113 Z2928 113)⟩,⟨⟨Z329,(R (R Z5323 u20 20) u84 84),Z329,Z329⟩,⟨Z1327,(R (R Z6342 u16 16) u80 80),Z1327,Z1327⟩,⟨(R u44 (R u42 Z2246 42) 44),(R (R Z7428 u16 16) u80 80),(R u44 (R u42 Z2246 42) 44),(R u44 (R u42 Z2246 42) 44)⟩,(R (R Z3290 u60 60) u62 62)⟩,⟨⟨(R (R Z511 u78 78) u106 106),Z5448,(R (R Z511 u78 78) u106 106),(R (R Z511 u78 78) u106 106)⟩,⟨(R u29 Z1477 29),(R Z6763 u128 128),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u49 Z2531 49),Z7573,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3566⟩,⟨⟨(R (R Z904 u17 17) u20 20),(R (R Z5628 u39 39) u103 103),(R (R Z904 u17 17) u20 20),(R (R Z904 u17 17) u20 20)⟩,⟨Z1750,(R (R Z6938 u16 16) u80 80),Z1750,Z1750⟩,⟨(R u126 Z2774 126),(R Z7775 u128 128),(R u126 Z2774 126),(R u126 Z2774 126)⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4790 u20 20) u84 84),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z985 u81 81) u84 84),(R (R Z5731 u39 39) u103 103),(R (R Z985 u81 81) u84 84),(R (R Z985 u81 81) u84 84)⟩,⟨Z1818,Z6992,Z1818,Z1818⟩,Z2835⟩,⟨⟨Z176,(R (R Z5198 u20 20) u84 84),Z176,Z176⟩,⟨Z1205,Z6114,Z1205,Z1205⟩,⟨Z2048,(R (R Z7298 u16 16) u80 80),Z2048,Z2048⟩,(R u124 Z3032 124)⟩,⟨⟨Z366,(R (R Z5354 u20 20) u84 84),Z366,Z366⟩,⟨Z1365,Z6442,Z1365,Z1365⟩,⟨(R u109 Z2357 109),(R (R Z7453 u16 16) u80 80),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3370⟩,⟨⟨Z559,Z5495,Z559,Z559⟩,⟨(R u93 Z1527 93),(R Z6828 u128 128),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2589 49),(R Z7651 u128 128),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3639⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4817,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1108,Z5803,Z1108,Z1108⟩,⟨Z1834,(R (R Z7068 u16 16) u80 80),Z1834,Z1834⟩,Z2851⟩,⟨⟨(R u65 Z233 65),Z5241,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1237,Z6198,Z1237,Z1237⟩,⟨(R Z2078 u103 103),Z7357,(R Z2078 u103 103),(R Z2078 u103 103)⟩,(R (R u124 (R Z3103 u108 108) 124) u128 128)⟩,⟨⟨(R Z400 u80 80),(R (R (R (R Z5391 u20 20) u39 39) u84 84) u103 103),(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1403,Z6554,Z1403,Z1403⟩,⟨Z2435,(R (R Z7479 u16 16) u80 80),Z2435,Z2435⟩,Z3455⟩,⟨⟨Z593,Z5542,Z593,Z593⟩,⟨(R u29 Z1569 29),(R Z6862 u128 128),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R (R Z2650 u20 20) u60 60),Z7692,(R (R Z2650 u20 20) u60 60),(R (R Z2650 u20 20) u60 60)⟩,Z3756⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4858,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1140,Z5974,Z1140,Z1140⟩,⟨(R Z1866 u108 108),(R (R Z7188 u16 16) u80 80),(R Z1866 u108 108),(R Z1866 u108 108)⟩,Z2878⟩,⟨⟨(R Z295 u78 78),(R (R Z5288 u39 39) u103 103),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u93 Z1286 93),(R (R Z6294 u16 16) u80 80),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2209,(R (R Z7411 u16 16) u80 80),Z2209,Z2209⟩,Z3237⟩,⟨⟨(R u14 Z471 14),Z5430,(R u14 Z471 14),(R u14 Z471 14)⟩,⟨Z1442,(R Z6706 u128 128),Z1442,Z1442⟩,⟨(R u113 Z2511 113),Z7520,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3501⟩,⟨⟨Z724,Z5592,Z724,Z724⟩,⟨(R Z1630 u16 16),(R (R Z6902 u16 16) u80 80),(R Z1630 u16 16),(R Z1630 u16 16)⟩,⟨(R Z2731 u125 125),(R Z7747 u128 128),(R Z2731 u125 125),(R Z2731 u125 125)⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4942 u20 20) u84 84),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1175,Z6046,Z1175,Z1175⟩,⟨Z1962,Z7218,Z1962,Z1962⟩,(R (R Z2968 u60 60) u62 62)⟩,⟨⟨Z340,(R (R Z5329 u20 20) u84 84),Z340,Z340⟩,⟨Z1343,Z6354,Z1343,Z1343⟩,⟨(R u44 (R u42 Z2253 42) 44),(R (R Z7432 u16 16) u80 80),(R u44 (R u42 Z2253 42) 44),(R u44 (R u42 Z2253 42) 44)⟩,Z3320⟩,⟨⟨Z524,(R (R Z5456 u39 39) u103 103),Z524,Z524⟩,⟨(R u93 Z1486 93),(R (R Z6781 u16 16) u80 80),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u113 Z2551 113),(R Z7596 u128 128),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3582⟩,⟨⟨Z926,(R (R Z5655 u39 39) u103 103),Z926,Z926⟩,⟨(R Z1761 u97 97),(R (R Z6944 u16 16) u80 80),(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨(R u126 Z2778 126),(R Z7786 u128 128),(R u126 Z2778 126),(R u126 Z2778 126)⟩,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4795 u20 20) u84 84),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u29 Z1050 29),Z5746,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1822,(R Z7000 u128 128),Z1822,Z1822⟩,(R Z2839 u103 103)⟩,⟨⟨Z185,Z5213,Z185,Z185⟩,⟨Z1215,Z6134,Z1215,Z1215⟩,⟨(R Z2055 u39 39),Z7307,(R Z2055 u39 39),(R Z2055 u39 39)⟩,Z3041⟩,⟨⟨(R Z378 u16 16),(R (R Z5362 u20 20) u84 84),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1376,Z6462,Z1376,Z1376⟩,⟨(R u45 Z2383 45),(R (R Z7458 u16 16) u80 80),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3382⟩,⟨⟨Z563,Z5521,Z563,Z563⟩,⟨(R u126 (R u93 Z1533 93) 126),Z6840,(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,⟨(R u113 Z2603 113),Z7657,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4827,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1116,(R (R Z5823 u39 39) u103 103),Z1116,Z1116⟩,⟨(R u44 Z1838 44),(R (R Z7073 u16 16) u80 80),(R u44 Z1838 44),(R u44 Z1838 44)⟩,Z2855⟩,⟨⟨(R u14 Z261 14),Z5252,(R u14 Z261 14),(R u14 Z261 14)⟩,⟨Z1247,(R (R Z6234 u16 16) u80 80),Z1247,Z1247⟩,⟨(R u109 Z2121 109),(R (R Z7398 u16 16) u80 80),(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R u126 Z3201 126)⟩,⟨⟨(R Z404 u80 80),(R (R Z5403 u20 20) u84 84),(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1409,Z6570,Z1409,Z1409⟩,⟨(R (R Z2483 u80 80) u108 108),(R (R (R Z7485 u16 16) u80 80) u128 128),(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,Z3463⟩,⟨⟨(R Z612 u80 80),(R (R Z5551 u39 39) u103 103),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 Z1583 93),(R Z6873 u128 128),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R (R Z2654 u20 20) u60 60),Z7700,(R (R Z2654 u20 20) u60 60),(R (R Z2654 u20 20) u60 60)⟩,Z3763⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4867,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1145,Z5994,Z1145,Z1145⟩,⟨(R Z1870 u108 108),(R (R Z7193 u16 16) u80 80),(R Z1870 u108 108),(R Z1870 u108 108)⟩,(R Z2887 u128 128)⟩,⟨⟨(R Z299 u78 78),Z5309,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R Z1304 u81 81),(R (R Z6306 u16 16) u80 80),(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨(R Z2236 u108 108),(R (R Z7417 u16 16) u80 80),(R Z2236 u108 108),(R Z2236 u108 108)⟩,(R (R Z3260 u125 125) u128 128)⟩,⟨⟨(R u42 (R u14 Z478 14) 42),Z5434,(R u42 (R u14 Z478 14) 42),(R u42 (R u14 Z478 14) 42)⟩,⟨(R u124 Z1449 124),(R (R Z6716 u16 16) u80 80),(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨Z2522,Z7527,Z2522,Z2522⟩,Z3527⟩,⟨⟨Z768,Z5602,Z768,Z768⟩,⟨(R Z1654 u128 128),Z6920,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨Z2757,Z7759,Z2757,Z2757⟩,Z3830⟩⟩,⟨⟨⟨Z141,Z4955,Z141,Z141⟩,⟨Z1184,Z6062,Z1184,Z1184⟩,⟨Z1969,Z7238,Z1969,Z1969⟩,(R u126 (R u124 Z2983 124) 126)⟩,⟨⟨(R Z349 u103 103),(R (R Z5334 u20 20) u84 84),(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1349,Z6378,Z1349,Z1349⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u46 46),(R (R Z7436 u16 16) u80 80),(R (R u45 (R Z2312 u13 13) 45) u46 46),(R (R u45 (R Z2312 u13 13) 45) u46 46)⟩,Z3325⟩,⟨⟨Z539,(R (R Z5465 u39 39) u103 103),Z539,Z539⟩,⟨(R u93 Z1491 93),(R (R Z6787 u16 16) u80 80),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u113 Z2555 113),Z7624,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3594⟩,⟨⟨(R (R Z932 u81 81) u84 84),(R (R Z5681 u39 39) u103 103),(R (R Z932 u81 81) u84 84),(R (R Z932 u81 81) u84 84)⟩,⟨(R (R Z1786 u33 33) u39 39),Z6953,(R (R Z1786 u33 33) u39 39),(R (R Z1786 u33 33) u39 39)⟩,⟨Z2787,Z7792,Z2787,Z2787⟩,Z3892⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z4802,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R u93 Z1077 93),Z5760,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u44 Z1826 44),Z7010,(R u44 Z1826 44),(R u44 Z1826 44)⟩,Z2843⟩,⟨⟨(R Z191 u84 84),Z5221,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R Z1224 u20 20),Z6162,(R Z1224 u20 20),(R Z1224 u20 20)⟩,⟨Z2070,Z7315,Z2070,Z2070⟩,(R u124 Z3080 124)⟩,⟨⟨Z383,(R (R Z5373 u20 20) u84 84),Z383,Z383⟩,⟨Z1389,Z6494,Z1389,Z1389⟩,⟨(R u45 Z2395 45),(R (R Z7464 u16 16) u80 80),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3395⟩,⟨⟨(R u44 Z569 44),Z5528,(R u44 Z569 44),(R u44 Z569 44)⟩,⟨(R u29 Z1555 29),(R Z6847 u128 128),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2613 113),Z7676,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3675⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4837,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1125,Z5859,Z1125,Z1125⟩,⟨Z1850,(R (R Z7078 u16 16) u80 80),Z1850,Z1850⟩,Z2860⟩,⟨⟨(R u14 Z267 14),Z5264,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨Z1251,Z6254,Z1251,Z1251⟩,⟨(R u44 (R u42 Z2151 42) 44),(R (R Z7402 u16 16) u80 80),(R u44 (R u42 Z2151 42) 44),(R u44 (R u42 Z2151 42) 44)⟩,(R (R u126 (R Z3207 u125 125) 126) u128 128)⟩,⟨⟨(R Z429 u13 13),(R (R Z5414 u20 20) u84 84),(R Z429 u13 13),(R Z429 u13 13)⟩,⟨Z1413,Z6594,Z1413,Z1413⟩,⟨(R (R (R Z2487 u80 80) u108 108) u128 128),Z7492,(R (R (R Z2487 u80 80) u108 108) u128 128),(R (R (R Z2487 u80 80) u108 108) u128 128)⟩,Z3488⟩,⟨⟨(R (R Z616 u80 80) u108 108),(R (R Z5560 u39 39) u103 103),(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R u93 Z1593 93),(R Z6880 u128 128),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u124 Z2665 124),(R Z7726 u128 128),(R u124 Z2665 124),(R u124 Z2665 124)⟩,Z3794⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4875,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1154,Z6018,Z1154,Z1154⟩,⟨Z1924,(R (R Z7199 u16 16) u80 80),Z1924,Z1924⟩,(R Z2892 u128 128)⟩,⟨⟨Z314,(R (R Z5317 u20 20) u84 84),Z314,Z314⟩,⟨Z1315,(R (R Z6326 u16 16) u80 80),Z1315,Z1315⟩,⟨(R Z2240 u108 108),(R (R (R Z7422 u16 16) u80 80) u128 128),(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z3273⟩,⟨⟨(R (R Z507 u78 78) u106 106),Z5442,(R (R Z507 u78 78) u106 106),(R (R Z507 u78 78) u106 106)⟩,⟨(R u124 Z1458 124),(R Z6747 u128 128),(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u49 Z2526 49),(R Z7538 u128 128),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3540⟩,⟨⟨(R Z774 u80 80),Z5611,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R (R Z1658 u80 80) u128 128),(R (R Z6934 u16 16) u80 80),(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨(R u126 Z2768 126),Z7764,(R u126 Z2768 126),(R u126 Z2768 126)⟩,Z3857⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4992,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1196,Z6079,Z1196,Z1196⟩,⟨Z1974,Z7251,Z1974,Z1974⟩,Z3012⟩,⟨⟨Z353,(R (R Z5341 u20 20) u84 84),Z353,Z353⟩,⟨Z1354,Z6394,Z1354,Z1354⟩,⟨(R u109 Z2317 109),(R (R Z7444 u16 16) u80 80),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3337⟩,⟨⟨Z544,(R (R Z5473 u39 39) u103 103),Z544,Z544⟩,⟨(R (R u93 Z1499 93) u125 125),Z6796,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨Z2575,Z7638,Z2575,Z2575⟩,Z3614⟩,⟨⟨(R (R Z957 u17 17) u20 20),Z5711,(R (R Z957 u17 17) u20 20),(R (R Z957 u17 17) u20 20)⟩,⟨(R (R Z1791 u33 33) u39 39),Z6962,(R (R Z1791 u33 33) u39 39),(R (R Z1791 u33 33) u39 39)⟩,⟨Z2815,Z7833,Z2815,Z2815⟩,Z4750⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4786 u20 20) u84 84),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z980,Z5724,Z980,Z980⟩,⟨(R (R Z1814 u97 97) u103 103),Z6976,(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,Z2828⟩,⟨⟨(R Z167 u20 20),(R (R Z5194 u20 20) u84 84),(R Z167 u20 20),(R Z167 u20 20)⟩,⟨Z1201,Z6102,Z1201,Z1201⟩,⟨Z2044,(R (R Z7294 u16 16) u80 80),Z2044,Z2044⟩,(R u124 Z3029 124)⟩,⟨⟨Z360,(R (R Z5351 u20 20) u84 84),Z360,Z360⟩,⟨Z1360,Z6426,Z1360,Z1360⟩,⟨(R u109 Z2324 109),(R (R Z7450 u16 16) u80 80),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3355⟩,⟨⟨Z551,(R (R Z5482 u39 39) u103 103),Z551,Z551⟩,⟨(R u29 Z1505 29),Z6820,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2586 49),Z7647,(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3632⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4813,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1098,(R (R Z5790 u39 39) u103 103),Z1098,Z1098⟩,⟨Z1831,(R Z7030 u128 128),Z1831,Z1831⟩,Z2848⟩,⟨⟨(R Z218 u13 13),Z5234,(R Z218 u13 13),(R Z218 u13 13)⟩,⟨Z1231,Z6186,Z1231,Z1231⟩,⟨Z2075,Z7340,Z2075,Z2075⟩,(R (R u124 Z3100 124) u128 128)⟩,⟨⟨Z392,(R (R Z5381 u20 20) u84 84),Z392,Z392⟩,⟨Z1396,Z6534,Z1396,Z1396⟩,⟨(R u109 Z2420 109),(R (R Z7475 u16 16) u80 80),(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3451⟩,⟨⟨(R u44 Z580 44),Z5536,(R u44 Z580 44),(R u44 Z580 44)⟩,⟨(R u29 Z1566 29),Z6854,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨Z2626,(R Z7684 u128 128),Z2626,Z2626⟩,Z3729⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4849,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1136,Z5962,Z1136,Z1136⟩,⟨Z1860,(R (R Z7173 u16 16) u80 80),Z1860,Z1860⟩,Z2872⟩,⟨⟨Z286,Z5281,Z286,Z286⟩,⟨(R u29 Z1260 29),Z6282,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R u44 Z2197 44),(R (R Z7408 u16 16) u80 80),(R u44 Z2197 44),(R u44 Z2197 44)⟩,Z3233⟩,⟨⟨Z455,(R (R Z5423 u39 39) u103 103),Z455,Z455⟩,⟨(R (R Z1437 u20 20) u60 60),Z6666,(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨(R u113 Z2506 113),(R Z7511 u128 128),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3496⟩,⟨⟨(R (R (R u14 (R Z694 u13 13) 14) u16 16) u46 46),Z5580,(R (R (R u14 (R Z694 u13 13) 14) u16 16) u46 46),(R (R (R u14 (R Z694 u13 13) 14) u16 16) u46 46)⟩,⟨Z1624,Z6895,Z1624,Z1624⟩,⟨(R u49 Z2682 49),Z7739,(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3813⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4900,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1167,Z6038,Z1167,Z1167⟩,⟨(R Z1950 u46 46),Z7209,(R Z1950 u46 46),(R Z1950 u46 46)⟩,(R u113 Z2934 113)⟩,⟨⟨Z331,(R (R Z5326 u20 20) u84 84),Z331,Z331⟩,⟨Z1330,(R (R Z6343 u16 16) u80 80),Z1330,Z1330⟩,⟨(R u44 Z2247 44),(R (R Z7429 u16 16) u80 80),(R u44 Z2247 44),(R u44 Z2247 44)⟩,Z3317⟩,⟨⟨Z512,Z5450,Z512,Z512⟩,⟨(R u29 (R Z1483 u13 13) 29),(R (R Z6764 u16 16) u80 80),(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u49 Z2532 49),Z7574,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3574⟩,⟨⟨(R (R Z905 u17 17) u20 20),(R (R Z5631 u39 39) u103 103),(R (R Z905 u17 17) u20 20),(R (R Z905 u17 17) u20 20)⟩,⟨Z1751,(R (R Z6940 u16 16) u80 80),Z1751,Z1751⟩,⟨(R u126 Z2775 126),Z7782,(R u126 Z2775 126),(R u126 Z2775 126)⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R (R Z4791 u20 20) u39 39) u84 84) u103 103),(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R (R Z986 u81 81) u84 84),Z5739,(R (R Z986 u81 81) u84 84),(R (R Z986 u81 81) u84 84)⟩,⟨Z1819,Z6995,Z1819,Z1819⟩,(R Z2836 u103 103)⟩,⟨⟨Z178,(R (R (R (R Z5200 u20 20) u39 39) u84 84) u103 103),Z178,Z178⟩,⟨Z1209,Z6118,Z1209,Z1209⟩,⟨Z2050,(R (R Z7303 u16 16) u80 80),Z2050,Z2050⟩,(R u124 Z3033 124)⟩,⟨⟨Z369,(R (R (R (R Z5355 u20 20) u39 39) u84 84) u103 103),Z369,Z369⟩,⟨Z1368,(R Z6446 u128 128),Z1368,Z1368⟩,⟨(R u126 (R u109 Z2358 109) 126),(R (R Z7455 u16 16) u80 80),(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩,Z3372⟩,⟨⟨Z560,Z5498,Z560,Z560⟩,⟨(R u93 Z1528 93),Z6829,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2590 49),Z7654,(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3641⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4818 u39 39) u103 103),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1111,Z5806,Z1111,Z1111⟩,⟨(R u44 Z1835 44),(R (R Z7069 u16 16) u80 80),(R u44 Z1835 44),(R u44 Z1835 44)⟩,Z2852⟩,⟨⟨Z244,Z5243,Z244,Z244⟩,⟨Z1241,Z6202,Z1241,Z1241⟩,⟨(R Z2079 u103 103),(R Z7361 u128 128),(R Z2079 u103 103),(R Z2079 u103 103)⟩,(R (R u124 (R Z3104 u108 108) 124) u128 128)⟩,⟨⟨(R Z401 u80 80),(R (R (R (R Z5392 u20 20) u39 39) u84 84) u103 103),(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1406,Z6558,Z1406,Z1406⟩,⟨(R u44 Z2452 44),(R (R Z7481 u16 16) u80 80),(R u44 Z2452 44),(R u44 Z2452 44)⟩,Z3456⟩,⟨⟨Z594,(R (R Z5543 u39 39) u103 103),Z594,Z594⟩,⟨(R u93 Z1580 93),Z6869,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R Z2651 u20 20),Z7693,(R Z2651 u20 20),(R Z2651 u20 20)⟩,Z3758⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4859,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1142,Z5978,Z1142,Z1142⟩,⟨Z1867,(R (R Z7190 u16 16) u80 80),Z1867,Z1867⟩,Z2879⟩,⟨⟨Z296,(R (R Z5291 u39 39) u103 103),Z296,Z296⟩,⟨(R u93 Z1287 93),(R (R Z6295 u16 16) u80 80),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2230,(R (R Z7413 u16 16) u80 80),Z2230,Z2230⟩,Z3257⟩,⟨⟨(R u42 (R u14 Z472 14) 42),Z5431,(R u42 (R u14 Z472 14) 42),(R u42 (R u14 Z472 14) 42)⟩,⟨(R u124 Z1443 124),(R Z6710 u128 128),(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u113 Z2512 113),Z7522,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3503⟩,⟨⟨(R (R Z747 u13 13) u16 16),Z5597,(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨(R Z1631 u16 16),Z6905,(R Z1631 u16 16),(R Z1631 u16 16)⟩,⟨Z2734,Z7754,Z2734,Z2734⟩,Z3824⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R (R (R Z4944 u20 20) u39 39) u84 84) u103 103),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1179,Z6050,Z1179,Z1179⟩,⟨Z1963,Z7234,Z1963,Z1963⟩,(R u126 (R u124 Z2973 124) 126)⟩,⟨⟨Z343,(R (R Z5330 u20 20) u84 84),Z343,Z343⟩,⟨Z1344,Z6358,Z1344,Z1344⟩,⟨(R u44 (R u42 Z2255 42) 44),(R (R (R Z7433 u16 16) u80 80) u128 128),(R u44 (R u42 Z2255 42) 44),(R u44 (R u42 Z2255 42) 44)⟩,Z3321⟩,⟨⟨Z525,Z5460,Z525,Z525⟩,⟨(R u93 Z1487 93),(R (R Z6782 u16 16) u80 80),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u113 Z2552 113),Z7599,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3585⟩,⟨⟨Z928,Z5659,Z928,Z928⟩,⟨(R (R Z1762 u97 97) u106 106),(R (R (R Z6945 u16 16) u80 80) u128 128),(R (R Z1762 u97 97) u106 106),(R (R Z1762 u97 97) u106 106)⟩,⟨Z2779,Z7787,Z2779,Z2779⟩,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4799,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u29 Z1051 29),Z5749,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨(R u44 Z1823 44),Z7003,(R u44 Z1823 44),(R u44 Z1823 44)⟩,Z2840⟩,⟨⟨(R Z188 u84 84),(R (R Z5214 u39 39) u103 103),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1216,Z6138,Z1216,Z1216⟩,⟨Z2067,Z7309,Z2067,Z2067⟩,Z3044⟩,⟨⟨(R Z379 u16 16),(R (R Z5363 u20 20) u84 84),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1380,Z6470,Z1380,Z1380⟩,⟨(R u45 Z2385 45),(R (R Z7459 u16 16) u80 80),(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3385⟩,⟨⟨Z564,Z5523,Z564,Z564⟩,⟨(R u126 (R u93 Z1535 93) 126),Z6842,(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨(R u113 Z2604 113),(R Z7659 u128 128),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3647⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4829,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1117,(R (R Z5824 u39 39) u103 103),Z1117,Z1117⟩,⟨Z1845,(R (R Z7074 u16 16) u80 80),Z1845,Z1845⟩,Z2857⟩,⟨⟨(R u14 Z262 14),Z5257,(R u14 Z262 14),(R u14 Z262 14)⟩,⟨(R Z1248 u84 84),Z6238,(R Z1248 u84 84),(R Z1248 u84 84)⟩,⟨(R u109 Z2122 109),(R (R Z7399 u16 16) u80 80),(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R u126 Z3203 126)⟩,⟨⟨(R Z405 u80 80),(R (R Z5404 u20 20) u84 84),(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1410,Z6578,Z1410,Z1410⟩,⟨(R (R (R Z2484 u80 80) u108 108) u128 128),(R (R Z7486 u16 16) u80 80),(R (R (R Z2484 u80 80) u108 108) u128 128),(R (R (R Z2484 u80 80) u108 108) u128 128)⟩,Z3464⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z5553,(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R u93 Z1590 93),Z6875,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u124 Z2659 124),(R Z7704 u128 128),(R u124 Z2659 124),(R u124 Z2659 124)⟩,Z3764⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4868 u39 39) u103 103),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1146,Z5998,Z1146,Z1146⟩,⟨(R u45 Z1880 45),(R (R Z7194 u16 16) u80 80),(R u45 Z1880 45),(R u45 Z1880 45)⟩,(R Z2888 u128 128)⟩,⟨⟨Z300,(R (R Z5313 u20 20) u84 84),Z300,Z300⟩,⟨Z1307,(R (R Z6310 u16 16) u80 80),Z1307,Z1307⟩,⟨(R Z2237 u108 108),(R (R Z7418 u16 16) u80 80),(R Z2237 u108 108),(R Z2237 u108 108)⟩,(R (R Z3261 u125 125) u128 128)⟩,⟨⟨Z488,(R (R Z5435 u39 39) u103 103),Z488,Z488⟩,⟨Z1451,Z6721,Z1451,Z1451⟩,⟨(R u49 Z2523 49),Z7529,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3528⟩,⟨⟨(R Z771 u80 80),Z5604,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R (R Z1655 u80 80) u128 128),(R Z6931 u128 128),(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R Z2758 u62 62),Z7760,(R Z2758 u62 62),(R Z2758 u62 62)⟩,Z3841⟩⟩,⟨⟨⟨Z146,(R (R Z4971 u39 39) u103 103),Z146,Z146⟩,⟨Z1192,Z6066,Z1192,Z1192⟩,⟨Z1971,Z7239,Z1971,Z1971⟩,(R u126 (R u124 Z2985 124) 126)⟩,⟨⟨(R Z350 u103 103),(R (R Z5336 u20 20) u84 84),(R Z350 u103 103),(R Z350 u103 103)⟩,⟨Z1350,Z6383,Z1350,Z1350⟩,⟨(R u109 Z2313 109),(R (R Z7440 u16 16) u80 80),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3327⟩,⟨⟨Z541,Z5467,Z541,Z541⟩,⟨(R u93 Z1493 93),(R (R Z6789 u16 16) u80 80),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2556 113),Z7633,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3595⟩,⟨⟨(R (R Z933 u81 81) u84 84),(R (R Z5683 u39 39) u103 103),(R (R Z933 u81 81) u84 84),(R (R Z933 u81 81) u84 84)⟩,⟨(R (R Z1787 u33 33) u39 39),Z6954,(R (R Z1787 u33 33) u39 39),(R (R Z1787 u33 33) u39 39)⟩,⟨Z2796,(R Z7793 u128 128),Z2796,Z2796⟩,(R (R Z4735 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨Z35,Z4803,Z35,Z35⟩,⟨(R u93 Z1082 93),(R (R Z5762 u39 39) u103 103),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u44 Z1827 44),Z7012,(R u44 Z1827 44),(R u44 Z1827 44)⟩,Z2844⟩,⟨⟨(R Z192 u84 84),Z5223,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R Z1226 u20 20),Z6170,(R Z1226 u20 20),(R Z1226 u20 20)⟩,⟨Z2071,Z7318,Z2071,Z2071⟩,(R u124 Z3082 124)⟩,⟨⟨Z385,(R (R (R (R Z5374 u20 20) u39 39) u84 84) u103 103),Z385,Z385⟩,⟨Z1391,Z6498,Z1391,Z1391⟩,⟨(R u45 Z2398 45),(R (R Z7465 u16 16) u80 80),(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3408⟩,⟨⟨Z573,Z5531,Z573,Z573⟩,⟨(R u29 Z1556 29),Z6848,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2614 113),(R Z7677 u128 128),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3689⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4838,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1128,Z5907,Z1128,Z1128⟩,⟨Z1851,(R (R Z7080 u16 16) u80 80),Z1851,Z1851⟩,Z2864⟩,⟨⟨Z270,Z5267,Z270,Z270⟩,⟨(R Z1252 u84 84),Z6258,(R Z1252 u84 84),(R Z1252 u84 84)⟩,⟨(R u44 (R u42 Z2152 42) 44),(R (R Z7403 u16 16) u80 80),(R u44 (R u42 Z2152 42) 44),(R u44 (R u42 Z2152 42) 44)⟩,(R (R u126 (R Z3208 u125 125) 126) u128 128)⟩,⟨⟨(R u65 Z434 65),Z5419,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1414,Z6606,Z1414,Z1414⟩,⟨(R u49 Z2490 49),Z7496,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3489⟩,⟨⟨(R (R Z617 u80 80) u108 108),(R (R Z5562 u39 39) u103 103),(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨(R u93 Z1594 93),(R Z6882 u128 128),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u124 Z2668 124),Z7735,(R u124 Z2668 124),(R u124 Z2668 124)⟩,Z3795⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4877 u39 39) u103 103),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1155,Z6022,Z1155,Z1155⟩,⟨Z1936,(R (R Z7200 u16 16) u80 80),Z1936,Z1936⟩,Z2916⟩,⟨⟨Z321,(R (R Z5318 u20 20) u84 84),Z321,Z321⟩,⟨Z1318,(R (R Z6330 u16 16) u80 80),Z1318,Z1318⟩,⟨Z2241,(R (R Z7424 u16 16) u80 80),Z2241,Z2241⟩,Z3274⟩,⟨⟨(R (R Z508 u78 78) u106 106),Z5444,(R (R Z508 u78 78) u106 106),(R (R Z508 u78 78) u106 106)⟩,⟨(R Z1460 u84 84),(R (R Z6749 u16 16) u80 80),(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨(R u49 Z2528 49),Z7555,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3545⟩,⟨⟨Z776,(R (R Z5617 u39 39) u103 103),Z776,Z776⟩,⟨Z1712,(R (R Z6935 u16 16) u80 80),Z1712,Z1712⟩,⟨(R u126 Z2769 126),(R Z7765 u128 128),(R u126 Z2769 126),(R u126 Z2769 126)⟩,Z3861⟩⟩,⟨⟨⟨Z163,(R (R Z5004 u39 39) u103 103),Z163,Z163⟩,⟨Z1197,Z6086,Z1197,Z1197⟩,⟨Z1976,Z7253,Z1976,Z1976⟩,Z3018⟩,⟨⟨Z354,(R (R Z5342 u20 20) u84 84),Z354,Z354⟩,⟨Z1355,Z6402,Z1355,Z1355⟩,⟨(R u109 Z2318 109),(R (R Z7445 u16 16) u80 80),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3339⟩,⟨⟨Z545,Z5475,Z545,Z545⟩,⟨Z1500,(R Z6805 u128 128),Z1500,Z1500⟩,⟨(R u49 Z2576 49),(R Z7642 u128 128),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3615⟩,⟨⟨(R (R Z959 u17 17) u20 20),Z5713,(R (R Z959 u17 17) u20 20),(R (R Z959 u17 17) u20 20)⟩,⟨Z1799,Z6966,Z1799,Z1799⟩,⟨Z2817,(R Z7836 u128 128),Z2817,Z2817⟩,(R (R Z4768 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4788 u20 20) u84 84),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R (R Z983 u81 81) u84 84),(R (R Z5726 u39 39) u103 103),(R (R Z983 u81 81) u84 84),(R (R Z983 u81 81) u84 84)⟩,⟨(R Z1815 u97 97),Z6977,(R Z1815 u97 97),(R Z1815 u97 97)⟩,Z2831⟩,⟨⟨Z172,(R (R Z5196 u20 20) u84 84),Z172,Z172⟩,⟨Z1203,Z6106,Z1203,Z1203⟩,⟨Z2045,(R (R Z7295 u16 16) u80 80),Z2045,Z2045⟩,(R u124 Z3030 124)⟩,⟨⟨Z363,(R (R Z5352 u20 20) u84 84),Z363,Z363⟩,⟨Z1362,Z6434,Z1362,Z1362⟩,⟨(R u109 Z2326 109),(R (R Z7451 u16 16) u80 80),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3357⟩,⟨⟨Z555,(R (R Z5484 u39 39) u103 103),Z555,Z555⟩,⟨(R u29 (R u14 Z1506 14) 29),Z6823,(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u49 Z2587 49),Z7648,(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3633⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4815,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1102,(R (R Z5792 u39 39) u103 103),Z1102,Z1102⟩,⟨(R u44 Z1832 44),(R (R Z7038 u16 16) u80 80),(R u44 Z1832 44),(R u44 Z1832 44)⟩,Z2849⟩,⟨⟨(R u65 Z221 65),Z5236,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1235,Z6190,Z1235,Z1235⟩,⟨Z2076,Z7348,Z2076,Z2076⟩,(R (R u124 (R Z3101 u108 108) 124) u128 128)⟩,⟨⟨Z395,(R (R (R (R Z5382 u20 20) u39 39) u84 84) u103 103),Z395,Z395⟩,⟨Z1400,Z6538,Z1400,Z1400⟩,⟨(R u109 Z2421 109),(R (R Z7477 u16 16) u80 80),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3452⟩,⟨⟨(R u44 Z581 44),Z5538,(R u44 Z581 44),(R u44 Z581 44)⟩,⟨(R u29 Z1567 29),(R Z6855 u128 128),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨Z2628,Z7688,Z2628,Z2628⟩,Z3730⟩⟩,⟨⟨⟨Z88,(R (R Z4851 u39 39) u103 103),Z88,Z88⟩,⟨Z1137,Z5966,Z1137,Z1137⟩,⟨Z1863,Z7174,Z1863,Z1863⟩,Z2873⟩,⟨⟨Z289,Z5284,Z289,Z289⟩,⟨(R u29 Z1261 29),Z6286,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u44 Z2198 44),(R (R Z7409 u16 16) u80 80),(R u44 Z2198 44),(R u44 Z2198 44)⟩,Z3234⟩,⟨⟨Z459,Z5425,Z459,Z459⟩,⟨(R (R Z1438 u20 20) u60 60),Z6694,(R (R Z1438 u20 20) u60 60),(R (R Z1438 u20 20) u60 60)⟩,⟨(R u113 Z2507 113),Z7512,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3498⟩,⟨⟨(R (R (R u14 (R Z695 u13 13) 14) u16 16) u46 46),Z5583,(R (R (R u14 (R Z695 u13 13) 14) u16 16) u46 46),(R (R (R u14 (R Z695 u13 13) 14) u16 16) u46 46)⟩,⟨(R Z1627 u16 16),Z6896,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u113 Z2708 113),(R Z7740 u128 128),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3818⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4939 u20 20) u84 84),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1170,(R (R Z6042 u16 16) u80 80),Z1170,Z1170⟩,⟨Z1956,Z7212,Z1956,Z1956⟩,(R Z2942 u125 125)⟩,⟨⟨Z332,(R (R Z5327 u20 20) u84 84),Z332,Z332⟩,⟨Z1335,(R (R (R Z6346 u16 16) u80 80) u128 128),Z1335,Z1335⟩,⟨(R u44 Z2249 44),(R (R Z7430 u16 16) u80 80),(R u44 Z2249 44),(R u44 Z2249 44)⟩,Z3318⟩,⟨⟨Z519,Z5453,Z519,Z519⟩,⟨(R u93 Z1484 93),Z6769,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u113 Z2549 113),Z7592,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3575⟩,⟨⟨(R (R Z906 u17 17) u20 20),Z5642,(R (R Z906 u17 17) u20 20),(R (R Z906 u17 17) u20 20)⟩,⟨(R (R Z1759 u97 97) u106 106),(R (R Z6941 u16 16) u80 80),(R (R Z1759 u97 97) u106 106),(R (R Z1759 u97 97) u106 106)⟩,⟨Z2776,Z7783,Z2776,Z2776⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4793 u20 20) u84 84),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z988 u81 81),Z5742,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R u44 Z1820 44),Z6996,(R u44 Z1820 44),(R u44 Z1820 44)⟩,(R Z2837 u103 103)⟩,⟨⟨Z180,(R (R Z5204 u20 20) u84 84),Z180,Z180⟩,⟨Z1210,Z6122,Z1210,Z1210⟩,⟨(R Z2052 u39 39),(R (R Z7305 u16 16) u80 80),(R Z2052 u39 39),(R Z2052 u39 39)⟩,(R u124 Z3034 124)⟩,⟨⟨Z372,(R (R Z5357 u20 20) u84 84),Z372,Z372⟩,⟨Z1369,Z6454,Z1369,Z1369⟩,⟨(R u126 (R u109 Z2363 109) 126),(R (R Z7456 u16 16) u80 80),(R u126 (R u109 Z2363 109) 126),(R u126 (R u109 Z2363 109) 126)⟩,Z3373⟩,⟨⟨Z561,Z5505,Z561,Z561⟩,⟨(R u126 (R u93 Z1530 93) 126),(R Z6838 u128 128),(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨(R u49 Z2591 49),Z7655,(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3642⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4822,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1113,Z5807,Z1113,Z1113⟩,⟨(R u44 Z1836 44),(R (R Z7070 u16 16) u80 80),(R u44 Z1836 44),(R u44 Z1836 44)⟩,Z2853⟩,⟨⟨Z247,Z5246,Z247,Z247⟩,⟨Z1242,Z6210,Z1242,Z1242⟩,⟨(R Z2080 u103 103),Z7389,(R Z2080 u103 103),(R Z2080 u103 103)⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨Z402,(R (R (R (R Z5393 u20 20) u39 39) u84 84) u103 103),Z402,Z402⟩,⟨Z1407,Z6562,Z1407,Z1407⟩,⟨(R (R Z2459 u16 16) u46 46),(R (R (R Z7482 u16 16) u80 80) u128 128),(R (R Z2459 u16 16) u46 46),(R (R Z2459 u16 16) u46 46)⟩,Z3460⟩,⟨⟨Z599,Z5547,Z599,Z599⟩,⟨(R u93 Z1581 93),Z6870,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R (R Z2652 u20 20) u60 60),(R Z7696 u128 128),(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩,Z3759⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4860 u39 39) u103 103),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1143,Z5986,Z1143,Z1143⟩,⟨(R Z1868 u108 108),(R (R Z7191 u16 16) u80 80),(R Z1868 u108 108),(R Z1868 u108 108)⟩,Z2882⟩,⟨⟨(R Z297 u78 78),Z5299,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u93 Z1292 93),(R (R Z6298 u16 16) u80 80),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2233,(R (R Z7414 u16 16) u80 80),Z2233,Z2233⟩,(R (R Z3258 u125 125) u128 128)⟩,⟨⟨(R u42 Z475 42),Z5432,(R u42 Z475 42),(R u42 Z475 42)⟩,⟨Z1445,Z6714,Z1445,Z1445⟩,⟨(R u113 Z2515 113),Z7525,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3505⟩,⟨⟨(R (R Z748 u13 13) u16 16),Z5599,(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨(R Z1632 u16 16),Z6908,(R Z1632 u16 16),(R Z1632 u16 16)⟩,⟨Z2744,Z7757,Z2744,Z2744⟩,Z3825⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4946 u20 20) u84 84),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1180,Z6054,Z1180,Z1180⟩,⟨Z1966,Z7236,Z1966,Z1966⟩,(R u124 Z2976 124)⟩,⟨⟨Z347,(R (R Z5331 u20 20) u84 84),Z347,Z347⟩,⟨Z1347,Z6362,Z1347,Z1347⟩,⟨(R u44 (R u42 Z2257 42) 44),(R (R Z7434 u16 16) u80 80),(R u44 (R u42 Z2257 42) 44),(R u44 (R u42 Z2257 42) 44)⟩,Z3323⟩,⟨⟨Z531,Z5463,Z531,Z531⟩,⟨(R u93 Z1489 93),(R (R Z6783 u16 16) u80 80),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u113 Z2553 113),Z7600,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3589⟩,⟨⟨(R (R Z930 u81 81) u84 84),(R (R Z5664 u39 39) u103 103),(R (R Z930 u81 81) u84 84),(R (R Z930 u81 81) u84 84)⟩,⟨(R (R Z1763 u97 97) u106 106),Z6946,(R (R Z1763 u97 97) u106 106),(R (R Z1763 u97 97) u106 106)⟩,⟨(R u126 Z2780 126),Z7788,(R u126 Z2780 126),(R u126 Z2780 126)⟩,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4800,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u93 Z1070 93),(R (R Z5753 u39 39) u103 103),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1824,Z7004,Z1824,Z1824⟩,Z2841⟩,⟨⟨Z189,Z5216,Z189,Z189⟩,⟨Z1217,Z6146,Z1217,Z1217⟩,⟨Z2068,Z7310,Z2068,Z2068⟩,Z3045⟩,⟨⟨Z380,(R (R (R (R Z5365 u20 20) u39 39) u84 84) u103 103),Z380,Z380⟩,⟨Z1383,Z6478,Z1383,Z1383⟩,⟨(R u45 Z2386 45),(R (R (R Z7460 u16 16) u80 80) u128 128),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3390⟩,⟨⟨Z565,(R (R Z5524 u39 39) u103 103),Z565,Z565⟩,⟨Z1553,Z6843,Z1553,Z1553⟩,⟨(R u113 Z2605 113),Z7673,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4830 u39 39) u103 103),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1119,(R (R Z5827 u39 39) u103 103),Z1119,Z1119⟩,⟨Z1847,(R (R Z7076 u16 16) u80 80),Z1847,Z1847⟩,Z2858⟩,⟨⟨Z263,Z5259,Z263,Z263⟩,⟨(R Z1249 u84 84),Z6242,(R Z1249 u84 84),(R Z1249 u84 84)⟩,⟨(R u44 (R u42 Z2138 42) 44),(R (R Z7400 u16 16) u80 80),(R u44 (R u42 Z2138 42) 44),(R u44 (R u42 Z2138 42) 44)⟩,(R (R u126 (R Z3205 u125 125) 126) u128 128)⟩,⟨⟨Z406,(R (R Z5407 u20 20) u84 84),Z406,Z406⟩,⟨Z1411,Z6586,Z1411,Z1411⟩,⟨(R (R Z2485 u80 80) u128 128),(R (R (R Z7487 u16 16) u80 80) u128 128),(R (R Z2485 u80 80) u128 128),(R (R Z2485 u80 80) u128 128)⟩,Z3465⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z5555,(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R u93 Z1591 93),(R Z6877 u128 128),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2660,(R Z7711 u128 128),Z2660,Z2660⟩,Z3765⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4871,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1147,Z6006,Z1147,Z1147⟩,⟨(R u109 Z1905 109),(R (R Z7196 u16 16) u80 80),(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R Z2890 u128 128)⟩,⟨⟨Z306,(R (R Z5314 u20 20) u84 84),Z306,Z306⟩,⟨Z1309,(R (R Z6314 u16 16) u80 80),Z1309,Z1309⟩,⟨(R Z2238 u108 108),(R (R Z7419 u16 16) u80 80),(R Z2238 u108 108),(R Z2238 u108 108)⟩,(R Z3263 u125 125)⟩,⟨⟨Z499,Z5437,Z499,Z499⟩,⟨(R u124 Z1452 124),Z6729,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u49 Z2524 49),(R Z7530 u128 128),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3531⟩,⟨⟨(R Z772 u80 80),Z5607,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R (R Z1656 u80 80) u128 128),(R (R Z6932 u16 16) u80 80),(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨(R Z2760 u62 62),(R Z7762 u128 128),(R Z2760 u62 62),(R Z2760 u62 62)⟩,Z3847⟩⟩,⟨⟨⟨Z148,Z4978,Z148,Z148⟩,⟨Z1193,Z6070,Z1193,Z1193⟩,⟨Z1972,Z7242,Z1972,Z1972⟩,(R u126 Z2990 126)⟩,⟨⟨(R Z351 u103 103),(R (R Z5339 u20 20) u84 84),(R Z351 u103 103),(R Z351 u103 103)⟩,⟨Z1352,Z6386,Z1352,Z1352⟩,⟨(R u109 Z2314 109),(R (R Z7442 u16 16) u80 80),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3328⟩,⟨⟨Z542,Z5469,Z542,Z542⟩,⟨(R u93 Z1494 93),(R (R Z6791 u16 16) u80 80),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2557 113),Z7634,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3596⟩,⟨⟨(R Z934 u81 81),(R (R Z5686 u39 39) u103 103),(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R (R Z1788 u33 33) u39 39),Z6955,(R (R Z1788 u33 33) u39 39),(R (R Z1788 u33 33) u39 39)⟩,⟨Z2809,(R Z7795 u128 128),Z2809,Z2809⟩,Z4738⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z4805 u39 39) u103 103),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u93 Z1083 93),(R (R Z5763 u39 39) u103 103),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1828,Z7014,Z1828,Z1828⟩,Z2845⟩,⟨⟨(R Z193 u84 84),(R (R Z5227 u39 39) u103 103),(R Z193 u84 84),(R Z193 u84 84)⟩,⟨(R Z1227 u20 20),(R (R Z6174 u16 16) u80 80),(R Z1227 u20 20),(R Z1227 u20 20)⟩,⟨Z2072,(R Z7319 u128 128),Z2072,Z2072⟩,(R u124 Z3087 124)⟩,⟨⟨Z386,(R (R Z5376 u20 20) u84 84),Z386,Z386⟩,⟨Z1392,Z6502,Z1392,Z1392⟩,⟨(R u109 Z2409 109),(R (R Z7466 u16 16) u80 80),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3422⟩,⟨⟨(R u44 Z574 44),Z5532,(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R u29 Z1557 29),Z6850,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2615 113),Z7678,(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3690⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4840,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1132,Z5915,Z1132,Z1132⟩,⟨Z1854,(R (R (R Z7081 u16 16) u80 80) u128 128),Z1854,Z1854⟩,Z2867⟩,⟨⟨Z276,Z5268,Z276,Z276⟩,⟨(R Z1253 u84 84),Z6262,(R Z1253 u84 84),(R Z1253 u84 84)⟩,⟨(R u42 Z2156 42),(R (R Z7405 u16 16) u80 80),(R u42 Z2156 42),(R u42 Z2156 42)⟩,(R u126 (R Z3209 u125 125) 126)⟩,⟨⟨(R u65 Z440 65),Z5420,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1416,Z6614,Z1416,Z1416⟩,⟨(R u49 Z2491 49),Z7502,(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3491⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z5565 u39 39) u103 103),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1595 93),(R (R Z6886 u16 16) u80 80),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u124 Z2671 124),Z7736,(R u124 Z2671 124),(R u124 Z2671 124)⟩,Z3797⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4878 u39 39) u103 103),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1158,(R Z6026 u128 128),Z1158,Z1158⟩,⟨Z1937,(R (R (R Z7201 u16 16) u80 80) u128 128),Z1937,Z1937⟩,(R u113 Z2921 113)⟩,⟨⟨(R Z323 u39 39),(R (R (R (R Z5319 u20 20) u39 39) u84 84) u103 103),(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1321,(R (R Z6334 u16 16) u80 80),Z1321,Z1321⟩,⟨(R u44 (R u42 Z2243 42) 44),(R (R Z7425 u16 16) u80 80),(R u44 (R u42 Z2243 42) 44),(R u44 (R u42 Z2243 42) 44)⟩,Z3284⟩,⟨⟨(R Z509 u106 106),Z5445,(R Z509 u106 106),(R Z509 u106 106)⟩,⟨(R u29 Z1468 29),Z6754,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u49 Z2529 49),(R Z7560 u128 128),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3546⟩,⟨⟨Z883,(R (R Z5626 u39 39) u103 103),Z883,Z883⟩,⟨(R u42 Z1723 42),(R (R Z6936 u16 16) u80 80),(R u42 Z1723 42),(R u42 Z1723 42)⟩,⟨Z2770,(R Z7767 u128 128),Z2770,Z2770⟩,Z3866⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z5030 u39 39) u103 103),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1198,Z6090,Z1198,Z1198⟩,⟨Z2030,Z7259,Z2030,Z2030⟩,(R Z3023 u60 60)⟩,⟨⟨Z356,(R (R (R (R Z5344 u20 20) u39 39) u84 84) u103 103),Z356,Z356⟩,⟨Z1356,Z6410,Z1356,Z1356⟩,⟨(R u109 Z2319 109),(R (R Z7447 u16 16) u80 80),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3351⟩,⟨⟨Z546,Z5476,Z546,Z546⟩,⟨(R u29 Z1501 29),(R Z6817 u128 128),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2577 49),Z7643,(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3618⟩,⟨⟨(R (R Z960 u17 17) u20 20),(R (R Z5717 u39 39) u103 103),(R (R Z960 u17 17) u20 20),(R (R Z960 u17 17) u20 20)⟩,⟨Z1811,(R Z6970 u128 128),Z1811,Z1811⟩,⟨Z2818,(R Z7839 u128 128),Z2818,Z2818⟩,(R (R Z4776 u39 39) u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4789 u20 20) u84 84),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R (R Z984 u81 81) u84 84),(R (R Z5728 u39 39) u103 103),(R (R Z984 u81 81) u84 84),(R (R Z984 u81 81) u84 84)⟩,⟨(R (R Z1817 u97 97) u103 103),(R Z6981 u128 128),(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,(R Z2834 u103 103)⟩,⟨⟨Z174,(R (R Z5197 u20 20) u84 84),Z174,Z174⟩,⟨Z1204,(R (R Z6110 u16 16) u80 80),Z1204,Z1204⟩,⟨Z2047,(R (R Z7296 u16 16) u80 80),Z2047,Z2047⟩,(R u124 Z3031 124)⟩,⟨⟨Z365,(R (R Z5353 u20 20) u84 84),Z365,Z365⟩,⟨Z1364,Z6438,Z1364,Z1364⟩,⟨(R (R u109 Z2328 109) u125 125),(R (R (R Z7452 u16 16) u80 80) u128 128),(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩,Z3359⟩,⟨⟨Z557,(R (R Z5487 u39 39) u103 103),Z557,Z557⟩,⟨(R u29 (R u14 Z1508 14) 29),Z6825,(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u49 Z2588 49),Z7649,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3635⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4816,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1107,(R (R Z5795 u39 39) u103 103),Z1107,Z1107⟩,⟨(R u44 Z1833 44),(R (R Z7053 u16 16) u80 80),(R u44 Z1833 44),(R u44 Z1833 44)⟩,Z2850⟩,⟨⟨(R u65 Z232 65),(R (R Z5239 u39 39) u103 103),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1236,Z6194,Z1236,Z1236⟩,⟨(R Z2077 u103 103),(R Z7352 u128 128),(R Z2077 u103 103),(R Z2077 u103 103)⟩,(R u124 (R Z3102 u108 108) 124)⟩,⟨⟨Z398,(R (R Z5386 u20 20) u84 84),Z398,Z398⟩,⟨Z1402,Z6546,Z1402,Z1402⟩,⟨(R u109 Z2424 109),(R (R (R Z7478 u16 16) u80 80) u128 128),(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3454⟩,⟨⟨(R u44 Z585 44),Z5541,(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R u29 Z1568 29),Z6857,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R Z2649 u60 60),Z7689,(R Z2649 u60 60),(R Z2649 u60 60)⟩,Z3741⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4855,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1139,(R (R Z5970 u16 16) u80 80),Z1139,Z1139⟩,⟨(R Z1865 u108 108),Z7182,(R Z1865 u108 108),(R Z1865 u108 108)⟩,Z2876⟩,⟨⟨(R Z294 u78 78),(R (R Z5286 u39 39) u103 103),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u93 Z1281 93),(R Z6290 u128 128),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u44 Z2199 44),(R (R (R Z7410 u16 16) u80 80) u128 128),(R u44 Z2199 44),(R u44 Z2199 44)⟩,Z3235⟩,⟨⟨(R u42 (R u14 Z466 14) 42),Z5427,(R u42 (R u14 Z466 14) 42),(R u42 (R u14 Z466 14) 42)⟩,⟨(R (R Z1439 u20 20) u60 60),(R Z6698 u128 128),(R (R Z1439 u20 20) u60 60),(R (R Z1439 u20 20) u60 60)⟩,⟨(R u113 Z2508 113),Z7516,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3500⟩,⟨⟨(R (R u14 (R Z696 u13 13) 14) u46 46),(R (R Z5590 u39 39) u103 103),(R (R u14 (R Z696 u13 13) 14) u46 46),(R (R u14 (R Z696 u13 13) 14) u46 46)⟩,⟨(R Z1629 u16 16),Z6901,(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨(R u113 Z2714 113),Z7743,(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3821⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4940 u20 20) u84 84),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1172,(R (R Z6043 u16 16) u80 80),Z1172,Z1172⟩,⟨Z1961,Z7213,Z1961,Z1961⟩,Z2946⟩,⟨⟨Z334,(R (R Z5328 u20 20) u84 84),Z334,Z334⟩,⟨Z1341,Z6350,Z1341,Z1341⟩,⟨(R u44 Z2251 44),(R (R Z7431 u16 16) u80 80),(R u44 Z2251 44),(R u44 Z2251 44)⟩,Z3319⟩,⟨⟨Z522,Z5455,Z522,Z522⟩,⟨(R u93 Z1485 93),(R Z6778 u128 128),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u113 Z2550 113),Z7593,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3581⟩,⟨⟨(R (R Z907 u17 17) u20 20),Z5646,(R (R Z907 u17 17) u20 20),(R (R Z907 u17 17) u20 20)⟩,⟨(R (R Z1760 u97 97) u106 106),(R (R Z6942 u16 16) u80 80),(R (R Z1760 u97 97) u106 106),(R (R Z1760 u97 97) u106 106)⟩,⟨(R u126 Z2777 126),Z7785,(R u126 Z2777 126),(R u126 Z2777 126)⟩,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4794 u20 20) u84 84),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u29 Z1044 29),Z5743,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1821,Z6997,Z1821,Z1821⟩,(R Z2838 u103 103)⟩,⟨⟨Z182,(R (R Z5207 u20 20) u84 84),Z182,Z182⟩,⟨Z1211,Z6130,Z1211,Z1211⟩,⟨(R Z2053 u39 39),(R (R (R Z7306 u16 16) u80 80) u128 128),(R Z2053 u39 39),(R Z2053 u39 39)⟩,(R u124 Z3035 124)⟩,⟨⟨(R Z377 u16 16),(R (R Z5359 u20 20) u84 84),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1370,Z6458,Z1370,Z1370⟩,⟨Z2382,(R (R Z7457 u16 16) u80 80),Z2382,Z2382⟩,Z3375⟩,⟨⟨Z562,(R (R Z5513 u39 39) u103 103),Z562,Z562⟩,⟨(R u93 Z1531 93),Z6839,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2602 113),Z7656,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3644⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4825,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1114,Z5813,Z1114,Z1114⟩,⟨Z1837,(R (R Z7072 u16 16) u80 80),Z1837,Z1837⟩,Z2854⟩,⟨⟨(R u14 Z255 14),(R (R Z5250 u39 39) u103 103),(R u14 Z255 14),(R u14 Z255 14)⟩,⟨Z1243,Z6218,Z1243,Z1243⟩,⟨(R u45 (R u42 Z2084 42) 45),(R Z7396 u128 128),(R u45 (R u42 Z2084 42) 45),(R u45 (R u42 Z2084 42) 45)⟩,(R u45 (R u29 Z3124 29) 45)⟩,⟨⟨(R Z403 u80 80),(R (R (R (R Z5396 u20 20) u39 39) u84 84) u103 103),(R Z403 u80 80),(R Z403 u80 80)⟩,⟨Z1408,(R Z6566 u128 128),Z1408,Z1408⟩,⟨(R (R Z2482 u108 108) u128 128),(R (R Z7484 u16 16) u80 80),(R (R Z2482 u108 108) u128 128),(R (R Z2482 u108 108) u128 128)⟩,Z3462⟩,⟨⟨Z605,Z5550,Z605,Z605⟩,⟨(R u93 Z1582 93),Z6872,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R (R Z2653 u20 20) u60 60),Z7697,(R (R Z2653 u20 20) u60 60),(R (R Z2653 u20 20) u60 60)⟩,Z3762⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4862,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1144,Z5990,Z1144,Z1144⟩,⟨(R Z1869 u108 108),(R (R Z7192 u16 16) u80 80),(R Z1869 u108 108),(R Z1869 u108 108)⟩,Z2885⟩,⟨⟨(R Z298 u78 78),Z5302,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u93 Z1293 93),(R (R Z6302 u16 16) u80 80),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2235,(R (R Z7415 u16 16) u80 80),Z2235,Z2235⟩,(R (R Z3259 u125 125) u128 128)⟩,⟨⟨(R u42 (R u14 Z477 14) 42),Z5433,(R u42 (R u14 Z477 14) 42),(R u42 (R u14 Z477 14) 42)⟩,⟨(R u124 Z1446 124),Z6715,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),Z7526,(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩,Z3506⟩,⟨⟨Z767,(R (R Z5600 u39 39) u103 103),Z767,Z767⟩,⟨(R Z1653 u80 80),(R Z6916 u128 128),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨Z2750,(R Z7758 u128 128),Z2750,Z2750⟩,Z3826⟩⟩,⟨⟨⟨Z139,(R (R Z4951 u20 20) u84 84),Z139,Z139⟩,⟨Z1181,Z6058,Z1181,Z1181⟩,⟨Z1967,(R Z7237 u128 128),Z1967,Z1967⟩,(R u126 Z2979 126)⟩,⟨⟨(R Z348 u103 103),(R (R (R (R Z5332 u20 20) u39 39) u84 84) u103 103),(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1348,Z6366,Z1348,Z1348⟩,⟨(R (R u44 Z2267 44) u60 60),(R (R Z7435 u16 16) u80 80),(R (R u44 Z2267 44) u60 60),(R (R u44 Z2267 44) u60 60)⟩,Z3324⟩,⟨⟨Z536,Z5464,Z536,Z536⟩,⟨(R u93 Z1490 93),(R (R Z6784 u16 16) u80 80),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2554 113),(R Z7604 u128 128),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3591⟩,⟨⟨(R (R Z931 u81 81) u84 84),Z5666,(R (R Z931 u81 81) u84 84),(R (R Z931 u81 81) u84 84)⟩,⟨Z1765,Z6950,Z1765,Z1765⟩,⟨Z2783,(R Z7790 u128 128),Z2783,Z2783⟩,Z3889⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4801,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u93 Z1076 93),Z5757,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1825,(R Z7008 u128 128),Z1825,Z1825⟩,Z2842⟩,⟨⟨(R Z190 u84 84),Z5218,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1221,Z6154,Z1221,Z1221⟩,⟨Z2069,Z7314,Z2069,Z2069⟩,Z3051⟩,⟨⟨Z382,(R (R Z5372 u20 20) u84 84),Z382,Z382⟩,⟨Z1388,Z6486,Z1388,Z1388⟩,⟨(R u45 Z2394 45),(R (R Z7462 u16 16) u80 80),(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3393⟩,⟨⟨Z567,Z5526,Z567,Z567⟩,⟨(R u29 Z1554 29),Z6845,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2612 113),Z7674,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4834,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1122,(R (R Z5834 u39 39) u103 103),Z1122,Z1122⟩,⟨Z1848,(R (R Z7077 u16 16) u80 80),Z1848,Z1848⟩,Z2859⟩,⟨⟨(R u14 Z264 14),(R (R Z5260 u39 39) u103 103),(R u14 Z264 14),(R u14 Z264 14)⟩,⟨(R Z1250 u84 84),Z6246,(R Z1250 u84 84),(R Z1250 u84 84)⟩,⟨(R u44 (R u42 Z2150 42) 44),(R (R Z7401 u16 16) u80 80),(R u44 (R u42 Z2150 42) 44),(R u44 (R u42 Z2150 42) 44)⟩,(R (R u126 (R Z3206 u125 125) 126) u128 128)⟩,⟨⟨(R u1 Z408 1),(R (R Z5408 u20 20) u84 84),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1412,Z6590,Z1412,Z1412⟩,⟨(R (R (R Z2486 u80 80) u108 108) u128 128),(R (R (R Z7488 u16 16) u80 80) u128 128),(R (R (R Z2486 u80 80) u108 108) u128 128),(R (R (R Z2486 u80 80) u108 108) u128 128)⟩,Z3467⟩,⟨⟨(R Z615 u108 108),Z5558,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u93 Z1592 93),Z6878,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u124 Z2662 124),Z7723,(R u124 Z2662 124),(R u124 Z2662 124)⟩,Z3793⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4872,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1148,Z6014,Z1148,Z1148⟩,⟨(R u109 Z1906 109),(R (R Z7198 u16 16) u80 80),(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R Z2891 u128 128)⟩,⟨⟨Z308,(R (R Z5316 u20 20) u84 84),Z308,Z308⟩,⟨Z1310,(R (R Z6318 u16 16) u80 80),Z1310,Z1310⟩,⟨(R Z2239 u108 108),(R (R Z7421 u16 16) u80 80),(R Z2239 u108 108),(R Z2239 u108 108)⟩,Z3272⟩,⟨⟨(R Z506 u78 78),Z5439,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R u124 Z1455 124),(R (R Z6733 u16 16) u80 80),(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u49 Z2525 49),Z7534,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3538⟩,⟨⟨(R Z773 u80 80),Z5608,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R (R Z1657 u80 80) u128 128),(R (R Z6933 u16 16) u80 80),(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨(R u126 Z2762 126),Z7763,(R u126 Z2762 126),(R u126 Z2762 126)⟩,Z3854⟩⟩,⟨⟨⟨Z159,Z4986,Z159,Z159⟩,⟨Z1195,Z6078,Z1195,Z1195⟩,⟨Z1973,Z7248,Z1973,Z1973⟩,Z2999⟩,⟨⟨(R Z352 u103 103),(R (R Z5340 u20 20) u84 84),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1353,Z6390,Z1353,Z1353⟩,⟨(R u109 Z2315 109),(R (R (R Z7443 u16 16) u80 80) u128 128),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3335⟩,⟨⟨Z543,Z5472,Z543,Z543⟩,⟨(R u93 Z1496 93),(R (R (R Z6792 u16 16) u80 80) u128 128),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2558 113),Z7635,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3613⟩,⟨⟨Z936,(R (R Z5709 u39 39) u103 103),Z936,Z936⟩,⟨(R Z1789 u33 33),Z6959,(R Z1789 u33 33),(R Z1789 u33 33)⟩,⟨(R Z2810 u39 39),(R Z7816 u128 128),(R Z2810 u39 39),(R Z2810 u39 39)⟩,Z4740⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4809,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1095,(R (R Z5764 u39 39) u103 103),Z1095,Z1095⟩,⟨(R u44 Z1829 44),(R Z7015 u128 128),(R u44 Z1829 44),(R u44 Z1829 44)⟩,Z2846⟩,⟨⟨Z194,Z5229,Z194,Z194⟩,⟨Z1229,Z6178,Z1229,Z1229⟩,⟨Z2073,Z7333,Z2073,Z2073⟩,(R u124 Z3093 124)⟩,⟨⟨Z389,(R (R Z5377 u20 20) u84 84),Z389,Z389⟩,⟨Z1394,Z6518,Z1394,Z1394⟩,⟨(R u109 Z2411 109),(R (R (R Z7467 u16 16) u80 80) u128 128),(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3427⟩,⟨⟨(R u44 Z575 44),Z5533,(R u44 Z575 44),(R u44 Z575 44)⟩,⟨(R u29 Z1564 29),Z6851,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2616 113),Z7679,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3691⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4841 u39 39) u103 103),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1133,Z5954,Z1133,Z1133⟩,⟨Z1856,Z7133,Z1856,Z1856⟩,Z2869⟩,⟨⟨Z277,(R (R Z5269 u39 39) u103 103),Z277,Z277⟩,⟨Z1254,Z6270,Z1254,Z1254⟩,⟨Z2189,(R (R Z7406 u16 16) u80 80),Z2189,Z2189⟩,Z3211⟩,⟨⟨(R u65 Z441 65),Z5421,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1419,(R Z6626 u128 128),Z1419,Z1419⟩,⟨(R u49 Z2496 49),Z7503,(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3493⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5573,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1604,Z6891,Z1604,Z1604⟩,⟨(R Z2677 u84 84),Z7737,(R Z2677 u84 84),(R Z2677 u84 84)⟩,Z3799⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4879 u39 39) u103 103),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1160,Z6030,Z1160,Z1160⟩,⟨Z1940,Z7204,Z1940,Z1940⟩,(R u113 Z2927 113)⟩,⟨⟨Z328,(R (R Z5321 u20 20) u84 84),Z328,Z328⟩,⟨Z1322,(R (R Z6338 u16 16) u80 80),Z1322,Z1322⟩,⟨(R u44 (R u42 Z2244 42) 44),(R (R Z7426 u16 16) u80 80),(R u44 (R u42 Z2244 42) 44),(R u44 (R u42 Z2244 42) 44)⟩,(R (R Z3286 u60 60) u62 62)⟩,⟨⟨(R (R Z510 u78 78) u106 106),(R (R Z5446 u39 39) u103 103),(R (R Z510 u78 78) u106 106),(R (R Z510 u78 78) u106 106)⟩,⟨(R u29 Z1474 29),Z6758,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u49 Z2530 49),(R Z7563 u128 128),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3547⟩,⟨⟨Z900,(R (R Z5627 u39 39) u103 103),Z900,Z900⟩,⟨(R Z1735 u33 33),(R (R Z6937 u16 16) u80 80),(R Z1735 u33 33),(R Z1735 u33 33)⟩,⟨(R u126 Z2771 126),Z7770,(R u126 Z2771 126),(R u126 Z2771 126)⟩,Z3868⟩⟩,⟨⟨⟨(R Z165 u20 20),(R (R Z5031 u39 39) u103 103),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1199,Z6094,Z1199,Z1199⟩,⟨Z2041,(R Z7291 u128 128),Z2041,Z2041⟩,(R u124 Z3026 124)⟩,⟨⟨Z357,(R (R Z5346 u20 20) u84 84),Z357,Z357⟩,⟨Z1357,Z6414,Z1357,Z1357⟩,⟨(R u109 Z2321 109),(R (R Z7448 u16 16) u80 80),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3352⟩,⟨⟨Z547,Z5477,Z547,Z547⟩,⟨(R u29 Z1502 29),Z6818,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2578 49),Z7644,(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3619⟩,⟨⟨(R Z962 u17 17),Z5719,(R Z962 u17 17),(R Z962 u17 17)⟩,⟨(R (R Z1812 u97 97) u103 103),Z6972,(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,⟨Z2820,(R Z7845 u128 128),Z2820,Z2820⟩,(R (R Z4784 u20 20) u84 84)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28115 ok28115)

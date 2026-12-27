import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s24957 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342675) (lf 57349) (lf 57349)) (node (lf 1071952929991475342) (lf 9371765739143089799212) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 114912724082885) (lf 135249326424076) (lf 114912724082885) (lf 114912724082885)) (lf 1117024664621465800)) (node (node (lf 11476770955) (lf 100066027552796) (lf 11476770955) (lf 11476770955)) (node (lf 101717107957927) (lf 10402988040) (lf 101717107957927) (lf 101717107957927)) (node (lf 117112149942421) (lf 127554355527716) (lf 117112149942421) (lf 117112149942421)) (lf 16443662515)) (node (node (lf 954862087049461892) (lf 138552156323916) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 8389107765) (lf 16845668388) (lf 8389107765) (lf 8389107765)) (node (lf 1008925627905638600) (lf 135254426697816) (lf 1008925627905638600) (lf 1008925627905638600)) (lf 66528440393833)) (node (node (lf 3691372583) (lf 109963242962996) (lf 3691372583) (lf 3691372583)) (node (lf 127008023044231) (lf 1130538760896692312) (lf 127008023044231) (lf 127008023044231)) (lf 1585320401323098192) (lf 3227913))) (node (node (node (lf 2483134469) (lf 3514795) (lf 2483134469) (lf 2483134469)) (node (lf 3691405331) (lf 9150485879449511854132) (lf 3691405331) (lf 3691405331)) (node (lf 7449698375) (lf 7969885230639977381902) (lf 7449698375) (lf 7449698375)) (lf 16980517069)) (node (node (lf 112710479093893) (lf 105564659515436) (lf 112710479093893) (lf 112710479093893)) (node (lf 9076653868811560468630) (lf 747682759824424974) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 65426915254343) (lf 8560172056890246201400) (lf 65426915254343) (lf 65426915254343)) (lf 134706483601589)) (node (node (lf 963870385950048390) (lf 94568469331996) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 4362592303) (lf 11141341222) (lf 4362592303) (lf 4362592303)) (lf 1826971) (lf 136905775456441)) (node (node (lf 319497) (lf 112163071557696) (lf 319497) (lf 319497)) (node (lf 57729259986953) (lf 1130538762775740532) (lf 57729259986953) (lf 57729259986953)) (lf 7852597349) (lf 3440925))) (node (node (node (lf 1006706695) (lf 3187075) (lf 1006706695) (lf 1006706695)) (node (lf 64324987297813) (lf 9371909876321398472788) (lf 64324987297813) (lf 64324987297813)) (node (lf 123709085556937) (lf 7305649325995941199894) (lf 123709085556937) (lf 123709085556937)) (lf 7584210991)) (node (node (lf 86871016292486) (lf 138550143057966) (lf 86871016292486) (lf 86871016292486)) (node (lf 105565532897460) (lf 1130522263658627092) (lf 105565532897460) (lf 105565532897460)) (node (lf 118211661586583) (lf 7674737355146901635140) (lf 118211661586583) (lf 118211661586583)) (lf 9298276040562678857908)) (node (node (lf 14832345237) (lf 105563719991326) (lf 14832345237) (lf 14832345237)) (node (lf 12819226783) (lf 16845832248) (lf 12819226783) (lf 12819226783)) (lf 8389369885) (lf 2056435)) (node (node (lf 3154485291) (lf 136353133035596) (lf 3154485291) (lf 3154485291)) (node (lf 128107132035271) (lf 8560036922513145774088) (lf 128107132035271) (lf 128107132035271)) (lf 7449944167) (lf 3457327))) (node (node (node (lf 11208417415) (lf 1409068) (lf 11208417415) (lf 11208417415)) (node (lf 6936804533563976614036) (lf 828747552714588168) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 16309215443) (lf 135249997512726) (lf 16309215443) (lf 16309215443)) (lf 1974385)) (node (node (lf 1220629) (lf 139650191573046) (lf 1220629) (lf 1220629)) (node (lf 1564843) (lf 1071941933532561430) (lf 1564843) (lf 1564843)) (node (lf 53332287332425) (lf 8781623065464292442182) (lf 53332287332425) (lf 53332287332425)) (lf 136905775440055)) (node (node (lf 15101075615) (lf 117659287601196) (lf 15101075615) (lf 15101075615)) (node (lf 125907840344261) (lf 1071965573368102982) (lf 125907840344261) (lf 125907840344261)) (lf 8523604055) (lf 9408965512754617893054)) (node (node (lf 3154468879) (lf 139654620758136) (lf 3154468879) (lf 3154468879)) (node (lf 7969930299079227113608) (lf 7969885227341442498568) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 15503777959) (lf 3522881)))) (node (node (node (node (lf 1106053) (lf 3424599) (lf 1106053) (lf 1106053)) (node (lf 385069) (lf 9371909854331165917228) (lf 385069) (lf 385069)) (node (lf 112713566560397) (lf 8781388847497343172622) (lf 112713566560397) (lf 112713566560397)) (lf 1925291)) (node (node (lf 7453250302387237781643) (lf 139648446742556) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 135802505339063) (lf 738675560435449868) (lf 135802505339063) (lf 135802505339063)) (node (lf 119311307415701) (lf 8781541983078813581350) (lf 119311307415701) (lf 119311307415701)) (lf 9224480056519836713138)) (node (node (lf 10256632915856606773254) (lf 136353669906516) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 12953559221) (lf 1130511269750145062) (lf 12953559221) (lf 12953559221)) (node (lf 1117015867454554312) (lf 135255500439656) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 66528440295481)) (node (node (lf 127005338427527) (lf 138550545711156) (lf 127005338427527) (lf 127005338427527)) (node (lf 1035945575462789254) (lf 16846094424) (lf 1035945575462789254) (lf 1035945575462789254)) (lf 15101272273) (lf 3195149))) (node (node (node (lf 9463472261) (lf 3342691) (lf 9463472261) (lf 9463472261)) (node (lf 16308936883) (lf 9298023804341949300790) (lf 16308936883) (lf 16308936883)) (node (lf 12322920488879407022094) (lf 118756785979406) (lf 12322920488879407022094) (lf 12322920488879407022094)) (lf 16980418733)) (node (node (lf 918820095354028164) (lf 136350985551916) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 66524279136309) (lf 1044920335231418382) (lf 66524279136309) (lf 66524279136309)) (node (lf 103367511432038939215151174) (lf 8781541992974418231352) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 136905641205973)) (node (node (lf 253979) (lf 109961632350236) (lf 253979) (lf 253979)) (node (lf 4228309023) (lf 891813891691561016) (lf 4228309023) (lf 4228309023)) (lf 2056395) (lf 136905641107641)) (node (node (lf 7046750217) (lf 136352327729216) (lf 7046750217) (lf 7046750217)) (node (lf 57730333745221) (lf 6124958618387998687240) (lf 57730333745221) (lf 57730333745221)) (lf 6778560549) (lf 3359007))) (node (node (node (lf 1543626759) (lf 3416479) (lf 1543626759) (lf 1543626759)) (node (lf 101716973740181) (lf 9298276023513268551766) (lf 101716973740181) (lf 101716973740181)) (node (lf 123159329734856) (lf 7674737329858134196246) (lf 123159329734856) (lf 123159329734856)) (lf 140203907735787)) (node (node (lf 783713206178758790) (lf 116560312827956) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 136352328261812) (lf 1130534358286712852) (lf 136352328261812) (lf 136352328261812)) (node (lf 9076798002144061571270) (lf 7969930296323065118788) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 69827109511223)) (node (node (lf 10551960965571011592206) (lf 117658348077086) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1441187619047702584) (lf 1044942876092203076) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 15101304989) (lf 1711436586065559612)) (node (node (lf 11745452171) (lf 131955623329876) (lf 11745452171) (lf 11745452171)) (node (lf 128106595147913) (lf 7305739390291907379208) (lf 128106595147913) (lf 128106595147913)) (lf 7449927719) (lf 3391797))) (node (node (node (lf 1188989884648439812) (lf 1572928) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 9002857884217955877012) (lf 891797947497889800) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1744981) (lf 8560036937906308562980) (lf 1744981) (lf 1744981)) (lf 7584161873)) (node (node (lf 10182836931262867980292) (lf 131954281152576) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 1466523) (lf 16845553686) (lf 1466523) (lf 1466523)) (node (lf 12691900403601495457864) (lf 130855172161606) (lf 12691900403601495457864) (lf 12691900403601495457864)) (lf 135805995245751)) (node (node (lf 123158188507292) (lf 139649520484396) (lf 123158188507292) (lf 123158188507292)) (node (lf 1026937276964864197) (lf 13288824902) (lf 1026937276964864197) (lf 1026937276964864197)) (lf 8523603999) (lf 3260675)) (node (node (lf 7449468967) (lf 7527172387765978988572) (lf 7449468967) (lf 7449468967)) (node (lf 8560262142083443753096) (lf 8560226073697495678984) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 108807751488355205487820872) (lf 3227973)))) (node (node (node (node (lf 1204359) (lf 3391835) (lf 1204359) (lf 1204359)) (node (lf 925743) (lf 8855337970971087274030) (lf 925743) (lf 925743)) (node (lf 14027432077) (lf 8560036925811680657422) (lf 14027432077) (lf 14027432077)) (lf 16175161549)) (node (node (lf 42334217805837) (lf 112160789856286) (lf 42334217805837) (lf 42334217805837)) (node (lf 135801968418967) (lf 891797947766325260) (lf 135801968418967) (lf 135801968418967)) (node (lf 134704470204565) (lf 114360350015526) (lf 134704470204565) (lf 134704470204565)) (lf 68727597867061)) (node (node (lf 100615985488019) (lf 136353804124246) (lf 100615985488019) (lf 100615985488019)) (node (lf 12685058221) (lf 972868789379727398) (lf 12685058221) (lf 12685058221)) (lf 1827037) (lf 66528305946681)) (node (node (lf 126455515504774) (lf 112162400469046) (lf 126455515504774) (lf 126455515504774)) (node (lf 48933166964805) (lf 1130538761970434152) (lf 48933166964805) (lf 48933166964805)) (lf 1594336947366314084) (lf 3277077))) (node (node (node (lf 10000375941) (lf 3285391) (lf 10000375941) (lf 10000375941)) (node (lf 1089971177462849682) (lf 9150593976835685220424) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 6510223437) (lf 82473304375316) (lf 6510223437) (lf 6510223437)) (lf 1135039063198040236)) (node (node (lf 1171471) (lf 100067235512366) (lf 1171471) (lf 1171471)) (node (lf 4362543157) (lf 9530466318) (lf 4362543157) (lf 4362543157)) (node (lf 119311441748167) (lf 114361557975096) (lf 119311441748167) (lf 119311441748167)) (lf 139104664461493)) (node (node (lf 1269899) (lf 131951865233436) (lf 1269899) (lf 1269899)) (node (lf 8523341855) (lf 1130522266074546232) (lf 8523341855) (lf 8523341855)) (lf 6510321741) (lf 1121531563521802424)) (node (node (lf 3825508361) (lf 117661166649416) (lf 3825508361) (lf 3825508361)) (node (lf 48933703852041) (lf 7305649318299359805448) (lf 48933703852041) (lf 48933703852041)) (lf 15638241445) (lf 3490079))) (node (node (node (lf 4765048839) (lf 3359103) (lf 4765048839) (lf 4765048839)) (node (lf 103916265447589) (lf 1130481580922486792) (lf 103916265447589) (lf 103916265447589)) (node (lf 1080987069898653896) (lf 9076734915458884042774) (lf 1080987069898653896) (lf 1080987069898653896)) (lf 140203907735727)) (node (node (lf 3422740499) (lf 105565330604086) (lf 3422740499) (lf 3422740499)) (node (lf 417835) (lf 1130494776001740822) (lf 417835) (lf 417835)) (node (lf 9076798002144061472918) (lf 118760409858116) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 113038991888536552793096246)) (node (node (lf 10671546511) (lf 139648580960286) (lf 10671546511) (lf 10671546511)) (node (lf 46734412161093) (lf 1130538759554515012) (lf 46734412161093) (lf 46734412161093)) (lf 16980353229) (lf 14093884496544902398014)) (node (node (lf 3020201997) (lf 131955757547606) (lf 3020201997) (lf 3020201997)) (node (lf 128107668906181) (lf 101164197019656) (lf 128107668906181) (lf 128107668906181)) (lf 16577798375) (lf 3359035))) (node (node (node (lf 109960357789828) (lf 1753174) (lf 109960357789828) (lf 109960357789828)) (node (lf 31339772698647) (lf 972862740790706184) (lf 31339772698647) (lf 31339772698647)) (node (lf 64327403610133) (lf 8560118002699601379364) (lf 64327403610133) (lf 64327403610133)) (lf 132507192074449)) (node (node (lf 117110136283283) (lf 116561655005256) (lf 117110136283283) (lf 117110136283283)) (node (lf 2056347) (lf 882795697320525860) (lf 2056347) (lf 2056347)) (node (lf 136903762043093) (lf 118761215164496) (lf 136903762043093) (lf 136903762043093)) (lf 135805189939383)) (node (node (lf 10773348927599370608644) (lf 112161863598126) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 1026937276964839556) (lf 1044949473161969744) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 17114587351) (lf 3350935)) (node (node (lf 91277957943849737030778894) (lf 9298113862040845713436) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 13758980235) (lf 127552476479496) (lf 13758980235) (lf 13758980235)) (lf 136905372803301) (lf 3260743)))) (node (node (node (node (lf 872488965) (lf 3375457) (lf 872488965) (lf 872488965)) (node (lf 7583834157) (lf 8855392014166615818286) (lf 7583834157) (lf 7583834157)) (node (lf 5436432455) (lf 7674674275065304383502) (lf 5436432455) (lf 5436432455)) (lf 15772262573)) (node (node (lf 9887797121271134789636) (lf 136350046027806) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 9076653869361651925158) (lf 1071941932861472780) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9002984002601856041108) (lf 130853024677926) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 136905641320661)) (node (node (lf 118209782210711) (lf 138555109113976) (lf 118209782210711) (lf 118209782210711)) (node (lf 16980091053) (lf 1071947981182058534) (lf 16980091053) (lf 16980091053)) (lf 1810587) (lf 136905775554793)) (node (node (lf 3825524773) (lf 136351656640566) (lf 3825524773) (lf 3825524773)) (node (lf 57729796874311) (lf 1130537662861443182) (lf 57729796874311) (lf 57729796874311)) (lf 1925351) (lf 3211543))) (node (node (node (lf 13221666949) (lf 3277175) (lf 13221666949) (lf 13221666949)) (node (lf 64324987412501) (lf 9372062992111659581512) (lf 64324987412501) (lf 64324987412501)) (node (lf 53331750395977) (lf 114359142055956) (lf 53331750395977) (lf 53331750395977)) (lf 1135039062795190444)) (node (node (lf 9961448981879698046982) (lf 116559910174766) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 106115288719541) (lf 1130494775867523092) (lf 106115288719541) (lf 106115288719541)) (node (lf 122610110881943) (lf 127555697705016) (lf 122610110881943) (lf 122610110881943)) (lf 9298276040563618513076)) (node (node (lf 10478164998020038606868) (lf 94568603549726) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 17114341567) (lf 1130534360702631992) (lf 17114341567) (lf 17114341567)) (lf 8389369941) (lf 1024123)) (node (node (lf 860217) (lf 139651399532616) (lf 860217) (lf 860217)) (node (lf 119310502125765) (lf 6789149491433807593480) (lf 119310502125765) (lf 119310502125765)) (lf 16443547845) (lf 3162407))) (node (node (node (lf 13355786375) (lf 3506559) (lf 13355786375) (lf 13355786375)) (node (lf 134702591025317) (lf 738675560167014408) (lf 134702591025317) (lf 134702591025317)) (node (lf 12470512451469814947858) (lf 9076843001849941131286) (lf 12470512451469814947858) (lf 12470512451469814947858)) (lf 1080995317913796782)) (node (node (lf 12013723795) (lf 117659958689846) (lf 12013723795) (lf 12013723795)) (node (lf 1548459) (lf 1130512368188047382) (lf 1548459) (lf 1548459)) (node (lf 48934106603593) (lf 8560226107782356140102) (lf 48934106603593) (lf 48934106603593)) (lf 140204444672231)) (node (node (lf 122606218043535) (lf 105564659515436) (lf 122606218043535) (lf 122606218043535)) (node (lf 11953868503918762827780) (lf 972886381565771846) (lf 11953868503918762827780) (lf 11953868503918762827780)) (lf 6510338135) (lf 1148555360443678942)) (node (node (lf 12684992677) (lf 131956428636256) (lf 12684992677) (lf 12684992677)) (node (lf 119311039013001) (lf 8560172030501967134728) (lf 119311039013001) (lf 119311039013001)) (lf 16040911047) (lf 3350935))) (node (node (node (lf 1006739467) (lf 2064508) (lf 1006739467) (lf 1006739467)) (node (lf 93696104730989123407855654) (lf 1071941932593037320) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 119311307530437) (lf 114360215797796) (lf 119311307530437) (lf 119311307530437)) (lf 7986913395)) (node (node (lf 117110136283269) (lf 139651399532616) (lf 117110136283269) (lf 117110136283269)) (node (lf 4362575901) (lf 1044925283906158628) (lf 4362575901) (lf 4362575901)) (node (lf 123709622493385) (lf 9076843038133824847960) (lf 123709622493385) (lf 123709622493385)) (lf 9150697582724241866934)) (node (node (lf 98967590576260) (lf 138550143057966) (lf 98967590576260) (lf 98967590576260)) (node (lf 12027736550504451858438) (lf 1044953871208480856) (lf 12027736550504451858438) (lf 12027736550504451858438)) (lf 12986944728738600517712) (lf 3514795)) (node (node (lf 105015105872015) (lf 8855220876281263800364) (lf 105015105872015) (lf 105015105872015)) (node (lf 44535388872717) (lf 7674674273965792755724) (lf 44535388872717) (lf 44535388872717)) (lf 9150666052579048063176) (lf 3457359))))) (node (node (node (node (node (lf 155653) (lf 3424597) (lf 155653) (lf 155653)) (node (lf 1071961176664260750) (lf 7527172396562072010796) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 14027432139) (lf 7305586271203111387150) (lf 14027432139) (lf 14027432139)) (lf 1117024664621449416)) (node (node (lf 13624254603) (lf 116558702215196) (lf 13624254603) (lf 13624254603)) (node (lf 135802102669491) (lf 16845438984) (lf 135802102669491) (lf 135802102669491)) (node (lf 134705007239381) (lf 8560118003799113007142) (lf 134705007239381) (lf 134705007239381)) (lf 16577880275)) (node (node (lf 954862087519248516) (lf 139651667968076) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 4094009373) (lf 828753601303609382) (lf 4094009373) (lf 4094009373)) (node (lf 1117015867454570708) (lf 9076870068527682142312) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 66528440393817)) (node (node (lf 10847144912193109417990) (lf 112162266251316) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 126458200129735) (lf 14496235547) (lf 126458200129735) (lf 126458200129735)) (lf 15101321433) (lf 3260681))) (node (node (node (lf 4630618117) (lf 3539297) (lf 4630618117) (lf 4630618117)) (node (lf 11289920813158069854226) (lf 9150548929844295155764) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 5033746447) (lf 108861181181966) (lf 5033746447) (lf 5033746447)) (lf 16980517037)) (node (node (lf 112711552835717) (lf 112161729380396) (lf 112711552835717) (lf 112711552835717)) (node (lf 1515577) (lf 828747553117241358) (lf 1515577) (lf 1515577)) (node (lf 48934106488855) (lf 107764488110136) (lf 48934106488855) (lf 48934106488855)) (lf 139104933028069)) (node (node (lf 963870386419851398) (lf 95667980976156) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 4362592287) (lf 16845684774) (lf 4362592287) (lf 4362592287)) (lf 1728715) (lf 136905775325369)) (node (node (lf 860199) (lf 116561118134336) (lf 860199) (lf 860199)) (node (lf 48933703852101) (lf 16846323828) (lf 48933703852101) (lf 48933703852101)) (lf 7047258181) (lf 3473693))) (node (node (node (lf 1543577607) (lf 3219847) (lf 1543577607) (lf 1543577607)) (node (lf 93091568025198314593337364) (lf 9298239993616737894484) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 132505178579145) (lf 91269531746326) (lf 132505178579145) (lf 132505178579145)) (lf 8523735147)) (node (node (lf 95667109314694) (lf 139649654702126) (lf 95667109314694) (lf 95667109314694)) (node (lf 1116998273120780468) (lf 1044920335634071572) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 135804116164759) (lf 7969885260326791331908) (lf 135804116164759) (lf 135804116164759)) (lf 2023543)) (node (node (lf 14832345229) (lf 109961766567966) (lf 14832345229) (lf 14832345229)) (node (lf 17114325167) (lf 891820488761327684) (lf 17114325167) (lf 17114325167)) (lf 15101305045) (lf 2056427)) (node (node (lf 11745468587) (lf 138552156323916) (lf 11745468587) (lf 11745468587)) (node (lf 114912455614601) (lf 9002758780282980319240) (lf 114912455614601) (lf 114912455614601)) (lf 7047274567) (lf 3244337))) (node (node (node (lf 13355901063) (lf 1425454) (lf 13355901063) (lf 13355901063)) (node (lf 9002857885867424759972) (lf 1130504670667014152) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14430134419) (lf 6789149506826970382372) (lf 14430134419) (lf 14430134419)) (lf 62129856913489)) (node (node (lf 46731190509587) (lf 109964048269376) (lf 46731190509587) (lf 46731190509587)) (node (lf 1564827) (lf 1130537656955863062) (lf 1564827) (lf 1564827)) (node (lf 66526963769429) (lf 118760544075846) (lf 66526963769429) (lf 66526963769429)) (lf 136905775308983)) (node (node (lf 15101075613) (lf 131952938975276) (lf 15101075613) (lf 15101075613)) (node (lf 112713432342661) (lf 1130534361642156102) (lf 112713432342661) (lf 112713432342661)) (lf 6376054815) (lf 3187075)) (node (node (lf 7449468971) (lf 139654889193596) (lf 7449468971) (lf 7449468971)) (node (lf 8560226109437932765320) (lf 8560181037701221892104) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 9076870068535266164902) (lf 3547567)))) (node (node (node (node (lf 1138821) (lf 3211609) (lf 1138821) (lf 1138821)) (node (lf 4362461229) (lf 7084369475098456277038) (lf 4362461229) (lf 4362461229)) (node (lf 13758980237) (lf 90169483231246) (lf 13758980237) (lf 13758980237)) (lf 16040943819)) (node (node (lf 1155085) (lf 95668115193886) (lf 1155085) (lf 1155085)) (node (lf 101717107859607) (lf 747682759690207244) (lf 101717107859607) (lf 101717107859607)) (node (lf 134704738771093) (lf 108862791794726) (lf 134704738771093) (lf 134704738771093)) (lf 2007157)) (node (node (lf 10256777031044682629126) (lf 138552693194836) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 12953559213) (lf 891803996086911014) (lf 12953559213) (lf 12953559213)) (node (lf 778333) (lf 134156391448686) (lf 778333) (lf 778333)) (lf 66528440164409)) (node (node (lf 127005875298439) (lf 139650057355316) (lf 127005875298439) (lf 127005875298439)) (node (lf 126458200121478) (lf 1071984265065775208) (lf 126458200121478) (lf 126458200121478)) (lf 1013431976714764496) (lf 3244301))) (node (node (node (lf 10000343173) (lf 3178857) (lf 10000343173) (lf 10000343173)) (node (lf 12282388627) (lf 9150485880549023481910) (lf 12282388627) (lf 12282388627)) (node (lf 12322920488879004368910) (lf 127552879132686) (lf 12322920488879004368910) (lf 12322920488879004368910)) (lf 15369609389)) (node (node (lf 918828891447050372) (lf 138550008840236) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 4362543159) (lf 1071941932995690510) (lf 4362543159) (lf 4362543159)) (node (lf 103367511432038939215151126) (lf 108863999754296) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 136905641205941)) (node (node (lf 1286299) (lf 112160655638556) (lf 1286299) (lf 1286299)) (node (lf 8523341879) (lf 1130512370469748792) (lf 8523341879) (lf 8523341879)) (lf 1663131) (lf 136904835801273)) (node (node (lf 466981) (lf 138551351017536) (lf 466981) (lf 466981)) (node (lf 48933166948361) (lf 8559928836122088685576) (lf 48933166948361) (lf 48933166948361)) (lf 1908965) (lf 3408159))) (node (node (node (lf 4764852231) (lf 3441021) (lf 4764852231) (lf 4764852231)) (node (lf 134702591025331) (lf 108862054031430) (lf 134702591025331) (lf 134702591025331)) (node (lf 131955422757064) (lf 8560181045397803286550) (lf 131955422757064) (lf 131955422757064)) (lf 132507192090799)) (node (node (lf 1204243) (lf 136351522422836) (lf 1204243) (lf 1204243)) (node (lf 516157) (lf 1130537656821645332) (lf 516157) (lf 516157)) (node (lf 8191327264458147414166) (lf 8560226106682844512324) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 66528440148023)) (node (node (lf 10551960982613777399830) (lf 131951999451166) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12953575609) (lf 1130531062973005892) (lf 12953575609) (lf 12953575609)) (lf 14832804045) (lf 1139548161054572732)) (node (node (lf 15772016811) (lf 136353669906516) (lf 15772016811) (lf 15772016811)) (node (lf 119311039013061) (lf 7674674271766769500168) (lf 119311039013061) (lf 119311039013061)) (lf 7986798663) (lf 3424565))) (node (node (node (lf 9195012228) (lf 1638472) (lf 9195012228) (lf 9195012228)) (node (lf 9002857885867424645268) (lf 1130512367248523272) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 46734814781461) (lf 8781397866791225835556) (lf 46734814781461) (lf 46734814781461)) (lf 1657386792662138960)) (node (node (lf 10182981059645083369476) (lf 136352327729216) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 2056371) (lf 747687708499165220) (lf 2056371) (lf 2056371)) (node (lf 12691900407449987481672) (lf 135253218738246) (lf 12691900407449987481672) (lf 12691900407449987481672)) (lf 140204310323415)) (node (node (lf 15033958558) (lf 98967723868206) (lf 15033958558) (lf 15033958558)) (node (lf 954875284611965060) (lf 16845946950) (lf 954875284611965060) (lf 954875284611965060)) (lf 15101321431) (lf 3285391)) (node (node (lf 7449600047) (lf 9150485866255372320796) (lf 7449600047) (lf 7449600047)) (node (lf 1663051) (lf 114358336749576) (lf 1663051) (lf 1663051)) (lf 136905372803303) (lf 3342661)))) (node (node (node (node (lf 1204363) (lf 3490139) (lf 1204363) (lf 1204363)) (node (lf 7583834159) (lf 9371846805035894243374) (lf 7583834159) (lf 7583834159)) (node (lf 14832738501) (lf 8781397854696597929998) (lf 14832738501) (lf 14832738501)) (lf 16175161517)) (node (node (lf 9887652997285959254020) (lf 116558836432926) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 105015642742935) (lf 936833944040112140) (lf 105015642742935) (lf 105015642742935)) (node (lf 9003002018649834406084) (lf 8560262118987189125158) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 66528305913909)) (node (node (lf 118208171532435) (lf 136354475212896) (lf 118208171532435) (lf 118208171532435)) (node (lf 12685058205) (lf 1130522264866586662) (lf 12685058205) (lf 12685058205)) (lf 1810643) (lf 66527500640313)) (node (node (lf 126456052375686) (lf 116560447045686) (lf 126456052375686) (lf 126456052375686)) (node (lf 57729259987013) (lf 15570526312) (lf 57729259987013) (lf 57729259987013)) (lf 1892581) (lf 3293461))) (node (node (node (lf 11074117765) (lf 3375473) (lf 11074117765) (lf 11074117765)) (node (lf 1482805) (lf 9150666034429723279432) (lf 1482805) (lf 1482805)) (node (lf 7583965261) (lf 90169885884436) (lf 7583965261) (lf 7583965261)) (lf 1080992568731861164)) (node (node (lf 2080497675) (lf 105564793733166) (lf 2080497675) (lf 2080497675)) (node (lf 66524816023605) (lf 16845488142) (lf 66524816023605) (lf 66524816023605)) (node (lf 135804250415315) (lf 8560262128882793775160) (lf 135804250415315) (lf 135804250415315)) (lf 139104664330421)) (node (node (lf 1286173) (lf 136349911810076) (lf 1286173) (lf 1286173)) (node (lf 12953575607) (lf 1044936279022436408) (lf 12953575607) (lf 12953575607)) (lf 8389402717) (lf 9187586568371679461560)) (node (node (lf 7046897701) (lf 131954818023496) (lf 7046897701) (lf 7046897701)) (node (lf 57729796874249) (lf 8560027915313891016712) (lf 57729796874249) (lf 57729796874249)) (lf 2007269) (lf 3522847))) (node (node (node (lf 9597689991) (lf 3383707) (lf 9597689991) (lf 9597689991)) (node (lf 103916265447573) (lf 698139315229851656) (lf 103916265447573) (lf 103916265447573)) (node (lf 1728595) (lf 114359276273686) (lf 1728595) (lf 1728595)) (lf 140203773485231)) (node (node (lf 10134659219) (lf 109963377180726) (lf 10134659219) (lf 10134659219)) (node (lf 94905178124558540946620442) (lf 828747553654112278) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 9076798001593970114710) (lf 127556503011396) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 140204444672243)) (node (node (lf 12819095703) (lf 95669054717996) (lf 12819095703) (lf 12819095703)) (node (lf 55531042086981) (lf 13154607172) (lf 55531042086981) (lf 55531042086981)) (lf 14832738461) (lf 14093884496544365527102)) (node (node (lf 95119232770189) (lf 136353804124246) (lf 95119232770189) (lf 95119232770189)) (node (lf 119310502109321) (lf 7305793433487435923464) (lf 119310502109321) (lf 119310502109321)) (lf 15638257863) (lf 3391803))) (node (node (node (lf 13422895238) (lf 1835104) (lf 13422895238) (lf 13422895238)) (node (lf 65424767508503) (lf 1130522262853320712) (lf 65424767508503) (lf 65424767508503)) (node (lf 51132995510293) (lf 101166076067876) (lf 51132995510293) (lf 51132995510293)) (lf 16175145169)) (node (node (lf 99516339626117) (lf 131954818023496) (lf 99516339626117) (lf 99516339626117)) (node (lf 9224227824150015983770) (lf 891802896575283236) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 123709622509769) (lf 127557308317776) (lf 123709622509769) (lf 123709622509769)) (lf 9372063017957968363734)) (node (node (lf 99517413499013) (lf 116559910174766) (lf 99517413499013) (lf 99517413499013)) (node (lf 1630279) (lf 1130531063778312272) (lf 1630279) (lf 1630279)) (lf 14967038111) (lf 3416479)) (node (node (lf 96218744414351) (lf 9150548916650155622428) (lf 96218744414351) (lf 96218744414351)) (node (lf 15772246155) (lf 130851011411976) (lf 15772246155) (lf 15772246155)) (lf 132506789388489) (lf 3391821)))) (node (node (node (node (lf 1409359877) (lf 3408225) (lf 1409359877) (lf 1409359877)) (node (lf 925761) (lf 7379517383576880857140) (lf 925761) (lf 925761)) (node (lf 7449747527) (lf 8781478919489890746382) (lf 7449747527) (lf 7449747527)) (lf 16980517093)) (node (node (lf 95118293049483) (lf 138549069316126) (lf 95118293049483) (lf 95118293049483)) (node (lf 9076653869361651925142) (lf 16845471756) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9003002017000365523092) (lf 134151559610406) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 136905641320629)) (node (node (lf 819742003734659206) (lf 139654620758136) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 16980091037) (lf 1130534359494672422) (lf 16980091037) (lf 16980091037)) (lf 1827027) (lf 136905775554777)) (node (node (lf 2617548809) (lf 138550679928886) (lf 2617548809) (lf 2617548809)) (node (lf 44535120453641) (lf 1108016360619688046) (lf 44535120453641) (lf 44535120453641)) (lf 1990887) (lf 3277079))) (node (node (node (lf 13221798021) (lf 3424633) (lf 13221798021) (lf 13221798021)) (node (lf 31339638464533) (lf 8855401042256591503444) (lf 31339638464533) (lf 31339638464533)) (node (lf 62127843418185) (lf 118757188632596) (lf 62127843418185) (lf 62127843418185)) (lf 1957999)) (node (node (lf 96217938911371) (lf 117659421818926) (lf 96217938911371) (lf 96217938911371)) (node (lf 136901614297269) (lf 828747553519894548) (lf 136901614297269) (lf 136901614297269)) (node (lf 135804250415303) (lf 130854232637496) (lf 135804250415303) (lf 135804250415303)) (lf 9298276040563618382004)) (node (node (lf 10478164998020038606860) (lf 95668115193886) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 12819292335) (lf 1130537659237564472) (lf 12819292335) (lf 12819292335)) (lf 6241820701) (lf 1040507)) (node (node (lf 860169) (lf 116561923440716) (lf 860169) (lf 860169)) (node (lf 128106595147973) (lf 7305658325498614562824) (lf 128106595147973) (lf 128106595147973)) (lf 16443547813) (lf 3260711))) (node (node (node (lf 10134610055) (lf 3539327) (lf 10134610055) (lf 10134610055)) (node (lf 134702591025301) (lf 1130493675550572552) (lf 134702591025301) (lf 134702591025301)) (node (lf 14430150867) (lf 127553416003606) (lf 14430150867) (lf 14430150867)) (lf 1144046262788374702)) (node (node (lf 14161207443) (lf 131953610063926) (lf 14161207443) (lf 14161207443)) (node (lf 1548443) (lf 1130522263792844822) (lf 1548443) (lf 1548443)) (node (lf 66526426882133) (lf 9076734941847163109446) (lf 66526426882133) (lf 66526426882133)) (lf 140204444672215)) (node (node (lf 8191210140077751713934) (lf 109962706092076) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 11953940561512800755716) (lf 1130522267014070342) (lf 11953940561512800755716) (lf 11953940561512800755716)) (lf 794719) (lf 1148555360443678910)) (node (node (lf 11611185293) (lf 136355548954736) (lf 11611185293) (lf 11611185293)) (node (lf 128107132035209) (lf 8781532959386884407304) (lf 128107132035209) (lf 128107132035209)) (lf 16040911015) (lf 3375425))) (node (node (node (lf 2885787659) (lf 2080894) (lf 2885787659) (lf 2885787659)) (node (lf 93696104730989123407855638) (lf 1130534357481406472) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 134704738771155) (lf 8560262117887677497380) (lf 134704738771155) (lf 134704738771155)) (lf 7852679219)) (node (node (lf 810733704834072708) (lf 116561923440716) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 8389140541) (lf 1071946881670430756) (lf 8389140541) (lf 8389140541)) (node (lf 136904298930389) (lf 127557845188696) (lf 136904298930389) (lf 136904298930389)) (lf 9372063017957162926262)) (node (node (lf 125356406571173) (lf 139649654702126) (lf 125356406571173) (lf 125356406571173)) (node (lf 127008023060679) (lf 1130531064315183192) (lf 127008023060679) (lf 127008023060679)) (lf 1585320401457348696) (lf 3547567)) (node (node (lf 131403384938639) (lf 9371729710346070769708) (lf 131403384938639) (lf 131403384938639)) (node (lf 12249052440094493458500) (lf 101164465455116) (lf 12249052440094493458500) (lf 12249052440094493458500)) (lf 1117024664621465828) (lf 3211601))))) (node (node (node (node (node (lf 155655) (lf 3539285) (lf 155655) (lf 155655)) (node (lf 1071961176664227982) (lf 9298113870836938735660) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 114912724082829) (lf 82472901722126) (lf 114912724082829) (lf 114912724082829)) (lf 1958123)) (node (node (lf 11476787339) (lf 136349911810076) (lf 11476787339) (lf 11476787339)) (node (lf 105015777091751) (lf 698136016963354636) (lf 105015777091751) (lf 105015777091751)) (node (lf 121510599237781) (lf 101166210285606) (lf 121510599237781) (lf 121510599237781)) (lf 16577880243)) (node (node (lf 1237015) (lf 117661971955796) (lf 1237015) (lf 1237015)) (node (lf 8389107757) (lf 1130504672680280102) (lf 8389107757) (lf 8389107757)) (node (lf 1117012018962530504) (lf 130857453863016) (lf 1117012018962530504) (lf 1117012018962530504)) (lf 66528440393785)) (node (node (lf 100617059360903) (lf 116560312827956) (lf 100617059360903) (lf 100617059360903)) (node (lf 117661167575174) (lf 14496784472) (lf 117661167575174) (lf 117661167575174)) (lf 15101321425) (lf 3326217))) (node (node (node (lf 4630683653) (lf 3162467) (lf 4630683653) (lf 4630683653)) (node (lf 12282405043) (lf 7379562420672666271798) (lf 12282405043) (lf 12282405043)) (node (lf 7449665551) (lf 114358739402766) (lf 7449665551) (lf 7449665551)) (lf 16174915757)) (node (node (lf 112711552966797) (lf 116559775957036) (lf 112711552966797) (lf 112711552966797)) (node (lf 35737953558581) (lf 882790748645785614) (lf 35737953558581) (lf 35737953558581)) (node (lf 65426915254295) (lf 7674737348549831868472) (lf 65426915254295) (lf 65426915254295)) (lf 139104933028053)) (node (node (lf 1269787) (lf 100066027552796) (lf 1269787) (lf 1269787)) (node (lf 8523358271) (lf 882806692436803640) (lf 8523358271) (lf 8523358271)) (lf 2056403) (lf 136905641238745)) (node (node (lf 3825524745) (lf 117660629778496) (lf 3825524745) (lf 3825524745)) (node (lf 57729796874309) (lf 16846340214) (lf 57729796874309) (lf 57729796874309)) (lf 7852564549) (lf 3490077))) (node (node (node (lf 2617319431) (lf 3375485) (lf 2617319431) (lf 2617319431)) (node (lf 93091568025198314593222676) (lf 9372062998708729348180) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 132506252353741) (lf 101165136543766) (lf 132506252353741) (lf 132506252353741)) (lf 7449960495)) (node (node (lf 95668115988618) (lf 100067638165556) (lf 95668115988618) (lf 95668115988618)) (node (lf 136351858475188) (lf 1130531059751780372) (lf 136351858475188) (lf 136351858475188)) (node (lf 135804653068487) (lf 8560181070686570725444) (lf 135804653068487) (lf 135804653068487)) (lf 69827109511283)) (node (node (lf 8117414155484147122316) (lf 112160789856286) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 17114325151) (lf 1130512371275055172) (lf 17114325151) (lf 17114325151)) (lf 15101305037) (lf 1711436586065756252)) (node (node (lf 11611234443) (lf 139651667968076) (lf 11611234443) (lf 11611234443)) (node (lf 128107668906183) (lf 91268592222216) (lf 128107668906183) (lf 128107668906183)) (lf 7986864231) (lf 3162419))) (node (node (node (lf 13356032135) (lf 1474612) (lf 13356032135) (lf 13356032135)) (node (lf 9002857885867424759956) (lf 882790748243132424) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 16309182611) (lf 7305658340891777351716) (lf 16309182611) (lf 16309182611)) (lf 7584211049)) (node (node (lf 46732801122323) (lf 112163071557696) (lf 46732801122323) (lf 46732801122323)) (node (lf 2056383) (lf 1130538756467507222) (lf 2056383) (lf 2056383)) (node (lf 66526963769417) (lf 9076843028238220197958) (lf 66526963769417) (lf 66526963769417)) (lf 140204310421719)) (node (node (lf 12886196380) (lf 136350985551916) (lf 12886196380) (lf 12886196380)) (node (lf 125908377247941) (lf 1098987171132375110) (lf 125908377247941) (lf 125908377247941)) (lf 1040479) (lf 3195139)) (node (node (lf 4228243495) (lf 9297933718055750565916) (lf 4228243495) (lf 4228243495)) (node (lf 8560262138234951729288) (lf 108860778528776) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 1908841) (lf 3178821)))) (node (node (node (node (lf 1204357) (lf 3277145) (lf 1204357) (lf 1204357)) (node (lf 7583686701) (lf 7896026214343152943150) (lf 7583686701) (lf 7583686701)) (node (lf 14027432133) (lf 7305658328797149446158) (lf 14027432133) (lf 14027432133)) (lf 16040943787)) (node (node (lf 24740957888523) (lf 98966650126366) (lf 24740957888523) (lf 24740957888523)) (node (lf 135802102669479) (lf 1130494775330652172) (lf 135802102669479) (lf 135802102669479)) (node (lf 134705007206597) (lf 8560226090190170095654) (lf 134705007206597) (lf 134705007206597)) (lf 68727597867123)) (node (node (lf 10256777044238822162438) (lf 139652204838996) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 12953559197) (lf 1130512369261789222) (lf 12953559197) (lf 12953559197)) (node (lf 778323) (lf 135256305746036) (lf 778323) (lf 778323)) (lf 66528306077785)) (node (node (lf 100067236438150) (lf 105565330604086) (lf 100067236438150) (lf 100067236438150)) (node (lf 1646665) (lf 1130534363923857512) (lf 1646665) (lf 1646665)) (lf 843877) (lf 3162383))) (node (node (node (lf 11074084997) (lf 3211625) (lf 11074084997) (lf 11074084997)) (node (lf 16308953267) (lf 9150485886046581620800) (lf 16308953267) (lf 16308953267)) (node (lf 1712209) (lf 130851414065166) (lf 1712209) (lf 1712209)) (lf 16980222125)) (node (node (lf 918828892453707914) (lf 139649520484396) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 66524816023607) (lf 1130534357884059662) (lf 66524816023607) (lf 66524816023607)) (node (lf 103367511405016791359471638) (lf 8560226100085774745656) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 136905641074869)) (node (node (lf 1302683) (lf 116558702215196) (lf 1302683) (lf 1302683)) (node (lf 4228243487) (lf 936849887965347896) (lf 4228243487) (lf 4228243487)) (lf 9224371956932425629850) (lf 1121531563521933528)) (node (node (lf 303113) (lf 139650862661696) (lf 303113) (lf 303113)) (node (lf 57729259970569) (lf 78074452492296) (lf 57729259970569) (lf 57729259970569)) (lf 16443580645) (lf 3440927))) (node (node (node (lf 2617434119) (lf 3506557) (lf 2617434119) (lf 2617434119)) (node (lf 99517816152213) (lf 130852286586990) (lf 99517816152213) (lf 99517816152213)) (node (lf 131956429430988) (lf 108861718052886) (lf 131956429430988) (lf 131956429430988)) (lf 140203907735783)) (node (node (lf 1543675923) (lf 138550545711156) (lf 1543675923) (lf 1543675923)) (node (lf 516147) (lf 16845537300) (lf 516147) (lf 516147)) (node (lf 9076798002144061571222) (lf 114362363281476) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 69826975260759)) (node (node (lf 10551960982613777399822) (lf 136350046027806) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 106115624304824) (lf 1071964473856475204) (lf 106115624304824) (lf 106115624304824)) (lf 16980353237) (lf 2089087)) (node (node (lf 1053937981860438154) (lf 138552693194836) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 128107132035269) (lf 7969822176946659196936) (lf 128107132035269) (lf 128107132035269)) (lf 6912794663) (lf 3408183))) (node (node (node (lf 109960357789828) (lf 1671244) (lf 109960357789828) (lf 109960357789828)) (node (lf 1499191) (lf 936833943771676680) (lf 1499191) (lf 1499191)) (node (lf 64327403610181) (lf 9002758795676143108132) (lf 64327403610181) (lf 64327403610181)) (lf 16175194345)) (node (node (lf 99516339626131) (lf 138551351017536) (lf 99516339626131) (lf 99516339626131)) (node (lf 1400987) (lf 1130494776941264932) (lf 1400987) (lf 1400987)) (node (lf 123709622509781) (lf 8560262142076933308496) (lf 123709622509781) (lf 123709622509781)) (lf 140204310323383)) (node (node (lf 15033958556) (lf 100067235512366) (lf 15033958556) (lf 15033958556)) (node (lf 1026932878649892996) (lf 972891879123910736) (lf 1026932878649892996) (lf 1026932878649892996)) (lf 17114603743) (lf 3293443)) (node (node (lf 7449468943) (lf 7822338307344378200092) (lf 7449468943) (lf 7449468943)) (node (lf 630859) (lf 8560262102494514708488) (lf 630859) (lf 630859)) (lf 132506789404873) (lf 3162439)))) (node (node (node (node (lf 80273610948740) (lf 3539291) (lf 80273610948740) (lf 80273610948740)) (node (lf 532525) (lf 7822338317239982850094) (lf 532525) (lf 532525)) (node (lf 13758931085) (lf 91268994875406) (lf 13758931085) (lf 13758931085)) (lf 16980467917)) (node (node (lf 9887797121270128132100) (lf 117658348077086) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 135801968320663) (lf 1044920335097200652) (lf 135801968320663) (lf 135801968320663)) (node (lf 8117540287063797563540) (lf 118758396592166) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 68727329169461)) (node (node (lf 100615985488007) (lf 136355548954736) (lf 100615985488007) (lf 100615985488007)) (node (lf 16980091061) (lf 1044926383417786406) (lf 16980091061) (lf 16980091061)) (lf 1810635) (lf 13872496543863466033208)) (node (node (lf 1035927981531652230) (lf 117659958689846) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 40136939708425) (lf 16846225512) (lf 40136939708425) (lf 40136939708425)) (lf 1925349) (lf 3326229))) (node (node (node (lf 13221601413) (lf 3482023) (lf 13221601413) (lf 13221601413)) (node (lf 31339638579221) (lf 9372026963314640552008) (lf 31339638579221) (lf 31339638579221)) (node (lf 6510223433) (lf 91269397528596) (lf 6510223433) (lf 6510223433)) (lf 1135039063197843628)) (node (node (lf 25840603750407) (lf 109962840309806) (lf 25840603750407) (lf 25840603750407)) (node (lf 8120639541) (lf 738675560972320788) (lf 8120639541) (lf 8120639541)) (node (lf 119311441748119) (lf 118759604551736) (lf 119311441748119) (lf 119311441748119)) (lf 134705544077493)) (node (node (lf 33537050976269) (lf 138548935098396) (lf 33537050976269) (lf 33537050976269)) (node (lf 12953575599) (lf 1130531062167699512) (lf 12953575599) (lf 12953575599)) (lf 6510321693) (lf 1121531562716496056)) (node (node (lf 7046733833) (lf 136352864600136) (lf 7046733833) (lf 7046733833)) (node (lf 57730333745161) (lf 9002749773083725561864) (lf 57730333745161) (lf 57730333745161)) (lf 1876165) (lf 3227941))) (node (node (node (lf 10134560903) (lf 3408255) (lf 10134560903) (lf 10134560903)) (node (lf 134702859493557) (lf 1130484879457419272) (lf 134702859493557) (lf 134702859493557)) (node (lf 5839167571) (lf 8560262110191096102934) (lf 5839167571) (lf 5839167571)) (lf 140203773452463)) (node (node (lf 12013707411) (lf 112162400469046) (lf 12013707411) (lf 12013707411)) (node (lf 1564861) (lf 1130504671606538262) (lf 1564861) (lf 1564861)) (node (lf 1777753) (lf 130855037943876) (lf 1777753) (lf 1777753)) (lf 136905775538391)) (node (node (lf 12819095695) (lf 98967589650476) (lf 12819095695) (lf 12819095695)) (node (lf 46734412128261) (lf 16845930564) (lf 46734412128261) (lf 46734412128261)) (lf 16980353181) (lf 115457101795695841518534718)) (node (node (lf 11611234469) (lf 138552827412566) (lf 11611234469) (lf 11611234469)) (node (lf 128106595131529) (lf 7674728314962298044424) (lf 128106595131529) (lf 128106595131529)) (lf 15638257831) (lf 3506491))) (node (node (node (lf 13422895236) (lf 1966192) (lf 13422895236) (lf 13422895236)) (node (lf 65424633258007) (lf 1044920334828765192) (lf 65424633258007) (lf 65424633258007)) (node (lf 64327135043605) (lf 8781541981979301953572) (lf 64327135043605) (lf 64327135043605)) (lf 132507124957392)) (node (node (lf 117108525670533) (lf 136352864600136) (lf 117108525670533) (lf 117108525670533)) (node (lf 4362575925) (lf 1130512369127571492) (lf 4362575925) (lf 4362575925)) (node (lf 136904298930391) (lf 130855843250256) (lf 136904298930391) (lf 136904298930391)) (lf 9372063017957968363702)) (node (node (lf 125906229502117) (lf 131953073193006) (lf 125906229502117) (lf 125906229502117)) (node (lf 5839069255) (lf 13959913552) (lf 5839069255) (lf 5839069255)) (lf 17114587295) (lf 3449251)) (node (node (lf 131403384971431) (lf 7822338308443889827870) (lf 131403384971431) (lf 131403384971431)) (node (lf 128656552321162) (lf 134149546344456) (lf 128656552321162) (lf 128656552321162)) (lf 136904835899593) (lf 3457357)))) (node (node (node (node (lf 4630585349) (lf 3440993) (lf 4630585349) (lf 4630585349)) (node (lf 1369155863667130412) (lf 7379562419573154644020) (lf 1369155863667130412) (lf 1369155863667130412)) (node (lf 5436399631) (lf 101164599672846) (lf 5436399631) (lf 5436399631)) (lf 16175112397)) (node (node (lf 112710479093899) (lf 139648580960286) (lf 112710479093899) (lf 112710479093899)) (node (lf 9076626847213796245654) (lf 698140415144149006) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9003002018649834291348) (lf 7305793459875714990136) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 139104664576213)) (node (node (lf 963857191810515078) (lf 139654889193596) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1564735) (lf 1130537658029604902) (lf 1564735) (lf 1564735)) (lf 1827019) (lf 136905775554745)) (node (node (lf 7046750245) (lf 139650191573046) (lf 7046750245) (lf 7046750245)) (node (lf 57730333745223) (lf 1130538762373087342) (lf 57730333745223) (lf 57730333745223)) (lf 1990891) (lf 3375389))) (node (node (node (lf 7231862348606289805445) (lf 3449251) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 64325255864357) (lf 9150548947436481200212) (lf 64325255864357) (lf 64325255864357)) (node (lf 62128917192781) (lf 127553281785876) (lf 62128917192781) (lf 62128917192781)) (lf 8523751535)) (node (node (lf 96217938911367) (lf 131953073193006) (lf 96217938911367) (lf 96217938911367)) (node (lf 136902151184567) (lf 1130511268542185492) (lf 136902151184567) (lf 136902151184567)) (node (lf 119311441649815) (lf 134152767569976) (lf 119311441649815) (lf 119311441649815)) (lf 9150688575524852891828)) (node (node (lf 85837127663780156267462668) (lf 98966650126366) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 12819292319) (lf 1130538758749208632) (lf 12819292319) (lf 12819292319)) (lf 8389369933) (lf 2072827)) (node (node (lf 7046897673) (lf 117661435084876) (lf 7046897673) (lf 7046897673)) (node (lf 110514274869385) (lf 7674593206973476683784) (lf 110514274869385) (lf 110514274869385)) (lf 15369543845) (lf 3326247))) (node (node (node (lf 11208351879) (lf 1277980) (lf 11208351879) (lf 11208351879)) (node (lf 103915996881045) (lf 747682759421771784) (lf 103915996881045) (lf 103915996881045)) (node (lf 16309199059) (lf 130851950936086) (lf 16309199059) (lf 16309199059)) (lf 1144046262788341934)) (node (node (lf 14161436819) (lf 136351656640566) (lf 14161436819) (lf 14161436819)) (node (lf 2056381) (lf 1044920335768289302) (lf 2056381) (lf 2056381)) (node (lf 53332287348809) (lf 114362497499206) (lf 53332287348809) (lf 53332287348809)) (lf 140204444672183)) (node (node (lf 12953313437) (lf 112161729380396) (lf 12953313437) (lf 12953313437)) (node (lf 11953940565910847266820) (lf 1044943975603830854) (lf 11953940565910847266820) (lf 11953940565910847266820)) (lf 8523620447) (lf 1148555360443547838)) (node (node (lf 846771849111306380) (lf 139654083887216) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 128107668906121) (lf 107761266884616) (lf 128107668906121) (lf 128107668906121)) (lf 16577781959) (lf 3408193))) (node (node (node (lf 5033271307) (lf 94568469331996) (lf 5033271307) (lf 5033271307)) (node (lf 93696104703966975552176150) (lf 1130537656016338952) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 119311307530389) (lf 118758262374436) (lf 119311307530389) (lf 119311307530389)) (lf 16577896691)) (node (node (lf 954848892909928580) (lf 131955086458956) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 4094074925) (lf 1107975678689460260) (lf 4094074925) (lf 4094074925)) (node (lf 136903762026697) (lf 130856380121176) (lf 136903762026697) (lf 136903762026697)) (lf 9372058511608756486326)) (node (node (lf 125355869642884) (lf 100067638165556) (lf 125355869642884) (lf 125355869642884)) (node (lf 118210990497927) (lf 1130534362850115672) (lf 118210990497927) (lf 118210990497927)) (lf 1585320401457348688) (lf 3178761)) (node (node (lf 855780147877691534) (lf 7084369473998944649260) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 12249052440094493458444) (lf 114358605185036) (lf 12249052440094493458444) (lf 12249052440094493458444)) (lf 1080992019110461640) (lf 3244369))))) (node (node (node (node (node (lf 1161938600137375748) (lf 3359063) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 8781505959233624260750) (lf 9150548925446248644652) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 13758980293) (lf 7305649321597894688782) (lf 13758980293) (lf 13758980293)) (lf 1925323)) (node (node (lf 13624270987) (lf 138548935098396) (lf 13624270987) (lf 13624270987)) (node (lf 105015777091735) (lf 1130481581190922252) (lf 105015777091735) (lf 105015777091735)) (node (lf 134704738771141) (lf 7305793449980110340134) (lf 134704738771141) (lf 134704738771141)) (lf 16309182643)) (node (node (lf 47832447049751) (lf 131955623329876) (lf 47832447049751) (lf 47832447049751)) (node (lf 8389107741) (lf 882796796832153638) (lf 8389107741) (lf 8389107741)) (node (lf 1117015867454570696) (lf 134155988795496) (lf 1117015867454570696) (lf 1117015867454570696)) (lf 66528440295513)) (node (node (lf 127005875364007) (lf 136351522422836) (lf 127005875364007) (lf 127005875364007)) (node (lf 126457260597382) (lf 14496522328) (lf 126457260597382) (lf 126457260597382)) (lf 15101305049) (lf 3178765))) (node (node (node (lf 4630814725) (lf 3309923) (lf 4630814725) (lf 4630814725)) (node (lf 12148170899) (lf 7527136373262611120182) (lf 12148170899) (lf 12148170899)) (node (lf 12322920488879407054862) (lf 8781623034677966864398) (lf 12322920488879407054862) (lf 12322920488879407054862)) (lf 16980418765)) (node (node (lf 774704907278172292) (lf 131952938975276) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 3825655861) (lf 1130512367651176462) (lf 3825655861) (lf 3825655861)) (node (lf 65426780905495) (lf 8560181064089500958776) (lf 65426780905495) (lf 65426780905495)) (lf 139104933028021)) (node (node (lf 237595) (lf 105563585773596) (lf 237595) (lf 237595)) (node (lf 4228309039) (lf 1130511270958104632) (lf 4228309039) (lf 4228309039)) (lf 1728667) (lf 136905641238713)) (node (node (lf 7046897703) (lf 123158187999296) (lf 7046897703) (lf 7046897703)) (node (lf 44535120437257) (lf 7674476113383164837896) (lf 44535120437257) (lf 44535120437257)) (lf 7852564517) (lf 3522845))) (node (node (node (lf 4764803079) (lf 3391869) (lf 4764803079) (lf 4764803079)) (node (lf 101716973740197) (lf 9372081013107238862932) (lf 101716973740197) (lf 101716973740197)) (node (lf 132506252353737) (lf 107762206408726) (lf 132506252353737) (lf 132506252353737)) (lf 8523735087)) (node (node (lf 95668115988614) (lf 105565196386356) (lf 95668115988614) (lf 95668115988614)) (node (lf 136352328261814) (lf 1071941933398343700) (lf 136352328261814) (lf 136352328261814)) (node (lf 135804116066455) (lf 108864805060676) (lf 135804116066455) (lf 135804116066455)) (lf 69827109511255)) (node (node (lf 1302559) (lf 116558836432926) (lf 1302559) (lf 1302559)) (node (lf 1581121) (lf 1130522266879852612) (lf 1581121) (lf 1581121)) (lf 16980386013) (lf 14020088513050675216444)) (node (node (lf 15772000427) (lf 117661971955796) (lf 15772000427) (lf 15772000427)) (node (lf 119310502125705) (lf 7231952413996934955016) (lf 119310502125705) (lf 119310502125705)) (lf 7449927751) (lf 3195187))) (node (node (node (lf 7305658333200028598407) (lf 1490998) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 9002839869819446395028) (lf 1130511267736879112) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1089988771796639890) (lf 7969741127546529169444) (lf 1089988771796639890) (lf 1089988771796639890)) (lf 7584211025)) (node (node (lf 46732801187861) (lf 116561118134336) (lf 46732801187861) (lf 46732801187861)) (node (lf 1466539) (lf 10403102742) (lf 1466539) (lf 1466539)) (node (lf 103972048137830297584173128) (lf 127556637229126) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (lf 140204310421687)) (node (node (lf 15033680028) (lf 138550008840236) (lf 15033680028) (lf 15033680028)) (node (lf 117111747289221) (lf 1130538759688732742) (lf 117111747289221) (lf 117111747289221)) (lf 778271) (lf 3219847)) (node (node (lf 3154436111) (lf 9371765730346996776988) (lf 3154436111) (lf 3154436111)) (node (lf 8560262142083443769480) (lf 7969930263337716285448) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 8121098345) (lf 3195205)))) (node (node (node (node (lf 1138823) (lf 3359067) (lf 1138823) (lf 1138823)) (node (lf 532527) (lf 9371765740242601426990) (lf 532527) (lf 532527)) (node (lf 114912724033677) (lf 7674593210272011567118) (lf 114912724033677) (lf 114912724033677)) (lf 16980517099)) (node (node (lf 42333143932933) (lf 105563719991326) (lf 42333143932933) (lf 42333143932933)) (node (lf 100617327796375) (lf 828747552983023628) (lf 100617327796375) (lf 100617327796375)) (node (lf 121510330671253) (lf 8781587019075087368230) (lf 121510330671253) (lf 121510330671253)) (lf 68727597867093)) (node (node (lf 84023517546408279781031942) (lf 131955757547606) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 16980123837) (lf 936839992360697894) (lf 16980123837) (lf 16980123837)) (lf 104576584825608356753915930) (lf 66528306077753)) (node (node (lf 126456052433063) (lf 109963377180726) (lf 126456052433063) (lf 126456052433063)) (node (lf 44535120453701) (lf 1130537662458789992) (lf 44535120453701) (lf 44535120453701)) (lf 942181) (lf 3195157))) (node (node (node (lf 13221568645) (lf 3309929) (lf 13221568645) (lf 13221568645)) (node (lf 16308920467) (lf 7896161336625625464904) (lf 16308920467) (lf 16308920467)) (node (lf 5436448841) (lf 134149948997646) (lf 5436448841) (lf 5436448841)) (lf 1135039063198040268)) (node (node (lf 918828892453707908) (lf 98967723868206) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 8120639543) (lf 9529679886) (lf 8120639543) (lf 8120639543)) (node (lf 103367511432038939215052822) (lf 8781587028970692018232) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 139104664461525)) (node (node (lf 1269907) (lf 117658213859356) (lf 1269907) (lf 1269907)) (node (lf 8523341871) (lf 972878684984377400) (lf 8523341871) (lf 8523341871)) (lf 6510321749) (lf 1121531563521933496)) (node (node (lf 860197) (lf 116561655005256) (lf 860197) (lf 860197)) (node (lf 57730333810761) (lf 82472499068936) (lf 57730333810761) (lf 57730333810761)) (lf 15638241477) (lf 3473695))) (node (node (node (lf 4764917767) (lf 3539325) (lf 4764917767) (lf 4764917767)) (node (lf 134702322573461) (lf 698134917183275016) (lf 134702322573461) (lf 134702322573461)) (node (lf 131956429430984) (lf 7969930271034297679894) (lf 131956429430984) (lf 131956429430984)) (lf 132507192058031)) (node (node (lf 5570207763) (lf 139650057355316) (lf 5570207763) (lf 5570207763)) (node (lf 516123) (lf 747682760361295894) (lf 516123) (lf 516123)) (node (lf 9076770979996205891734) (lf 8560262135479863541828) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 69826975031351)) (node (node (lf 86441664369572064459407374) (lf 138549069316126) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1613893) (lf 1130537660042870852) (lf 1613893) (lf 1613893)) (lf 14832803997) (lf 14093884496544902529118)) (node (node (lf 1417261) (lf 139652204838996) (lf 1417261) (lf 1417261)) (node (lf 114912455598217) (lf 8560117987306438590472) (lf 114912455598217) (lf 114912455598217)) (lf 16040927463) (lf 3424567))) (node (node (node (lf 109960357789828) (lf 1736788) (lf 109960357789828) (lf 109960357789828)) (node (lf 31339772796951) (lf 1130517864806744072) (lf 31339772796951) (lf 31339772796951)) (node (lf 48933972254741) (lf 91270471270436) (lf 48933972254741) (lf 48933972254741)) (lf 16175194321)) (node (node (lf 117108525670547) (lf 139650862661696) (lf 117108525670547) (lf 117108525670547)) (node (lf 2056363) (lf 828752501791981604) (lf 2056363) (lf 2056363)) (node (lf 119311441764553) (lf 9076770976141740277840) (lf 119311441764553) (lf 119311441764553)) (lf 140204310192311)) (node (node (lf 3557138469) (lf 105564793733166) (lf 3557138469) (lf 3557138469)) (node (lf 1026937276696404100) (lf 1130522267685158992) (lf 1026937276696404100) (lf 1026937276696404100)) (lf 15101321375) (lf 3318163)) (node (node (lf 61026049777679) (lf 8855392004271011168284) (lf 61026049777679) (lf 61026049777679)) (node (lf 15772262603) (lf 118756383326216) (lf 15772262603) (lf 15772262603)) (lf 136904835915977) (lf 3211591)))) (node (node (node (node (lf 1089541) (lf 3318163) (lf 1089541) (lf 1089541)) (node (lf 925741) (lf 9298077843139431333934) (lf 925741) (lf 925741)) (node (lf 8117504253868195217548) (lf 7305739393590442262542) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 16980467885)) (node (node (lf 9887797121271134789642) (lf 131951999451166) (lf 9887797121271134789642) (lf 9887797121271134789642)) (node (lf 7010591510958326464662) (lf 1130531059214909452) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9003002018649834406036) (lf 127554489745446) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 139104933028083)) (node (node (lf 118208171532423) (lf 139654083887216) (lf 118208171532423) (lf 118208171532423)) (node (lf 12684992669) (lf 1130531060959739942) (lf 12684992669) (lf 12684992669)) (lf 2056413) (lf 13872496543862660726840)) (node (node (lf 319525) (lf 131953610063926) (lf 319525) (lf 319525)) (node (lf 48933703852103) (lf 1099009161364930670) (lf 48933703852103) (lf 48933703852103)) (lf 1990885) (lf 3162391))) (node (node (node (lf 11074183301) (lf 3252619) (lf 11074183301) (lf 11074183301)) (node (lf 64325255864371) (lf 9298276015816687157320) (lf 64325255864371) (lf 64325255864371)) (node (lf 7584096337) (lf 101165002326036) (lf 7584096337) (lf 7584096337)) (lf 1135035764260307116)) (node (node (lf 3154370575) (lf 112161863598126) (lf 3154370575) (lf 3154370575)) (node (lf 8120705081) (lf 747682760227078164) (lf 8120705081) (lf 8120705081)) (node (lf 122610110881991) (lf 8781695115361749106744) (lf 122610110881991) (lf 122610110881991)) (lf 9298276040563618513108)) (node (node (lf 10478164980977407000588) (lf 139648446742556) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 12953575583) (lf 1071957876786708536) (lf 12953575583) (lf 12953575583)) (lf 6241820749) (lf 1121530463204868280)) (node (node (lf 466953) (lf 138551887888456) (lf 466953) (lf 466953)) (node (lf 114912455614661) (lf 90169080578056) (lf 114912455614661) (lf 114912455614661)) (lf 1876133) (lf 3309861))) (node (node (node (lf 11208302727) (lf 3441023) (lf 11208302727) (lf 11208302727)) (node (lf 101716973625493) (lf 1130485978969063432) (lf 101716973625493) (lf 101716973625493)) (node (lf 5704933395) (lf 118757322850326) (lf 5704933395) (lf 5704933395)) (lf 1144046262788374758)) (node (node (lf 14161191059) (lf 116560447045686) (lf 14161191059) (lf 14161191059)) (node (lf 1548467) (lf 891797948437413910) (lf 1548467) (lf 1548467)) (node (lf 53332287348821) (lf 7969930297422576746566) (lf 53332287348821) (lf 53332287348821)) (lf 136905775538359)) (node (node (lf 14966579343) (lf 100067101294636) (lf 14966579343) (lf 14966579343)) (node (lf 11953940565911115726917) (lf 1130517868967493702) (lf 11953940565911115726917) (lf 11953940565911115726917)) (lf 1826911) (lf 140204310388959)) (node (node (lf 103915460010125) (lf 139652339056726) (lf 103915460010125) (lf 103915460010125)) (node (lf 128107668971721) (lf 7969876220142187741192) (lf 128107668971721) (lf 128107668971721)) (lf 16577847527) (lf 3522875))) (node (node (node (lf 1138699) (lf 2031736) (lf 1138699) (lf 1138699)) (node (lf 65424633159703) (lf 1130531058946473992) (lf 65424633159703) (lf 65424633159703)) (node (lf 102762974726248130400632852) (lf 108862657576996) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 1990771)) (node (node (lf 117110136348821) (lf 138551887888456) (lf 117110136348821) (lf 117110136348821)) (node (lf 4362575917) (lf 972867689868099620) (lf 4362575917) (lf 4362575917)) (node (lf 136903762043081) (lf 135253889826896) (lf 136903762043081) (lf 136903762043081)) (lf 9372063017957968232630)) (node (node (lf 125906229436549) (lf 136351119769646) (lf 125906229436549) (lf 125906229436549)) (node (lf 5839052807) (lf 16846028880) (lf 5839052807) (lf 5839052807)) (lf 1843297) (lf 3482023)) (node (node (lf 131403384971407) (lf 9371909846634584522782) (lf 131403384971407) (lf 131403384971407)) (node (lf 1679437) (lf 82472767504396) (lf 1679437) (lf 1679437)) (lf 136905372803273) (lf 3359055)))) (node (node (node (node (lf 1409392645) (lf 3490145) (lf 1409392645) (lf 1409392645)) (node (lf 3691421747) (lf 7527172400960118521908) (lf 3691421747) (lf 3691421747)) (node (lf 7449747471) (lf 107761669537806) (lf 7449747471) (lf 7449747471)) (lf 16175112365)) (node (node (lf 95118293049477) (lf 95669054717996) (lf 95118293049477) (lf 95118293049477)) (node (lf 9076653869361651826838) (lf 738675560569667598) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1761367) (lf 7674728341350577111096) (lf 1761367) (lf 1761367)) (lf 139104664576181)) (node (node (lf 963870386419851410) (lf 86871887822876) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 4362592311) (lf 1130538757541249062) (lf 4362592311) (lf 4362592311)) (lf 2056415) (lf 136905775456473)) (node (node (lf 466983) (lf 109964048269376) (lf 466983) (lf 466983)) (node (lf 48933166964745) (lf 16846274670) (lf 48933166964745) (lf 48933166964745)) (lf 133056612319460) (lf 3391773))) (node (node (node (lf 1105927) (lf 3506553) (lf 1105927) (lf 1105927)) (node (lf 64325255864341) (lf 9298122900026426048596) (lf 64325255864341) (lf 64325255864341)) (node (lf 12396716473473078755400) (lf 134150351650836) (lf 12396716473473078755400) (lf 12396716473473078755400)) (lf 69826572574767)) (node (node (lf 783713206178758790) (lf 136351119769646) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 136902151184565) (lf 891797948303196180) (lf 136902151184565) (lf 136902151184565)) (node (lf 135804250415255) (lf 135252279214136) (lf 135804250415255) (lf 135804250415255)) (lf 9298262528114529304756)) (node (node (lf 10537312397) (lf 100066161770526) (lf 10537312397) (lf 10537312397)) (node (lf 17114325175) (lf 12349300792) (lf 17114325175) (lf 17114325175)) (lf 6241755165) (lf 2089211)) (node (node (lf 1400875) (lf 131955086458956) (lf 1400875) (lf 1400875)) (node (lf 119311039013063) (lf 7969741112153366380552) (lf 119311039013063) (lf 119311039013063)) (lf 1892455) (lf 3359023))) (node (node (node (lf 13355835527) (lf 1294366) (lf 13355835527) (lf 13355835527)) (node (lf 134702322458773) (lf 1130494775062216712) (lf 134702322458773) (lf 134702322458773)) (node (lf 14295916691) (lf 134150485868566) (lf 14295916691) (lf 14295916691)) (lf 1144045712696983726)) (node (node (lf 7748434236364146507923) (lf 138550679928886) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1564851) (lf 1130531059885998102) (lf 1564851) (lf 1564851)) (node (lf 66526963769431) (lf 8560262136579375169606) (lf 66526963769431) (lf 66526963769431)) (lf 136905775440087)) (node (node (lf 15100797085) (lf 116559775957036) (lf 15100797085) (lf 15100797085)) (node (lf 117111747322053) (lf 1130531063107223622) (lf 117111747322053) (lf 117111747322053)) (lf 6510338079) (lf 1148555359906676926)) (node (node (lf 1433647) (lf 138555109113976) (lf 1433647) (lf 1433647)) (node (lf 8560262142083443769540) (lf 7674737322161552801800) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 16577781927) (lf 3506497))) (node (node (node (lf 9597722763) (lf 95667980976156) (lf 9597722763) (lf 9597722763)) (node (lf 93696104730989123407757334) (lf 1130538755527983112) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 134704470319301) (lf 8781695104366632828964) (lf 134704470319301) (lf 134704470319301)) (lf 16443662547)) (node (node (lf 954862087519248530) (lf 136353133035596) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 4094074909) (lf 11007123492) (lf 4094074909) (lf 4094074909)) (node (lf 136904298930377) (lf 134154915053656) (lf 136904298930377) (lf 136904298930377)) (lf 2039929)) (node (node (lf 125356406513796) (lf 105565196386356) (lf 125356406513796) (lf 125356406513796)) (node (lf 127007083520135) (lf 1130537661385048152) (lf 127007083520135) (lf 127007083520135)) (lf 1585320401457315920) (lf 3211529)) (node (node (lf 1071961176664260774) (lf 7896026213243641315372) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 12249052438445024641036) (lf 118756651761676) (lf 12249052438445024641036) (lf 12249052438445024641036)) (lf 1117020816129425608) (lf 3293521))))))
set_option maxRecDepth 524288 in
private def p24957 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xa546eb4e4989460de2723c28b1a9d391602f838a9c23177c7084e438c0e14b2720c0651ab120a62b984d28f7b1ef42c887d9105111f623e852c9b2f15746cb49cb89c2272a71fce2f0bf91e36420878c9bff16bc2448dfe8fa3214c3e882d29c7b19f437946338b56181433686329c77167432c4e39805601b271bc5d31c6b0f241c34e338916142224ec02b00d5126624c8513093938c637184ce9c5f165432c4e2d8ba217ea715c5230a3a1322714c02900d5388e2d685fe90170b640fe479790821e5a3f3c0351c45094e129824905e513ae3f3846f1086202c2754e27819a0432712c1510181388e20a836c9c4304fc01880a89c3f195c70ec6d30b3d386e0238dfc9c331a041794e178efe01a270ac5d30776384e2d785fe9c230a340c94e0f803a0d72706c6050cb1382e33685cf0cb138263368d709bf337e43174e078f3e1eaa702c1cb05e5370e6e187e69c0700746fb4dff807237fa700c5d50edd37fe1e8836e9bfb172c25083789bf7033408444b99aa21fba25ac4b9096a14b26fcc59d0d6d37de2d2846d06b937d637a86530b3d37ce48a863d123513461de8dba899f133c28d84d09adb01946b64df188b613326f7c46f06b9042e1bc810b0f361fc214fc5cb094e0de214ec29d05be0a7a6f6c5ad0e4e17fa6f5c00d0012046a38ec67d0e3a1be23ddc7bb0f3720c43cd4de987ba01ca135c05f070d099e13582d704cd379e094873b0aba0cc43a88d150295353e0328d4e9bcb12ec1c141238a2e144419f875c823f048c008811e9bc71b7424646c185621aee4c382b712fd18e636085970d7518d631c85950c693786240852c814f01fc0534ddf8cfa1ae26eec67d0b721ae2144c28905060bca6edc33b052d376607b82648df701fc05546f78dee166c37d484785a6211c4224dd78bbe06526eac3351ac520f62a1854506e11f5e16987e30fad1f3e41e87ce9ba71b2c363899c9ba301fc054445d88ba1a226e7c07f018137360e280149b9701441bc4dc9844a0bca6e3c03901f937162ed859e81b7036c25a8466919b3714466868f1191371634886931215370e421877e8f8720dc3e147ff902e1ffa6c8c0111b2137061d9839914d536fe0e181fc900720f44014dbd87a636ee017836e9b73167c3a086830a5936de1e885f89b6b173c2fd484790a61f423b9c8470ee6206c2bd483b90961c543bac77510751d1629987448fdb21043f64db380aa01b26d8c87110ce041c42f467f8e8219fa6d7c5a3074a0d6a3dac78b0f6936b632c81c305e519fe33f852c9b571acc3a540af8aea0d143af40ad815a002c0574da98a960d7c20b4da78e7e15c4377875c8d5f04a419680b702991a76357869d0b3d369618287489b47207c41087de9b4318140814d9f8ada367639f83390ebd12ae25588090f591d9e093857b08e204e2081c73d0e9619f42d9859e81ff03fc006810280eb00b42dd825902fd01ce03a800900e51d9600387670ec9366e30583f4898f018c2634d998e7e1b4c3ae851b0d11365e2be87531abf344c40c44c7898e357a3dbc5af06d11e4e2d885fc8edf0a2c0c9448d867e1d6a074c7b701d21dbc3c9447f88fe12342964d958baa064a6c9c30d02cd04760a8811d1b23004c0604d8f82d615240b24d8d845a0bca6c5c6ad0e6536262e983889b0f089414c480d807204023b5c76b101a13a23b0c73f0ec1361601d8014955b116c296478f877635ea002c1c303b9000600280010f1d2aae5568aab0a59360e2de803b06d902fe0a8811b002602fa3c7c0eb0f1e13a26c0c151018935fe25e83bf070935f61e08d7b8ba60e1a6b9c0d505e51e560a88d728ee31dc43ca4089826202226a4c83110191ea66a487a89af317642f081fe9acf359c3d44d778c76080a6bac7770f5d1d1639c87449ae70304009811a9ae3181432b4d6f8e7e06542ed85df0ec135b62f083869ad7177c0c94d699282057c4934d6790a620626b2c0f501de00526b1c1c3040535862a584949abf17741c54d5d82c2058c48f4d5b9a9615f26acc5e10715355e2f081949aab151422084169aa7116c24d478b906e1e2a3fbc8530fed1e4641887908f97151420b478f8f961e3a6a8c8430fcd353e2f08192900f214c40347f98f3e206a3bbc7770ff1353640c857c9a97346440d4d4990a62112404c7751011351e27487e70f97210c40547a18f9620f43d0475b8e7e1d6a6a2c7e7108620b26a1c12d026203026a0c69106021d1a69fc6050c6134f63e5883d109534ee2eb86569a73070c0ff4d378ba217e2301c5930de9180630085930c0534d62cd859d0cad34ce2c985950cad21463bc884c9067214442988329a430c0c6904d319a262112697c73b0aca18f43a74d2b85fe34aa696c2a105ce081a3dcc7390f7134ae39c85410d221d1a694c7e10691349e3ee879f90921e7a3e4c8490f913496070868b092d348e2ec8063070d34862a087489a3f089468ec1c306220bca412c1270a8204e23f0cd190fb91ee62a087468cbb16e41b7465b90821ee2063c65b0b321972062c0c5001e031a3bdc77b0fc11d8e3b188250b211f0641a87c08f7f214c3df4d1b88b6125a68cc849108d345e42987a89a2b21643d8c8210f61344e42988508f4b214442987da8ef31de43d24d11886e156c2be4d0f824e14d417c81388b0304a42af8323029515fe2c0850b0afd) (q (ReplayFast.packedGroup 6 0x1740c6484b8a520bca401c80310953cae19885690ea53ca62b88d9c848b0bf40b782b504893c862db817c9ddf0384777413d860604f434a87a7109e3c8276ac53d0e911a0e34184668e2b1c5476a8750829f041c3aa8d15029d35de0588d769e4f16dc0bd4f258dba1d72791c52f09c615e229bc55d0a6d3c8629e87469e3f14f440f4f1d8ca2378a78dc3ed07f93c66353874a9007200c23b4ddb830a376a78bc61f1e2b184c2cf4ef98ac23be2789c3250ea13bee2b28efa9e230c0434a8746907f1f6441f4f0f86e61322786c56706623bea785c34f09253c2631f87529e0f089413248338b6a0dba1fdc3ed07f519ae419866a9a7b0c0469e87469e0b1f3c3d64f038b720db2780c5db031d3bfe02e82029dfb344c3a948058f4e201277dc63d0ea53be636387509def077477ac5b702fd3bce18385410e913bc622d84ca9ddf1a2c1324279830209e2776c3ed084d3bae02e80149dd321343ec85789dcf35d42134ee589be15fa771c3310ea234540a64ee18bba0e0a76fc6470ea534f669e82429dbb215468c88009db714e434787469db31a3c3dc4ed79a621d1a76ac77510ad11ee23d852c9da71b3c3a84ed1865614de3648750827b0bf429b809101ce04f2767c5d5031d3b361fa852c9d970414361829a9a8f018c1c2435d88de00946a3835c9d93218c05b885e9d8f00b40be4af587922bd2725c6bd0d6e08947254ec581aa08c2761ceb105e539ee02e8e7a9d830d142ba875c9d7f15b43ae4ebd80be396a75dc6710bf936de23a8db69cf3017473c4e3b8b3638ea75cc03302f93ab62de8eac9d4b00dc75246818d0208c2743c5bd00763a1a3b7c0610edd3ade01b85bb04be05fa4ecc43113b136ae1dc8daa9d6b16f401d83709b37020c6cd4eb3877e0e1a758c60d03993abe069825702013ab601d836e896f12dc258852c9d5710042964e2580b63892754c5890a0139862d783cd1cc1197601c865c9cc300d47304e998b5e3a62753c13f014d3a962d88ea384ae05fa750c0650f1d3a7e0318d7a9d3b089414d4e9b8ba61cac1e285fe9d330eec1b64e978bc206420bcc25102f13a5602b8e289d270f640394e91844a0cec14d4e8f8a221332746c02d00e13a2e2c9817c9d1316c40be41d7805a399a0bcc1d702f13a1e0c9819102fe347c0be4e858b7a05fa741c5bd02f938de02c8e369d033924251876b8ed61fc2729c0cd00f2007c7298e489cff01646bd4913805a01aa488c911122639f626b89089cf707ec2ed81949cf307ec3c84485867a0a6a23ec48508f939260278e4898cb1a5c2cf4c0b98ca302a73bc333069931ae2bd87c5103531966358c649ceb034c4064c77844a0982632cc6518ed35660e5859e892312441b84c6598ca015c6ac4c7f8c1a02040e64c6598ca302a41ac5d7106931966328c6b883a31e2632cc7918fe319402c8c6a98ff31e40398c77079201640d18c7e9ce715dc0b44db59a6636d2738c5cf0b5619b42fd4e6f8b5617ea736c5ad0ba21c642fd4e6b867e0bca734c57702cd399e02a806a9c9b17641c547e384b6124a275c4eb0fc538f626f887098d7107c1c585d918d531fe20f838b0bb231fa6fac0f101bd20de01188369b6f16941ae4dab89120dba6d2c2d5054135a62d7836c9abb174439085fe9a83089c06f4d2d80ae01ba638c5d10e3238f2487c8db020e243a631c22b01bd209e4138c710346318a25cc4b906f1348624a8c758a46105a604c7d30fd11976248865c980f01641c24af580b236224d8c57502b5214e1f8808890932bcc57a852c90870cec69648419aa20d6241cc725093520be26f89b08fff1ffc417483787f236ba418c831180e107c63a48359a6a1bca407cd19101d20c620e841b1811209e0dc819f18d11e462ed8190800f1e4400343898bc20e223b3c5350ecd20862eb8df48217013c08540bf80b602fa3cac05b0f291b061a386c0903f1ce46d248178e7a36aa40ac5af1b6d20466ae8d688273049c09c414d8252053209dc127027504f6093813c826f049c09b414f8252053a0a5c1290295052609481488eab1cec3aa47518e761d423a7c73b0e9d203e39c8d2090031ce46a047478e721d1a3a4c7390e911d4e39d87528fc70ea472647b38fc61eca3d3c7e30f4d1f66410881e8f0b1f643c2476d902e1db23fac8350fe91f1642487c485a7212416947f390921fca3e3c8530f8d1ff641888388fa720dc3fe42239086088a3c4c8430f111da642087688b23209c2c8450f902a143a3e3c80f0a1d1f16408850e88b3200422c42d38fa60b4a111c7c704451da63e28222800f1da4003476d8eda001a732c5d90705398e02a8e289c370e7c70d445d8e821172357c5670d5d35fe0318d7e8f2717543c940df825e037a344c7410d111d6639f87588ebb1cfc3ae475f8e7e1d7a0a2c12b02891d2e39e874a82b704b40ad47b9860e1ee214ac061052938060308e009b4f0cfc6d340af8e7e02ba6abc0651aad3986207836c9cbf0b9c17082989027116c26447d58a1e0b4c3ea88129cbb01641c34e4d804a393272dc5d9070d1f9e2da87e69a3f0cec68f47d590421f5272cc0571c21395e14082f29cab01ac6b5c00b01850a5614a8d6a823b015408e4e538eca1fba728c28d1c9f177c0c74de58bba3792726c5a31bdd37862ef828d0e39123e2478de09c970c541794dd780c2) (ReplayFast.packedGroup 6 0x181470540e396ea087417182ed03fa038c16d80c903ba011409283c1071a0d6444f81d115e20e9457c43598a56148428c85271af60d621e0c21d05da038c16d80c903ba011429585210a32149c20b8f7907820f241acc35916150f067bc852b0a4214642938d7b1f5e0d660cb8848843b032454581971511038e5ba8d4301c6107454240e385da350c29582db019207745ba80450a32049420b80e3043a07447c74125825e04c4092421d883a2a7a092c02f0029038e20e8aa48193011404cc12f026202360168014808b0f045ba80450f1e023406483f9013103267d28b42811b011454083c107ee3e843c7808d0a560bb409782db0a42146429381311b0a077431980c9083606b457d404595021e3c295812f0a4214642938131008a0e6c1d38b431b0a03260d68848808b1e3c02280999ee62a4203dc41b153101160d6878f0a56148428c852701c601141e08fa10f1e02342d58099026204bc6c28b431496006409281a1036e2c2c59485d50322064c7008ea506b2077c1368ad7157e198403d4099878201147d0878f011a06dc10e80990a420b8c20d841d019218142e78e710e421d743368656819314ac176852105c614642938131025a07fc064446b8a420b8c336875f172e31c45cd4099826204bc6c280190b5604942ea8191032638041ac81df04da1984336846b083602645708a4d00f511ae20d8b4c86b317543c985fb0e560f8210ec047003206845818e170f123e345518e7908362cda022c01907823e843c7808d0b5614ac09785190262073c0e880450efe35440db821d1b0a105c3198131025e36147ba803706b2106c5948b43157e05ec6db8b6486b32d3404c8b371b6e05ec5cb421d8a56148428c852701c73e9c424404587823e843c7808d01c6011c022804316162b5c7008135836e2ca2071c01900d1026657d8b371d4a2b1a046c52b025e04ac28c8131152a29d45b88b5d00320e6c0238099026a074457c8d85082e0f8c5a489e9011a005401b8ac31c2e35443b280e306b104d654a8a7516e22d7404c804707360064295812f0256146409881ad15f2361420b83e3169227a45018015006e05cc5618a1f01ce01a46e18358813304bc09883f91692361403ec1ad15f101ee02180cd00d21dfc3be87811aa21e243cb87c306b60d6404a8099021a042410e858f08e611ac073807d00f604d42b183230ed21f523c7cfa10f1e2e4a50ac6970d111e3e2d58a1507821484293878f149e391c74d8e11099a3d346c44a4f878235ec1e282db05c60d3428c85210b1604ac0968168942b3e4452e83c114da293c7d685d30b5614ac176812f05c614642938131033e29645308d851d4a3a6c20b8a6514a6125453883f908de3ecc0ff8a7903d228527d9c5ab05d2149c3028e710b3e1c9c39086889f233eb42d583c10a5604bc28c8527026206840db8a5915162c3c5818d851d4a3a6c20b8b07092a2adc58883f91f213ec634b874a9f5f2c3c5838aeb07f207445014fad9f4229d40d08b1487833e841e08b9296d306dc59943c19502350c5b483c10baa174c7d443c19a860bb45b482e3040619cc2d583c103223ea60d08b191616109455043c1878217f2453cfa9114e228410688e8914f082c10988a69f53227c7d488bc9f5704ac09681669f5308644594f89869a05a27bbc2bb04c92da6302866f16d216ac7bb85cf0a420b8c2fd81931e4b3c9432b4b6996d23e847c48a749f473d4c3a54f898c0a06840d681b7162a2be459985db0b6e3e242cf4b699f422e4c5b485210b9e19bc30282e31f452da62e7866f05b60bb40ee85b716d217ea7bbc5cf05da0b8c7bb4b698c0a19bc16d82ed03ba16dc2e78e1e96a72d4c1ca8b689f4f10746a18a9e9f4b10746a18aa49f471d7432b4fa183762a027cfc04706f13e763028dc48fc704bc09585190a4e03f43f180fa9f3705cc0ee4f998b6a0f2c7cbc40d06d91a96352874a9f2b166431b4f9387a21cac2ff4f9188de26ea7c7c3f911453e3603c80949f1704ac096858902cd3e2617485271c2205ec3444f878182080a555c55f1e8903260648aaa9f0b17540c84f8389760a6a7c0cf8103da079c58c4f818a56148428c8527154207a45554f7f826204b40644f73883a3dca7bec32306913dee7bc83d514b329640cb81ad14b9296657581a114b13de67bc81af03462baa7bccaf9032e2c527bbc6591a8607f27bac12f026200527b9cd431509205e2a68315102d1dae250876b1bf905ee12c817a9ee3024409d4f6f89c2138c47a4f6d8c2218742cf4f6b8b6a16cc2494f698a663d9e69487489ecb15cc371811909993d8e2aa8f370d2e3d527b0c7430c1614b27afc113022e00527aec4cf09a6116c2844f5b88b613bc24a4f598392080a7abc5311e353d5630d860f0b3d3d4e34f86b10b3d3d462ae85371abe15ea7a7c59b0b261af27a6c3e907c2174c1c54537865614da3fcc7f90af53d2e2f6837b07bd3d2605081449e8f148c28e84cc9e8b05347a1cd670af53d066658be9072a336279fc38f074e2f2279ec3a7074a2fc279dcccd17ba0ecc6694f398a9e1a9479bc31b0e95366e6cd852c9e6b0d0c515c6db040b15c43ae4201840a0b84100481f8a623ba440f4a218ca23cc250dca2b14420ab450d4a2b85660a945154f338ada3cc61a1875e9e5f14cc400414f8ad20cc4367814e9e5b))) (q (ReplayFast.packedGroup 6 0xe424788328ecb15dc0b54527868619443ad45218db23872209c3450aea02bc3ae864d1c39101e1a289b084ff101c209852c84fb09fc166827c8a330354340449180721242239c3d51cfd11ae23581bb03423042235cba903462eaa1e0c6050bb2195a1acc5b31bf10bb6004838685b700d41f2413587f22352071c05d1b9d028e31780a30c61025643280e710b902362d1835a80fb356c3a44045881a360a00dc08d026a0d6403e8131008a0194046813500fa16dc0988045001205f40e780e302fe096412b835900ba00fc0dd8ac3152a2aa400d807916ba16dc16d8519084a10745c58b710c0a19bc3a5862f07ee103404a8b530f12385a03ec1bb00f904d60928a8081c706ec5b4408d8b560bb42e8808d0c0a19b470f8e70811b0494540808d01c606dc59b40e3824a11cc0988a81011a01140718065026a017421281b71545023617685ab08e604c4022800902fe0494540852105c6023431987211aba11ac3b2867307821d7c15c86f706fa1dfa176c2ed024a11cc0988a81008a0184031805b01c602347d442ed824a2a0417685d50ed10bb62398131008a002474485ab02fe049454082e90a4e1e4c3e1808d04b21a242cf86130bf60aec3b482ed05c60174101818e8f8716ac2398131008a00240bf812515020bb417182e90a4e0a6c3e180e300ba063c10186050b3e1a6c34447c385c614842d582db0256146409685fb0ce6162c7c4479388e604c402280091d1216ac0bf812515020b8c174879305361da42d582ed05c60ba4293805d031e080c3028e711b8a1c9434447938b560ba429382590e561a2478a85fa826300cc0984473824a2a040d68afe88d70bb41718e511dfe3842098c5b703b605f2092c12500aa398c02241258fc604c43ea8de900e604ac097802b01f603f409285190a4e0f6c1ea83c909261e4c3568e710a420bb417181ff0a4e132c09680c508d504c63f18de9026111ae60581ab032e2c0a098c473024a1f0c23583d507921f4c098812f00ae00523e9c849033e1f4a235c12508e61f0c29082e305d2149c696806f052e014c02c84cb1092067c5888b0b09462a842d582ed05b60b8c174812d03fa06ac575817f04ca1a2c46c8895117609cc0f6821108d6243a424c19f159d1f0e3e18d2d10922c0a3e1cb2f15762b4c29085190a4e0f541e48495164a132c3e18b2890932b4c0268b2f15761484293806f00a6016455184cb1652128c2e6884901921f9c5968a8f072e394a424cb2f157614642938495164a11bc1c88a2e8fc71f8c0928b330faa067c58a47e3824a1f540dc81a316051f5602b87d4824b04943ea805300ae016402a8acf153a2b5c0d18add011a109457047d59c520112319c7211c5904960928473801200a4022412588e61f54092806b00a6015c02c8f791bd20414290852709961f8c3e981971815049623987d5024a16d408285210a4e014c02b80591ef63de40468d5d09a6302c0cb8b0f0c662a82239c7d50b6e11cc0be44eb8bae1962239c1db008a014c17182ed00ae07f4239808d1f02218a239c04500a6016402b847309d51f5606481050a421464293807300d60f641ed83c300ae132c3f184950fa6068c5a48ac316ba1f0c5bc47d38a4e146424a8521020a132c5888b0b160e2adc3e1c4a308de271a3cbc70b0ed51e4e097812b04be03ea3c7c56902991e062f48d45106d1dfe0d08b0f08362c2a3b4c1a116411d960d08b188c67107c20e8b608b1f019474b452b85420b1a239c4731616068c5ae44eb9552068c550447388e610745b844738346107458743c1825604b40b24359834206ec58a40e3834206dc581408d8b9e3eca003c00701d501ee2d585fc808b011403d808d019316d401783cf1f2d023602283c1005600b404680c900f604ac09681b9035e038c7bc8aef156a384457e83591f162bdc0b387070aee13aa1accf7901c606bc1ac83a90bc23acc57b43c180d601121acc1af01c60e4c579408d808a04940648b49011a011403d866f05da04bc16d85190a4e04c47c5849d16f21254561846f120e085c00a88a5005a0772046c0c9008a02346a182ed05c6080c0648b8b1efe3a5c554842516b902360978131011a3de2064c07b008a0bb416d852105c616ac33983db0bfa173c2ea85d11eea07fc3b0802d1efe07747c082ed05c607fc06489fb13f218f457d81971631032610b88bc80f72dd4239866901920114092807b0bb6064c1e08359025e04ac098812d002a00b4295858f07f220dc3f487d31cd210fa2c7c02d01c514ae1d280e288e703242958519008a049420b807b0bb6064c1e0835905da04bc16d813116920fe400a802d03ba2be40e8895c8783176c302852105c60f021acc0c900f6176c302852105c6064c1ac8a95078319b47928e7086b301140978131011a06bc544407b87820114097813100f62dc400a802d013306bc63c407b808a026402280c9078201ec2958519024a105c17682db03ba11cc7c780e3969206bc578407b81320d64290852700f6038c2f0847303a22be40dc8aef1c8e38441c58387078e1332239ca89035e2a5203dc07b03a2106c57d43c181920bb41718131025a17547c3819086b32a4c0e88c788193350c06440e38a56148428c85271522074442440c985da032417181fd01c63e0410e8359035e2aa40f38b1486b32bac0f38a9e843b) (q (ReplayFast.packedGroup 6 0x15a4198814a8f1f0cc43c74ff186ce03e46b04fef9fb600b41304fed9bd636ca7f5c51b02b52c0e2eb8b0300293fa620e8c1c9fcf072404e88529fcb18ec05882009fc716742cc86f89fc313bc22d8ddb86be358208ac1151bb53f7e2d986309fbb03cc0bb826680b706146ed805b04011d862b887609f870c4c55d80f71f85038e10180e303fd3f6e1308fc102f93f662db86309faf1b3c3aa4a99844a1aac34d8a989c0b1d0c7024fd5866a3ea27e9c45b09de3f462a5835f09253dde2cc863084eb344c7bb873b065204a468b8d130f1e09d405887d1037e080a088c115022200527e7c19300c207f213ac32b0ad227e413a814a95f31d0457c4fcd806200cc1334193840607f42ed81929d630c5478c4aad8a962ab2042c0851d613e2e2aa8f8b0c0a02ba3b1c68d0ec52eae2a9831317553f2e24e8e290289180e33e86030d6d3f2622d849b092e13bc3f34fc788c614b2705c33d1c153f163568b609f7f1ab42a78fbe9f873f0475c82609b0b15a41988d171a2636127e0c2610b760992551c22515453efe07b8d1a9f7b098c2db8b289f770c1476d4fb990b21d527dbc34d066e059a68dc4f11a353ed6029806a9f6715cc0ad4faf8bee1cda3f0c7e10f713eb61848f809f530c241a64fa78ae604640ad4fa58bba1bd27d0c5df0de93e6e292851709293bfe2e78efe9f2f349c1a44f938d96007e22a8563003d3e466ec816c9c8f070c7238f8f80a6015c0fe4f8b9d8202bc2eb81029e230c441238f109f130dc475a803503b93e1e19a834c9c230c440b98e109d070c440b98e829f030ce41a64f7f8baa17ea7bdc00f03193de60db81bb0342320a7bbc63b1e553dce18388249ee317ac39a4f6988c21b5434d8b2c9b130cc42b48d891e553d5e1ed80729e932fc40d78bb69e6f0e4c5ef4e2d866238b2792cbc503462fc2723c3111c8d3c56289814495af015456b4b0f860e2c3a3bcc08b0ef1356e18385411ab53c460ea82f29e13211468989b09dff17443b04def9bde2f1254fc54f153d06f65a08b95037a2a0a777c2f30a520222775c5df00ba0642771c5d10de93b7e233852c9da7158c19889b1020e3622765c32f1df13ace12682f29d4b32145e281b118dd1de63bc877e9cab014c72a4e9b80aa048274bc7cf04f93a0e01481dc9c8f391c0354e2d838607f469c80b10c7638b43c74e7f80aa399c00681209cf7080c0fe85db1ca7015c0c94e479c523e6a717c02b04cd38b668a8f2a9c3f1b747604e1d88da328a70bcdeb1ccd34761a08d1c9c23027c0ee4e0b8dc6046414d4abb8a9e2aea701c009031937e67278d57031a01842674def976e06745f84db7844a350c68f87411b6d2c3e41287b901c22c3a59bc575068a2cda6f4c2fb0e8d1bbe37787609bb31a9c5294dc38d8627e26dbc2251a3e0cec3a18a989693175c37e4413815e19242094b3796922cdc55f4dab8aca3b7a6cdc6ab0e6d365e6a784ce9b1334540a54d8593f23b2c0a54d7783860d0c32885271616177c69c4d11864a34426b7cf2b1aee1e3a6adc74910a21dfa6a2c743038e0bca6a1c31102ea1aac1314d11908a213c638c8a5154901be029806e962b029458a4c11825e089c68e4ba98a820c1c5d48138965f02f45974bab81e63d225d4c8510f712e6e24b8b978d161d1a0a1c143014a366a5c5c06103212da635b8264964b03b4079801496330cfc11285f7164a378c36e8b190c92371414c4b658d6e099a5b0c3131bb12d4e18882e7049a07725a6c0f702d92d266eb8d6f00ba101a5a1c5931c5d2cde73d8d6f00c2056a569c36115a52cce17382d904c52cbe05d8014965b08a43444b2984c6099401b817c964b08a434d8d989643089c00a4b198d561cba58ac55302892c460988268961f1a2c1344ab58dda2ad2585c1ff15fa080a583c3ef07e20732581c1c9040d029e01980a695ff01747084afd80ba064a57dc5f70ce92be611482f295ef165c2c986f895e70bcc0e3859e95e3399c1504aef9cce101a575c03506e12b86009812095bb10442264ad780a6101a569c3e907be01641c54acf80ae0632563c08503992b0e12382f2957f15d41a28760957703dc0a24ab78caa167a55ac6e70b3d2aa618f8d28954b1dec1a44aa3867a0bca550c1070ac6052a54fc31101ee02940a24a9d89fa03dc1af84989533167c370818705311b8636b86e10b3d121611284848c97192c327859e952b1cec6cb4a1f8a9e287a549c2fb1ed1280e3568a0295230cbc78448498a9e2122547c4311ead2a2e2d78f92951315a47714a85804a37ba417c4e5105d29361818a4c93f315a44fc49b1865626c23bfc3070efd05ee2dd817a94f314e47884a658756380a530c0251b6d297601c8daa82f300cc0bc429f809e0a7a28cc24f0a3112462dc849094b300ec7414a538aaa3cda1c4c0650711293e7868d5f1a21293629f8f709497360c3f381dc943f04c42db817f01eb03d40a24a03844a03dc7bb49fb83da3caa4fcc3310ea127a618385410f3e346409c8eef0f7126c62b08ed2921f1b5c3708f6c91b315b419f875c91771514222858a914b15a468b8d13029609cc3a848958aba15ea424c0f70fc71ab424b47d58ab214d42bd44ab8ca202ba00fc4ab0295001e03c801f000d1f4e2bd87c39abe1d423c9cda30af901fe0ff820300fe3baa3c4c2fb1db51dfe2a0813a891f) (ReplayFast.packedGroup 6 0x29943f58785003a39740d08c8500d2010c14a8c4486af39743908719197a328c2d2871f196a38742e890c319623a545fd83f906ae1f943f68af5218e32ac02c8e34a18f106c65d8dcb190a431673c8fe89b9717346e54af5893e2bd465584a3188a0a5402a8c85032e244c6394e958e4204c463981971d2a3212861c5ab0ba20f6c33985fc983b109460e4e5d8e42328c38f8cb50ba20e3472e50c1999a0e4466e4027804e05c270ece1d19793dbe2ae8f6f1e2539761c883ab17a2397465550bf8abe15f46af89f8a17b148c28a8492a17715ac778508f8aba423a85cc54b092506c665a8c7d03622fba85bc30b1f0142d62a085791a961ee2721cf6b0c5e1d0c7214e079ee6381c0a550b38aba0bec192857d1032206c4118d131a321dec789874706921b0c34582a30e6542c617d88950fa6206c4118d190ef637a43828348a15f20ec6f450ad86861d6a855c53510b942a62e98382a14f36ac6af857ea14b156426f857a900729e434a8802a1470bfc09c4f8580ba3e12850c32f0fa52c6615d8b18953b1ab454e4dab865e36aa501c313140501f6299807ca13f0c4c5928b2104d1282e1958a0a9f2f0be47cb422f825e08ba77ec55d1dfa15ea84ecbd7074a2fb24e5c4e513951976131865d04c1426e182874686070c0c09d50999a223c7a7cbcf97027527de2ae855f0ab227da84bc5b906e142562ae855f113921464288f1ea127206c2be50918bc2167a843c497092a1ad401a836c95d7278427289b8882b1054575507fa0fe21aa270c4e110d532360da819b191941e68428bd7210e2fb25dfd07917da068c5df506da0da126a7b7cf6f10b1423e3e1857c9dfb3bf440c508d8aba3c4a840c197035a2ef283ec325152941ae7e68dd0a0d30b9c1128b0a95770c4c55d5065a0d221aa6fac45f1be923d6114906491a7234c835907d2101234e47a88f91ea2234a845c3ad19912a8e0968aa2a1130be409d5085a10a333c1ca8cdea10f0e4c5f0508587420eb466150838b6e18da270c4e110dd4206481843911f11bee7e686faa0ff13744384cb38a6214bc47d4bcd979a06dc0dc8bec979b2f340dd8cb2a0fb10e483dcf5111a941ae83588f4a0f306840dd8c92a0ef16bc1b750759346135c4d25073939a135c4ea50719a961d1a4f6c5350a6214bc4f64f799ea222023e9c55d0fa52ee67bc9071034606e45dc50719ef22f040cf8bce9dbf089c17582291dbd41be1898b21164a09926ebcdd7099141b66c18266a0d710e447f506989ca21da833c225067e0a5a6fac2271be93e562db8ec69e87164c7ca41498abe3d0c0a450658d421172831c5330a62240271eca59092a097c24944839c7a21da23dc48308f52bce1888af293e314cc29a852f13e1418666b8ced07422f9a82fc5b506d12bae2da8aea93cb0be417b82fb13c9417616a8260a0b7016474650598abe3d0c0a54e7d89c624b2561ce7d09be138c4e3425184a22b0a735c73f044a39aa06fc15101bd39f673e89d2a0af0b9c16c8268914315dc0b6489f913e22827b7c7d90af923c67b7890909ca23c2450c8a1116541562cd85930d6d414e4a684e3128d41462af83231acf15f46b3814c84f30c9c13c504f9346138c4d4504d92ca137c4b04f458abe0c8c7a2482f905e274c26e89b496d3099433e8fc116d1412e3ec857e913f083c10a889e9ffb21dc156886695c3003c57048a18412228234cc6991ff93b0e0968ec302b541262a6869d0e95090e345824285030bcc14081fca08f16ec35c4ec385220bca115c01304563b0a7c5c31b1f150a461489046a01f002c80740c1801600240604f31965e13aa153c5711e6109ee19482a7043e09ea823c0d9208b1a141185043843e0ca413d4b15862e2c52084c1090f76060a07ac54f062e027c07a50418616406281fc1451d6e077281ec19d17d13f5e1958fd6a07715cc6f850078676401a81cc49d005600440805037861e40623d0c21f0f4140d618786a4a06700dc0ee503185f61d22817c6d508c21322816c6d50dbe3c5a815c5dd1b7140a61808746a04f00cc0a2424381c2090a80cc3332031210e05888429f630c647d8502586320bca811c5b70c5d1e8617f87a12005408604383f4a03f004c00880c2a02f1b6c80b46878d0e118c1184d31866a34c22b1c5630ea508be3a0822f05e535be68b8d131add403617a90149faf15847eb4825904a1ee4070900c90b7400c4288a788ac70c1c42a885b0ac62a9280ec33720370b141a65019857a0d32352c54d0d491e8607387a0a02f13c46f85015864a0acc1a44ef98fb6344c77c4843820a1b0c31d8842a02719f437a46ef867e1bba632c5510e9618543138c64a023174c2cf500f8012030a7d3c33d1f4d40363458d1a8ac70c1c2b1408583ee0212805c5b102fd4026116869908b9401e68b8d131b0a0b9c6b74d3183863c1442a87ab1add34ae6958d311df116b62d685fb0b361ae2802cddb0a4636a2354c6a90e6d400e17f853b01ce04e2800c31f06913c1618385411a321d226b7c3311add2a861948aa09d0b00ec74245638f3e3464412823f847e1ee213dc1070ac609ec782814a8f431e841214fff801a00440354ffd8d52167a7fdc0330062098277dc3251df52ade3298ab69ff3373c02f805307c53fde132803704c53fd62eb82008157003c00480aa914b0cac452879c9fe7)))) (q (q (ReplayFast.packedGroup 6 0x2b52087c4a31482139c51f810f0a6642fa0d3c29f14de069c560442188421f1a0d3ca6f053e11cc5a081a7037a29fc59145a583722cea14fc29f174a2e2423987231466295458b8e93034229da23acb4b0b4a28cc58b80510b9a145c39e873f0a4a038423a8a6109361f9432d87ed136a372c2eb849f171a1bdc13681830c8e19145228763148d29563918a6514671d0439f85df051a1bd2512c04f097126d63a0873f0de61bd424f828d1b962c5a415ca8303522c8a3f4c02d04ae3ffc080429f88e60dcc519866115660a7c3f48b7b15360f923f4c29f156628cc33085cb08e600fc4da83d916aa1fa453b8a7d0b461c042f4882d1aa2383c52a85b716ad1fa623981bb17290a7e5598a3314e62d544da866108e600fc14f8a6714de1fa42348e61105606ec53e482b88d2168c33085cb0e0211d42f4882b0fda29547cf849f1d511fa64da803f0a2e14942db8b57093626ba14fcb950a3e00fc361852506e6134c2e585a30fd217a4416882b1aa21fb414f8a570b1231d45124a5780e6295a539ca330cc211cc5bd8ab3153606ec5394ab388e62acc5bd8ac183722cc2559ca6f16aa28cc23985a30cc2172c01f8b410e12069c2f4882b0fda0a7c0de8a6714fe2b4254dc02d168e168c2e5803f0a2e149403a849316fe1c042f4882d105635443f68e0f053e2b047578ada94cf00b41ec8db2946728cc2398b95173e1e2e3c58b548fd31b0c52889b518891e2e2d1803f0e861cf409885b70c5e3f6454d83f7039e008c1ad87e90f163e345598e7914cb068c5914a3394de19942398a670b2629bc5c4803f168a2dbc4da8a6514660f640de4b6f8b9611cc01f8a51130228cc2f483d9105a2dbc0de4b4588e6299c2c98a6f0b961b0c01f86ff168a260439785e9105a2dbe6a88b5717462d547078acc96af00dc7514b458dfe299c2c98a6f0b9600fc3a1873d1d6e2d5456685a3004a17a44168d5106b60fdc3174a7f805a0f646964a6f88e62e52533c7430e822fea532c6c3188929465ca8701174528d62368a3c8f7b1d0439e8eb71f361ada239c7bd08e617540d08b22945b19043238a348f7b3d5c541403f871a1ef401f8d8314a120e62e78eba807f1ef401f838d10723ab470e4a0f8a52145c098841690731ef401f8e1d1072283c3de803f071a37fc0228a6514d62d5c1d88b5a9073283c1c688390c0204c45164a6594ca29bc1cb8a7294cb0e6c1cf8b6e94a300fc70e4a2d8a52145c3128a590ce6105a41cca0f0f7a00fc28b8525145a3a1441c8d1a945b0b7428b82eb0a4a1ab424b872b04c9283e50787bd007e299453b8b5f073e0e6c71a8a1d16e5283e01f87bd141e28b4535839d072629cc50e8a66945b00fc3de8a0f075a0e841da8b44941f370453783a116ad1ef61c68072807f0e3401f905b0f7900fe01f8d7f03762d2c506cd7f0b7a3a547cc47bd807e299c2de86cd9d2a297c6bf81a314ed00fe3a182ef0a521d04178851f05ca145c39f82eb145a168c1d685b71d2a40ac2cf85bf0bb23a3401f806300be01641c08a570542081c5288a5f14fe29ec13b81ef141a283c0c186430d9a1ef2746ca2d075a16dc74a838d1d1a3c660d18a5e945b35fc5168a77071a416a6bfc5b1142528b61d583a7071a2dcc5bd8f191afe28b46a78f9983422c5a516ca2d05ca0bac6b682a09e330e346bf8b3505ca0bac78c8f83834a2c5a78ccd4f1f060e225a2cb5b143a2d12752c5b71d2b1d0c3a090909d0f14cc8594e61806e3aba516c7410e7e1c8c5164e5d8e821cfc7d24e0f87262982516c5dd09761bca512c5a3075a383a50ec03b1f3126d63a0873d04b21ca4823499f936a263c156899e9437286c5128a1d055228b2239c5b108e5284e3a1874120212846509863d142138d65bd83a114e538765b58b55072a2a0a68dcd1b14e62d6c1ca8b469a37346c533839f1689346e1c883ab14d531d62348500988b2d043848ba4986f1c1c3898b3c983b2cac0288b0497f716dc2cf4b3f8e861d042de859e94cb2d7c5a5839514ed26062d185a1169d1fae187874a8f0b015c7464783857e3e1a03ec43d00f91b4625085cb0da11df62a58c7509351c7e2b4832f0d5e191c3d88fb88e330c9429990b08c7f18fc54a45c7860a01f2274c3150a8e3c62262c2ad2001120619c875c88e71d043a1859e86af0e34225424184820d5c671839b19e10d5e1cf83b119b909065f78beb072e2f9211ecea5034a06645db417182e2337466383a319c505c60b88cd1071e33c20b8c373072e4302034c021047a05c200cc5ab0e42174438f8cb506ae00641c685fd00d209045e8847319560e5c6588671197601bc60e4241873e32ac750878480d332d4004802f17a20ec41cf8cb11afa32aa00cc72106ae00645e8804387aa01ca00cc7210fd63114021848117f60064034871f0e4232d43f58c45048232ac25183570e3232f42d586ff0efa1e0c3f68d491b9639242748c850b8e299465d83cd218a32c2240c721048232ac1ab8e6119623fa43908357167e2d042e881a1190a017474381ad18e509061ab85ab07761c64390824106de174474c898109022cfc5a0827f098a0e0a57ac6d50b3d2606120836f0a96346c1c14241997a00e401d8267186e31cc120898094cb11a4238836f007230da3f5c721052a1e160d08c8486af1c84651871f196a1c6465e835717a2) (q (ReplayFast.packedGroup 6 0xeb479b428590a229320dec3090f0506e61928348834b1a2c0708ba8833f022c6ad40c9850a395a038c6050c12080a037c0571c71011e18285330e91011624a8f03092d000e2a387ea800301bc5bb8003008a000c0dc8e8504b22d0400183cd00020f0c0384001853e00042f280031d0a06e412c81bc807f1b7c26440018006032402380031d0a06e412c8b3f0b7a000401f8d7f1d2a3e0c53b403f94d606945af400180060b94023807100063a140dc8eb7167e08cc01f8469033e0f345628a7700022e442ef8f82808f01c40018e850372096459f803f053e298c0238b351afe17442ea83cd034a2cf460e8ead08d21daa14fc0c90005011e0018e85037209642de8a63008e2cac74a81a91609011e0dc80031d0a09645318071007e011c14f8b3d0ed611a4172429f8372000c7428259053e2cfa1e1c713172901c60388b8886bb27ac5188a39146e157485a41b9800601c40dc85bd16ae145c292849705cb103475a429f8bbe068c58241b98006067c1e683cf0379067e022800280e301bc5bb8a1d000501be00183c300de0f4c039406f833e000c59f807100de177c14f407586f61322037c07500de000c742819f0bca01c46c58b3f0a3e14945608c37053e178426489d2821f0c1c6948ef280eb01c40cf8003167e01d40878071033e000c2de82e4821f2e2424f81b9021d0b961728e95053d01d62ed829e80e301bc1e180030b7a145c292807500e106e61e18003023b0ef4603410f893e0f0c20d841f16ce2a9c252811d15b101be28f80030b7a0f0c2688dbd0a4a2cfc08785df099229640cf8eb50e861d046e286250cd200ec1ae8a3b00de2df40dc8b3900ea2d5c5cc8471159101be1e1841b00dd0d76172841b16b62d9c2528e6715b10b965b18b9d09422df2087c003033e043c2de83c309a2068c2368b0c821f000c2de83c31b7a067c08781a31625043e00185bd033e043c172835d16ae0a7a087c51f000616f41e184d11b7a149459f85d709923ad40cf810f14b10b961e1819f08e20b9403a829e86bb068c55c42e583462c72087c6250cd228ec0d1810f1619067e1e18003167e16f452c851f0a2e1494103847307aa0f4c5af8b7b033e01d45ab8b8f092e2b1475a84710c4a0d7417285d717221324250890485cb2c5c17782e503fe2e3433381e914310d765af87430e820d720cfc3c3000611cc1ea820716be16f43a18741166a067c58b835d9b8a0d72239c0730787000c1e1847308ea28340018b3f16be17540d08b0c88eb06ec239c003078616f43668a6a87871d0c00187410b7a0f0c6e284728787000c59f882b078611d42e78f9888eb068423643c394ee173c1e1446d88362c6a037c00300de0ef401d841f0b1901be82d806e8787106c53d41d789961bda038cb57092d000e2738d7f00060f0c2168a0f0e8206ec0d08b1708da11d40eb4003800601c46bf8b6a80e3000c0388a6b00062d7c24981a3161916367da8aa68927015c48940718b1a01c42db8e951e3101c603887430e8216dc74a859f0bb2068c58d41a78bb2167a038c0710b6e3a540d18b0880e300fc2e083c30cc6168c03881a70bd220b46a88837026216dc74a81a31519069e1e1842d141e1d0437f81a70b4a1c343838ba108da124c0eb45a58e8614a4178851f0a2e2dfc2db870120562e02038c059005a01c22c6c3c3085a283c3a182ef0e820b945a581310b6e2a5c74a859f07f22c5c2ec8b8d03fe07a44b84071878e01c2103c02d00b201aa0d2cb2b0baa0694586406f805a18ec01f82ef05ca1e140378b0d154e081c0f788b487870f0c5bb44e780062daa1e1c00316d635fc27385b71d2a2c5c0d083c314ed139e75281a30376297c1e1c3c320b5124e2ee8f1688eb178478b41d78e861cf4841400380061d0c3a0847308ea16c40eb4475972a11d43c5847288eb11cc23a8131152e10745438e79034606ec52f8053122511d65aa8661007e11d45ca85c30b461e0223ac5b708e6124c59181a11646068c53b86ff007e068c0cf8b3500ea2d5c5c78a51158a11d45c844938e823e72239c41b173d11b63a1873d20450d7620d8b8c8007000c5bb41d78b9e167a001c47300062e520d3c5bb0f79000e00181bb1505000e0018075168200fc23981a7005a000c75b85bb09aa1ef40dc86ff16962b142378e6715be128c740858d06b9000625080010f2d000e0d384d508e6145c292849300062d2c5c7846d03ae2b7a236c46d09aa0dcc28f8525020a128c26589c68007069c26a85250a2e124c016803f0b8626040018b4f09ce39247338ae289cf00fc3f78d51150a2b2c3f485a48007000c532429f834606e4582410f89422c7a001c1a70e1a170c26a85250a2e124c239803f0006043c72487f10ffa0a7c236847116a22af433c86d104da09cc7298b270b262d5a14fc4a30a3e0dcc26a852509921cb451e410f8a3e0dcc0d384d50a4a145c249800309921c340168473021e399c57284a10e5a1cf45248a3d0d2a11b42388a2304ae2af2087c1a709aa149428b849300061c3423987330372147c1b984d50a4a132459e8b27094228d2001c5c3034e00fc72c82950006392414f40038bbe394c136852506e6147c0d384d5052a132c72c86c30e1a10b401f873d0e7e1fbc3f88d510f363524273804f0c8a11b46fb8003021d19160dc8b2689cf0a5472c829f8372) (ReplayFast.packedGroup 6 0xa7e1d2829e80d3169c0344a7b8a862b62401c4ed100529ce2b98a7a947b0c2c7c345a9801a29ca205c3331479009e2d480268107102c041417f8b6205fa576c00115d9296e0008a5a96030004580428186760a02581c5df1605050e0958142845704bc1154b3b862e40fa54cc33b15310ba61748ede96730b7c8344b3580023c42598c2bb1b6d09460008250963b15c458e4b2b8ae22c9e187833915052c7e116868895072a0c6ce4b1d8e9e1d72423c33914551e5e3cb857a8a7714ec40c41e7908e30b40f38c9896371cf48124b17908e2a52589c34305e527ee4fd878e961b14fc7cb4b09832e06bc64b4b0586760a8257dc66f04012b962b688ba95530a9417d8aa90e8d2b8e6a590a495bf14cc6f447e18fc20d2226dc10709b52b6e3c78fe51e55284e2718a1295b315ac276858a95a314cc2bd47d1897e141a386c5550e19078e68987d103c61d4a0a7c647016e053a423c1ed03d230520e0c1c1108d19e6568867895ab319c0d18c7a95a306b40cb8bc2888f111c57d4acd8a8613ec2c54acb8882162a564c4470b152b162b89016958315b4510448d956a123255ec6eb14dd2ae604d809f00292ace2198eec954f174c7224aa5886a10dc4794a9b886e21d24ecc577086e27644df4a978a662a52548c2031f3a07f2546c3c317a52a2e2cf810d0b9e0f7a543cb2f04052a1600780090151136e26d8f92950709bc3ae4a7f84a60b1253ec559142529ee2318113099929ce009801120dd1d3e37586e50b3d106639d841908361f1442a874e8ee71574297877314f1295e0e181fd14ae0772522c56d0901196e17c865b148920963cf8d19104929be2b8875894d71e7c68c8f731a4a1d1a524c3150e9514ee68b86ae88ef15b42a3875d04de1d7a0ecc691056642ba073c53b01ce11da0eac1d503b20bca519c74b0a2214843ae46338c661c8457b4a2f9f621e6631486170b3d09be2eb8da084471b7446c41a780be0e12086c605034d0346068826f04461e640864a2d89fe17dc3964a138a5e15ea003cf73000e1dfa508c3630142105a409c2eb0e7a0b7400082610d7d200e2b588128de71be473586f28107181c04183f48fe30e1c2cc83f48fdb15c436d87588fcb1f94613841d19c11f9620d841f184105fe016817e8f37122473a42cb8a6615743e9857b059641c23a1c5330aba271a018c0311d4d14e629c880288df00bc1b541d7854a4002037c51f0e7e149472e81d680a31754729404f945a284200cc001160229bc5098b6b14e62e540378acd009e2d542d4874317120e4454287e50fda006459180511b9637f424f8a7d14fe2e9200cca6f14262dac5398b950e862e240378acd00022c040278b550b520e4454287e50fda0064541846f0a4a145c24a8e0114f639645748a49145d006615180011602066c70d8b23174a0064519474394e62e54537872b009e01bc50980011602145c29281971646175453d8ded09361412027ca73172a29bc0008b01009e2a2c2ea8a86809f284c5b58a73172a29bc2d78d5d174a172c0378acd00022c043a1874117121284535804f0fe2167c3cd85d51646066c0288a83005e36cc57482771c4d29ae5c48a1316d600045808a6b150f065c5914a7f8e821cfc2e886f294fb1c843958ba509422e2253dc51f0a4a380426984cb0e4628ca027cdcb06f22c8c0278e0115d129ce00081af1601284e0008b0114262e540ce8a72942716ac5094a77805e36ca539cd6d164529be5a0800103562c02535c7430e820e741c88b9516aa17542d7859e94cf16ac2cf4a65805636ca037c001160206b40cb8a8300de2c8a2dcc145092a125c01a85b908120db2531c01b1a3d1d8619c87608eaf1d5c3794a6185ce0b641304a5f8ba201ea4d3d075134d295e2db8f9c8af336ac68a86ae8ac31b1c78944218ac21cec22a852f0af2206468988070ea21d3c25482cf0841295629a88951b462912524c4a71749291e2b68758948b0be40dc4a41867e1d7a51fc5e71a05288e1998a22947b0ae46c34a3b8aba2a4231fc32f0c7d28e619a8d38946f138c7a84a359bde24140dd8c809463139c29b4a2385723a7250ec68f2135209e41381ab035e065c6414a198bee1cd2507c537141b357c791475b86721d6a392c72507c527ae1ca8cdc938f1dcc3a449b587320ecc5e94981a10231e2482c1ad032e06bc5e0485180020772416c10102891c1e1848706905732040d18c6e8e1f18ec83e470997ba20ac5f247058e121c3c684870519711c3e380870f197d1c2665e8d0d0e12341a415c39317e1207e79e8f3a8b1b0c242c64805889a33c23fec3290fd3041c00f47bd87422f52389c3430e251e5e6d183488f1710c42be4785868a28aa3c1c309057e3e023c0c8191a2e2a823b5c2b91f591d8e6598f5088ef400c4028476859b0acc34882fb100234f442782cd15491c4e32882028d9b0c94366470d86360512383c2b91ced1b462a88eb08d9b0bd477c90148cf331b40d08bb48cc7153424a465b9a4e04e2322c22505720ccc14b46098862207a2e0c3250fa516ee591819b1505169640d8d1914f1163615f834c89cf357c2bc44d1816e30b2249c493084a106c6074493991e107460944758ada162a239c1af032e324a238c3351b7d11b6825884c879f42141cf83b5075633121e6c5710a590f0e1c8839d17b10b961d48be2853f))) (q (q (ReplayFast.packedGroup 6 0x17746d9c62b0b3d368e0e18b15062e062a6d0c52308c620346c3841694bb1d6c71c83871af6164c52e8625089e08f40274d278eb6407c6934d8d8c56186457a84cd08c2362e35f8d7e9b0f18942274d7f85821cc2165c691059535d622d869915ea35ae1b290b89abf045c0a88f5f1b9a214a6adc54f08b604ac02f80c3010e14b43a0801909de0dec78b8e429a93027c7af4d4183860c5c095818b03ba05140ea85131a7a1b8c8224d3d89a6133427b8d2d9ada3af469c4d2589a634942654d2980561c32693cd6b0201349626a8d218d86170268ec01308c63b3268dc00b02021c320ebc2f503ad31be31486bc96ab278427189ce93eb14bc29889f4941f0abc13c47619e02393c3b048d791fe10f448a48c99212243448588c916de235a506c919141e237a462c8cb141e231246acdcd05e522062188a0d1b55139e2ae8cb311ae237445888db11aa138c51d843d09cd21fe5aa8c6e90af221443f888111121b2429b818110ad34560648c730c9607fa686ca531ec61c9c32786749a072ad4293475b8022002408045218a4219343ad4ce18a6e265265fc12b0386062c06a8b1a9933070c59d4c938aaa1fac0e18555167507160958b2516a6071458d4b05830e2c1206cc0d903f9323e29386d90da63d52642c6190b3d320e29090ac98f71b4c55b4b0d88be2c3263ac4071fce0442504cd35046127fe4ff8a0890af3a5c42b413b85fe04ea3b6ca851b9d16463b68590940f14cc2be8d4b1e3d27fe50386c913fd31ce3a08d8c98db07140884afd803616ac1858a3d0386375451c86130baa2bf42cf87410191319e27f8fae9823151422084ff08e92df62d58b7c950f1624668497f86be13f44bf40df83860c5c1a0812d0c3e2be4708864b04062a1c0768c11044e149406f45a997560c4c11282bb1e0e04542d48b25165e3f9a379caf90de5311619b858c986f067c417407d860201f2613cf0510351d1634587449567344c6e145678ace190405b86af1aea2aca610c55d08620fb435780b70c8e3b9a090c629156d036606c8120982714cc6094c1d9db6352c509412180c2048260ac4310c8e41f2568c4370c7a41f22e3c4370b8d1c463ed8819108a0d24568871115bd304e78f8d4b0f15303e32580e28f4b0bec76887a509892f160e1833b1c5a2be40c38f16961b03bc6ed48a58a7e0cc458688a521112f0e3d5885513f23fcc361810514452ed62ee8bb497431d3c5d04bc1908a3b525dbc30f20912ed61c584c700be101a519c6990e5e17c4804859e8d133ac418a86a70a26144430d860f1466148416f86890eb219347aa4af58dbe2bd25d2c46116591c0e3818746974715cc7af815a81431d3c58e8a6f0686176432c409d813a028400a4b9f86fa2b525cec54f08b62e723f3c45b0a9e2e7c35980f715761f9c24d4abd8c9a2af25d0c57108b60d147af8abf02b640ec26984ef1d792e7e2aa845b0d6603dc5cec4ef092d18262ad86089733118c08980ed1a812e5632687ec95c714cc5718800964f15345934b918aea2a0a20ac4150e1a00e42da8370971f1ca43a54b7f805e20ca13ec18104f92df677f85f889170e0c1c2859300120db223dc48b08f6020c3864b3f805e01b602c806c88ef0d0c23b4b23967e162a349c69301cd1de61128e0a833f0d7c3bc868b217a067c6d44b0185f63df2565c54515952b562b98ef0852f0c246e4418b827e40cc080417988e62b52040c33d044a0c4c095854f01ee2aec0ae8b2316fe227c6fa8d45013e026c00a817900ba062c0ad851f010105e619e8225113e351414b82a102f22c04040caa301021ad4350859e82f3227c11285d116022c240bc882a96470c4c11280f71576153c19e812b1c0a2c04551808103a61ad435082590b3e061c591802916fa0a840a882010b9e28d25bec5d114692c8e189854f01ee2aec112812b067a38145808aa301021a8435a859f030e2df46fa82a1165e3fd2580c74100022c041348197035e1ad45918b950baa167a5c6cb2f02b52df65be811083a72aec07b83131f86074c130408181020cf411282690066074c52c811116f6126c6fa85950a3600540e680bd02b52e06218890096ff2aec5be8111013e057444f4b7d96fa0a2c0a88abb02ba0cf404d808103fa227a5becabb044a0c4c7e18ffb01360442588c6b316212dee1128eb904d12dce5b98cd3072a339a5b9c3ad0742331a4fdcd171a2627ea3bcc54b17521ee4070884d0ef234824bfc5f708860fa2156c2ad055225fa4c3c987054a26a25b7c5331dba14da385c32505f61c6429983490e161c4476b908c96d7191c54a4a8386720c3c2a88a8296cf0afc81a80fe84ef325413b8c5696c700dc805466b9df618f421b866a96bf07540be4b5b9c321d2a5aac1ad17892d460d08bb6969f15ac1c5481f8a6613942ad84351dd220020cecce7033a322a268c64109a108f679d881f19e60eb45f5419b847a3214639819b17a12d2e2b584f511752b262a18ac8968f181433a429382e62c82147c293051e0bca0c8c015039237347458190968b16f45ab46a98b561aa25a0c53d07da143a59fc56f02c92b2627c8ac8967b0034004812082f305e40e982888ac70c942ae856295b30cec173822d15212a6615d8a9890271d0440941d580020752508c5531421136e19484da8ac315742b045a7825a34721e1c39f0785) (ReplayFast.packedGroup 6 0x4042b98b150aee12f40ad831d0682297477e4037814a03547d38079012e05d458a875b062e0dec05c80d31abe00ac01b824d000a0652126c2c1033505d643d81010aee18e446482c31c6a0c940bf81d502ea14220eac2c30c7233fc65a88cd130e23720bfc4e310ed05d626a84bb078a3bf438286251be5025e03c80d51f4e15cc58a80a5062e2a7c5d580ed1abe2e340ad8d5705c20c744298b2507020df404b8f6902ea321204bc4e1020215dc43d850918521f4c77e8c9504ee07bc4584079962a029412682cd162a025c06a8fa70ae601e4126902f1d8a05fc00c80a50aa60c5c095810109c221ec0ea80d302a6299440682f30386390a126c0d500f2025c0bf8b15014a154c18b84d509e21d6c0808e3910f607540698d5f0f3600dc0028e4283ab15cc2bb815b063a1f4c3618da109a505fe58a80a509ee0b3458a8fa70ae613dc8178ec5014a0c5c09580b901a6357c0a98e18817313dc7d385731b19025e03c80d51f4e15cc58a80a5062e2eac0768d5f171a056c170817510a61cbc592407981aa3e9c0a380a507ee04cc0e781d5058638d4126906502fe2ffc65a8c2919c601e404b8a1b1316012c3c3878d017210d4853417f803215cc58a80a5062e15dc23e8509001e0044004811709122e8c5c682e103ba18942bb8e27089e2a9402b817f077f324412fc1a319e5093658a80a5049a097c166c0f501de357c56a425f849a03547d381d51c6a2c5407080a5062e040443d88c90aba097c0698d5f101a00ac1f0842d088641f450688c5059a37ca12fc5731a4a395c267846108c63b8c6df424d81aa3e9c0ea8e35162a038426a84ef020221ec46483251dfa225431d88230ef6191c12681531ac6095e457900d117d09362b9815b1a4a0d0422988af0a7223020eac57701aa2c540528317153e2eac0768d5f16a6040443d8a9f03aa413c568862510e9075606a8b1504ae097c052857301da2eac6af815b063a3e9c3e98efd0d8618946f987051ea21794468866b11b50406299852f12150356316857702d615dc12680d502020efc24785730aee2c546c380a50aa6075436f8df11b421332247c577049a035408083bf02aa2c542788d2d1a4d0efe6c3837b09ee07560ea822f909618646ba41d582aa15cc58a83170256349c0e1862b0c323634639859e820303542bb824d02d6017c2bb8b151b0e15cc080801908fa07541c385dd2075040608081d51fa640ec3158dde83ab08bc58a410182aa2c540528553062e04ac27783bf0772349c20b81c31b4614a46b940d58aee05ac2bb8b151b0e093409581550c0600dc2478e1d020203540ea448f862e02941268577162a361c30180371cae15cc24780191c9211f272bc57315aa20b42654e4980a602f43ad8ad50912390e3128e269c6b23bc47688eb11a22dbc4634e2b8de21ba42cf4e278aee2a942278cdd17d633341ca804e8c07123c2bb8b151b0e093405285530c0638742b98da10c56186457a84d29c3b13c456a46038ae6123c00c8577162a361c126860308fa2b54117c22f1a4d11f6095850908fa2bce1f88d64891f15dc0b58577162a361c126831702560554579848f0002035417981c3203d38666a285f51b7d2bce2bb8af31b0f05440b54af3849a15dc0b580a5091e407c18b8004891f2c5424780f51b46403a301c24d00a60174295c2c90335123e08084ef15a909362bb816b0ae60554247862d0499123e58a80ed17560c5c095848e849b2c542bb816b02aa04ac295824d03a914ae58a857702d615cc0a88155014a154c095852b0c0600645798b2507e2361a579c57702d60544295805300ba28d40cd872b0e42133a301cf6902d615cc27b84cf09961b7c2928af28a572c540768bab014a0c5c70c857702d615cc0a88155153e0c5c095852b08c22be426986e90c060b1c5994e1b97ca106c5f94b5382d615cc0ad82e103b9123e02f848f1b9a2be2295c05d153e2c5405283170a5618645a986f11b652d4e54f83170c060b1c70d452b8c561adc5a9852b04c51cbe0ee825f04ae1cbc27b84cf0c322bd2397c07300ce393c0c785d50e5d123e58a80a50aa604ac02f8b2507e2189431586190b3e0dec00c844f091d38666e681dc95e73864095862b15e5386e70c82629b0f361c247c48f082d386658a80a516a538460338ecf07c50d6618b81450a2e1c3409580df171a347c0b983589c1f03cc18b812b00be0dec6e68af91e2d37f65c6817300e600f2027c0c7009e33d26fbc317025609440ee4def862e04ac6e68ded9b9607726f4c72d04b61cd26e5c0011d6505d6170817503b9370e1ec83cb007907160e2870c8f7b3d0414f87bd19810d661ac82c704cd37065a982f294170cbc50547339ed20dec39986ab0b3e071c708473382e60c5c13482e71c21146608b8f5f1b9a02221f9cf691732045c6a48119062e04ac0798b251b9a022429483f304a60bcc28c873315ea16ac39b47339c561ccc2fa8d7a9a93026c6a44b9f88b62e7c843498b933a0a944c5482d8a26118c4164dbf901a00ac1f245f58bde17d42cf4b8d86822e326dbc46109990a4618b812b0226045c0a981511ebe0a446e6809b1ddd212e22d8f6501ea15cc18b812b1be229cc08b815302a23d7c6e68d7f01360224340884a96e71fc4296470996e61c22117c1c302aa15cc18b8da308c608bc53986190996)) (q (ReplayFast.packedGroup 6 0x17643d857700ba05aa043c325103231c4411405d83b2021c00c805d006e0c5c0958573049a116c2a780f509e23d9429681550b721b0c077903b0992045c0a98dcd070e0bcc2cd8230849b21e4126808705f613843a1424d83b2157401b906311ca021c47184390afa206c68c88ed118e0c043a441d990f6021c01b805d1f7e417c2bb81d904ae1124126425783b200dc12b424da0c61384126890b120223dc1a884391991095e83184d510f2093644a8097812e206a0ecc05d010e00dc7df905f0aee239c47188e506a210e40ec41ef85761de20ecc449199907564498a791119021e43d857702d601740438fbf08b613dc01b8f6502aa1b0c42541558aba418c0aa908d10b21f640a4857c82ab157447288d106561f0c3c540878aee21ec043816a829310c4436408984e6219a043c57300ba13dc18b808701121b8c7d3833d1eca04645398e3100be2ae44168d41201d02260438869064a21e402e84f701120bec0a487dd1a322b7c3458d7e82930d2405cc2b110c9022643483250aba21e401b90630171021e43c886900ba00dc831808702920222043c87910d2017401b9063010e0526192855d01731b0c3a88855012f3464818408989ee02240a984f7011235245398573062e0fcc0a285130a2a13243998518811329cc2b9831702b6133c7a380d505c20df455c814501122c92043cb990ae613dc18b812b02aa054426780d5099a017c2928ab9028a03cc6e68df705e6093c398405d812e01742bb8037017241948318086812f15dc0b5809709de017401b90630aee3e9c09a8e350292233c48e891b11c21a44554414990ee219443c8b6f10cd04d62a78b99169a2aec6a48b9f1571025e02e8037012d03b64668cfe81ab144c74740978aee418c04b80b99f4e05aa04bc17f010f21ec2ae857b10461dec43b8f5111a21c2c46f405d80ba017c01b812b0aee025c22d854f02d615cc05c80190a5a021c3f840b98ae6017c0a880f50a9e13bc6ad8df101762e346b28b991eb637745ce40978aee05fc05c8509029200dc83180b102fe03b42bb80b90a1205442b9805d00be0c5c5cc905f157233445ff8097001603cc6fe80c2812f418c058817f01da15dc28481510032017c5978dcd089235b404b8aa319e209dc09a40b982fe035405c81498c7221ec0f78cfe817300dc83180b102fe03b40a8805d0ae6017c5cc8ab9017203cc1ac900e8173017402f803720c602c40bf80ed17322ae406a815102aa2e242b98317165e373404b8aa30d8602e42668e0f1e29035602e817f006e418c18b812b09760f1c1e280d50c7221ec0a4855d0af620644118d130ef607540e181d9032a233452887051a0e2fd406481a91935076643d863902fe2324161870512321dcc46541d5849a36ac12b40d580ba00dc83180b102fe03b402f8b991572055402e83c7077203540b980f30079035601b9063016205fc0768b9900ba12f41bd857300be0c5c0958b8d1b9a2be406a81450a2e2a8c78b80b881ab00dc83180b102fe03b45cc805d00be37ba02ec05d0aee00dc18b816b02a22b5406a81d481db42542bd88191036345c68c80ed1e8a1e3c47740ed9126223c44c87891135017602e857701da14220a4c1490b8223b447582cb118d0526477891d1236076446740ed8a9e116c00c8037025615dc0b585730a5a021c30383f480bb03b402e8577006e05240eac577196605fc31c887b03aa33fc0b58119119a133c69088ea81db017401b831701ab03b406a422f86e20f92076c57701da05260b5815115a903b604f80b10aee00dc659817f029205ac2678b99165e03b20bfc17f10dd035655d8cb30aee05ac2b981511732132c26785130d8605140798b2f012e413c5aa817f1172305447d405d816215dc01b84d509de32cc06a809f0292017409f816b09aa32cc43d855d0af6208c3bd8573045e134c2318b2f049a0c9412b86471df909362ae88e711d6239444088b2845f21ec26a86c30966025c2e08b2f18c638d20a4c1051a920524447889911361c6444e405d8aee035404d813f013e00dc2778cb309aa05ac2b9815502a22e645978015012e017436184d301a6118405c82c703b6187c5b240d5806e13bc65983170aee03540a2816b0a2614440a8887b1a4a21a20f7c8cd032b246446587731211035601b84ef01aa0c5c095857702d605046c3857303de070c0ca80050c26000468e818a832b15dc0b5857310f600dc6598317032a3494231818a83df03542778d26832b23bc47488ed118e23942ae807c82eb0ab44c340d5806e13bc65984d5062e15dc06a814502d6144c28881511732134c1ac80ed8d86025a06ac0ed01e600dc2778cb309aa0c5c095857702d6361c2b98155165e025c36184d30a4a118406a8dcd1b81035665980970d8603cc029805d01a621ec05c8f170b2617b41b885e307c618ec2168efd20fa282a069c225054102e6659809710f6139c364832b1be63bf204bc87b0b82428445940378c5a15dc01b816a80f318ac642403781aa2c5405285731f4e01e404b803701ea03bc30c8d5f171a056c16f82e110a635941c0837d017213c411740b98cbe355c16190650172315c6148c95196a33f40f78271116102e62bb84bb1c6611746d94037812e01e406a8fa702ea00dc05c8b150eb60e1c2cd85930dbe362a05cc03709c2035403c809710f6) (ReplayFast.packedGroup 6 0x19e631c88771112233458a8b630cf118660108095020205fc79286190e0e0814794888f10c62a6c40646198c7221dc46681bb1a0d03b6080817f004203b438382051e5233f4448863d111d17be2bb860100e614245df409580420c2c2bb8847012a40d431685ef089a276419b815d069a16345b385e380ba30e204ac021108e031c1859019012a39540f388bd1162230c460832b086e18f454b40958042211c06388950bc61fc430c86e5012a3da46d947f18aee11344ec84b6812b040443d855d112e10b404a857d1a961fc244bca9b096d22562bb8073154a113c25b47f190f229e443243818a620e0237acfa71ef61bd22f7c62d13b232cc3da45e386f617bc2f1463f886e18fa29dc1010f861384552857f0a761fc2449c32f116122464618211122d017e0968ad52076017c72e904511a9223e46d89171ea22452444c0ff00ba2222446cd571bad134606389d909a1212e080884a8dd715c419c86ea9117079c43148898c7221dc440c8cd187d212e0bf909510f621dc2bd8f5110be20644fd88b0905b20844ec87b481db21dc31c80ec89a31ed429888fd116e134444846eb8eba1d7c3758e0c904332cc81a90628f6b1fc43e187b50c7e308447e480d8c7e21ea3f8c897111618fc44e47c3917a222c52788c28f6b245c44e85671205178e36f85e28f37159c42f47938376068464b47319baa193c19a81c306161cc478b478d837606b4640473198e62be41624517962a029428b44638386061c39880c8814705442b9812d0c5a28f419a81c306160b1459a8af90c3218ac0ee807901460a9c5978a7308c637d4269837b0a110a0651e83350616375423885db0ede1cc47d981c31f56059c1408a7f16290a9e4108a39054e3e8232fc1c31f1e14560e185150cbd1de639e85550ef111b6324846c81f73f4c7f0825b01f51e2640c8d131a5d1e1e1b183e285071ba437882828dc71b8c2674099813233ca09ac13509a51de65ad879888db0ce458e4205818e0ce430280c709d60812141c28308d90f3639f83cc8cc7116c331477386f617442674751893a244c13346ef8ae21bba399c46104fd1bd67d38e0317451b8e23086f48c2711843748b1e87831e5469e42578616070c0de8335025a12642b988470d0e1e5469e84cb0dbe0f04585401388b617dc2b982570c250036009800d203e2e8a01fc45b0cea1ccc2ec803e88fb0c2c0968573066e11f437184cc8e8314e434cc6250891184e30986988e672d1c34cd02d0d321cb2398c74100f108be70b8deb045d1cbe36f807a8dcb3f4c30c86988dc73a7c26446879f4e1462335c1c306163bda32fc91303b9181e2cb859b0bf9180e0a88166825f04bc6b945c182ce054481d45b9a08213dc2fb830b0b721e540e1862502ba187c8168f890e5a03547fc8c988b730cd40e181931baa3e3c1be866f07cd153e1978b168a7319d45a3865e8a4b2fbc0d08c948a330cd41858dd508e2146469a8d331c0a371228cc3350386064c6ea80111411145e0ee84e716ad14567c78e2889cf16dc0ee44b7992206845f544998a4a1a1c179448f8a6614c450b447d88c21a1c236cd450b3d11761da83a917a9050634c8140887308f45f58ccd0bf2174c4f543f3816e0a421c0c43d0c7d0d661ef802f07cd0d262b88a20863b3de4442408785f6021a170c20f11850b3635585f10e6d0b2e18f832111610ace431857910bd0ab635a8d6a84ef116c26480631be109c62ee83110dea404c2ce822904d2126432f81731d320edc33a414189e21b6c39685f70281095e1bd803e849b143450941d98ba6133a0e2c55d0f2640320d2ced909c611b20a1cfd3034a3f820a0c4f108b615c436d8ac514de348c26441358632144c2308c6f0e9504864868889119e216c48e4095921a241c31f88b880ef22d447c863f11e501a60978fc680430084450405d812a21ba01bc73f03862c4a010c57702d601742bb816b0aee00dc0108069153e2aec03b813480d3116c2a780f5049900862bb802102d5019e0338e11031e164c1b84021804201760a98036804315dc0b5803700ba01a403b802081273ff443440778ae21cfc76080af0966050a010c2770aee00dc010840700ba01a42848093082a1c3403b812103b22afa090c037024215542bb844d068a1cfc0958257096e071456b821d07c5024e2bb80370042101c13b805d00d211342b8873f0256369c76080af0966095c296814101262e6416181750c7232f465888cd11ad024e37583450ae20c5c095809306b23832049c6e50e7e0ab41188d450e9d01de1388d2680d315dc226827702fe0b2a010c0370aee00840a9816a804315dc0b58037004212fc7604021859a045c08c8d49022600dc1a282b302fe1cfc18b812b0266073c17080f3164a373403b825305e6372c1278bff196a31f467f802101261ed403442e1858605d465a42cd856605fc01b8577162a113476084bf0597052467842b38aee09dc0b542ad8b26165c2ca82311b590a462af8d6684ef1e1401b4271868a0c5c65f4121862e04ac1a281c315f207640908abe84af182c81041d98dca1bac3cc417583b205d44c6424d8ae21cfc095805d015e3b047b082911a3a3cc420341d982ea2664159897c82ab156c60e4153868a184c30f8b1c80bb3b0437286eb00f100de43d803700ba21a431181530a6221b20a9cad110e9))))) (q (q (q (ReplayFast.packedGroup 6 0x14c40d2878b1032206c3e3879f1a321dfc7b988010f72023c06780eb0d1a1dc422c406f865e2daa036c55d146101862ad8a0680bf3da4355859e8027004c036404f964a1c32009c0291a510046010801306160cd41a681c30aee3eac008862d009e369c80c870708c631cc28b82811472059c30185730c4a2224699845b0506017a027c0110c4a0044010801306160cd41a681c30aee013c28b82810146059a02fc6b909a63f4c696404f9f560c2c19a834d0386211c15f84990a2e059c03786868023008400985771f560c2c19a834d038601dc1a4801120821c1c639873100be046430f8f171a2a0a0c0c382eb054100460098077069200842bb8fab06160cd41a681c30022013c30f825115f20a9c39880050c46192c3ca808b20c628e457e8d4f0cea133c21684d50afe21ec40d81950fe62a3a027c02100260c2c19a834d058a00460098077004215dc7d5830b066a070c0de84990cbe00440278d91018219ac03f81fb0cda3bd451a404f866a15cc81683c08023004c03b8021037a188c410830b069215dc7d58335069a070c6ea84710326193c0078011001201843358ba30a22147c2ab8e21150a0bcc3408fc90cde16e443d804f09c215ea03bc021002615dc7d5830b066a0d340e180770cbe11344ec8b77019212da03bc021002615dc7d5830b066a0d340e1844d13b201dc128865f024331e40d68bea80ef008400985771f5601da07dce71013102fe0d78cf280ef01dc1858335203501de1858335069a070c42382bf093214640378d91018219ac03f8d331a6a18141188b1b0c5d01be19a857304ae1c8c1e04061866a0afc24c876f1a9e134c39184ca80bf0cd443d80c110be38b40c28dcf0cd5013e40c881b1ade346409a40138026063201fc8c3016e2272009c0770042013c1858577025a0cdc0ae834d00261c1c15f800d007e13bc0a9805f017e403c2e08ad501f601bc138837d1b9a094a02fc57300420cdc0ad81050026013c185834d057e0a8c383815d02a6215c31181d5215621ec2ae8625029215f42a7881b1e0a230201fc021066e013c00987070aee0754185834d057e0574855807320ca00fc312844911a612da01fc153009d004e027857300ee116c01f84ef0026046426686e90de23c5a009c021007e01dc02784ef002615cc0ae90ab06160cdc311845b00be056c0308625111a21ec0f281490aba15f458b881b1a32048201fc02100ee0574855804f0c4615dc01f906503ce369c43d855d0af6206440d8d131a3236ac09041e78aee00840278077007e41940ae90ab0c46018443d855d03ca15ec77e881b1a32191c090403f86160cdc1a6857308b6211c278803f0e82079c3908276807f13c42f58699007d079e3a083870e4213220cad07b11fd063e43b8f5110cd048645f88c11e5e22ba02fc00d02a2403c02f407780ee008402781210e0e063c0ca86231095065602786230042013c0ae90ab06160cdc1a6857702421c1c0ea818f02fe3eac03b887b0aba15ec40d8d19032a079477e87d30c761b0c0f385ed03d20f5c1ee84b70c4a3c5c5c08745174907a631d85251caa0f6c71b87e519e1079e33a8b3500ce3a4c51a41e58656224a0cac50900e614920c7c0210b1a0cdc0c641218242063603b82b310f5048603b8021009e057407f805d031a05fc31181210c7222040ca418d8042013c1858337069a057480c81d5031a17dc2f887210e5617ac23e418d80420c2c02790190c46017403b8c3d031e06320eacf2d0de9063e26a8df9034630d20c6c05d2156048461a886303ca07a477e40ed805a03b209ac1d5113503b60158a611d05025605b88be80ef013c030802080cf32540cb8c7c80c315c46ce861f08d9013e010830b012a163c027862d00c2116c2a68b2b0e96185c34e85df00ce08140628d811051019e04a818f00c3013c31689d90aee113404a858f004232cc03b80611b4e08143da8d811dd615cc511813480c3163c6fc8f2d159e0634284800900c2019a03bc04f0c5a32cc4ec8577089a02542c78021108e18a441683370dea054472a900f1f0a3cb4718837109ee1ef403b404f812a163c010830b01da079c0c78da70666013c277834d0b1e394414584ce809f15dc3008073009d063e010858f0aee37e45678761031e13bc2ea804f954a113c0278cdd17d60e8467941e789e240646fc40ed80420c2c07681e71b4e0ccc1a680c702020ae431c8877111223340ae8d0b018a1f0c0f68c2e83cf0084076817f020202547278761031e223c82a85d503ce1c1445f863f1235079e04a80210ec23cb41a586f504221f0a076c021061640640108847012a37e4796818d09ee003c004853b066e2e8a04ac57700420c2c04a80ed0c5a11344ec86eb03ce205c12f84d1040a407212fce55201e3bd44c042059f4e13420f3c17f0bde27642bb844d0fe2324467883dd04bd03b6010830b01da0d3419c8337018e031444540ed81da0254010834b03ce031c44a82051caa222a102c4ef08b61fc46ed8fd304b63adc2d68a3483cf15c4102875e81db0084185810101da0d3419c8337018e03140f387c281db040404a817f004203b472a86190e0e081479481e7116222fc7a888c28c3303b472a809500422224162903902ba369c58a84d081db025401080ed112a04040bf87f10c320f5c25b86790e0e08147948437111d) (q (ReplayFast.packedGroup 6 0xdc2b38862806f00dc273c16110bd00de43c80371a620a260b1885c806f051c43d8163147a006c0e1833506161cfc6cf8a45006e194c32a82890d0a167c2738a850eda064a2a7c4f710d114ee06680068a4304ac18b803689ef086c43a433f8db6291a18dc9d513c63b4c4cd422b8c36188c2aa860f063604ac39f833f091a13dc11541cd9d82073437c451f93b2201228cc5332061123630780970b26123228bc6e71ea91236326848c898b072400a427d8f9e09f20e6c0af0c9212ac7608345025a1cfc342862305e6073456384c484571234326822b20923d546398c7f1a36073214cc225067e1b746f18b190576149c324864d1466140414c44639b8e099a131c3150d4e0aec1128fbc84bb0c44096833d057608947838ff704c635146a1825d0dc2118a289c7b110b23f5a27bc60f0c36340a270c34501b2101a268c6511bc635da264c6f3010b02140e684c595c2101a205c4eb0cb2176c20544bb8d0a00da24cc00d10e10a5e11280f7052e2aea247c5550fd616cc12f8f62835b06b463e4135886204d2242cd190f3e2c3a23ec65501c511c618881c310a2169a231cc6d09090a6639a829b053217ac5c542f196620bc4531446185f60c942ae87190e161c443ee8d131a321c0c84642778c7a3622006c00d10d9008610c8874801b003410a8020801b21a4006801102ba156c13b881b0f3e2184526885c88af04b47d3811903da07cc32240fd85ae382a051c2191271003642f857702d60034051857708ae03f42af846300410036006834901450fce4b28a4d126508be4b18a4d126103962308a148147028c07e887b014614c42af857d1032344c786887481471d940068577066a028c0de8459045e21ec008855f0a62003443081490afa281c40c898913360bf413a40a390f615dc006847102ce052401083310c1e186c529830f1f0e157c298857d152a423c1488819103618ec2e280b11a2e1f243f982011fe60fcc02480a302fe063a051c68b05721af433b887710de219412280e5014511c6008855f10c20524231ca0710f108be81a830f02ce3e1c2aa8f631a1a2e3c30d86730dbe08bc22444599b26406222bc15302cd10f6423816a8843344c68b8ff315b604146cb4419867637221fdc49d1fdd0fce40b8bb7030e0b12064c64f01910f5e0c48200809f1cf4095831b0676089417981c91c0a061c0c28f53009e2c9430d8b7a87830aec74840a38862028a1dec16f18650cae1838bc0845f0dec11784ce82a71554595400d801a21b203bc305183900360a4800c80c3057442e402180222182006c00d004200440a94021801a01dc010884700220cac48e8061115901de010807702ba156c13b88191a2e1abc42f40778022003424f807711522464142888480ef21e403b885c86fb253c78f893886ab2534272894286a7279c5268a0083d703c407c8014819317b433a400d886200340108531019205740f5832b10c507ae0628577007e3094226866f185a25ec0f5829111390326008800d0a6221ec2ae857d10361e7c064832b8a6201ba085c55b04ed003621880211656211c2b88b270aee042c2848555089233c40b389cb0019042e085802116561554734410b871a003207ec43d10e9003621880210ae22c9c423817f0042369c59b8571165615546ce8b270aee0034337844c801b051c2b883390eba127c6488cf1097e12ec006840718a6337480785cd01fa042c0668c3885d70c5c28b42a78a62305214bc31516210a0e39c8b40850316dc5af42778a621e2a138c72f0c01097612e8dca84bf1664290425789ae29f2102c55b0b8d074e17381d283db0ccc14b41e98bae1d5a0f3c01110e107961de8b3e83c3014c71441d58aca10620e2c3071049063617c87e082971814545414189ae1082068c53301a102d630780b481a30bec3cb40b5812e3d4c289861b1eaa1d3c596402190da10c401040b39e3e256203fc07f0fd9025e18a8fa2811f24dc526896880ff2e5432481408043008403f818d011e123c4bc897b0aba025c2be408f831a01fc0ea808f0166157c4b885310afa208c3bd8dd912d60bd41588f7c816702cc39d808f031a0754191855f025201fc4b889770a6207142be905120fa3dbc4b588191036171436287e71a2e1fcc4b9814b00920fb405184570f8902ce03f802112f5023e0478e72814714c4059864307f60d541a9859080ff0084047818d014614c403f8944814707944a28c1512a101fe2bc89c4804306340ea802100fe157c247857d103634644b8897905f63b5203fc02103aa063424f81e720c6270c191855f0afa206468b814b10461dec40d8d1920a202d4094873905f61d1c58081e10fae19ec11b80d0804300844b88021031a01fc31180a280ff063403f802183aa157c298857d10461dec40d879f031a079c01086231b4e254c064896d05ee075c262896b1bb225da010c1e7031a25d410c802112a5079e0ea8531031a079605b905083ab023c49d818d011e082c0108938832b28a478f89fc831b25bc04789a1128214c409ac32d07e5023e0478971011e21a401080a2811f0084047813502a7254c0308978826b0084075c869019f082c430408f90d2008404789710147082c451408f90c6008404780a310d103264a98a4d1245028e2988c15041625a2047cf8b114101fe10989be80ef1ce409383ed0ab6) (ReplayFast.packedGroup 6 0x21ea15bc6c70fa507be0f780cf002221c42ac832110ee21e40088483056e034218ac6d7201107be0f783470acd07be0f7887510f2218c155c623019d09762bb8f9083df0aac431886503de206c68c8adf0d1609720f7c1ef10e2095c43786ad04bb097406742ab90ce0aac18f8a9285f71bb43738f6c85e30fbc7ef42c385a60b0a174c2d71b490b4e169845d01050b4e1d183af07622f62168cbe920c20e745ef42c3a13a2f9a01cc03906d90ad662181a318b507362eb859e816b048c18a80af016a19340e6429d85a61f3450742898d663f4a141c1cb1a7509f61a1862704fa319416b82830c2a167a141c6971b3109f62cc8655190509e616f82e704522a42081c60f0a4e28842888102816b2af405a4123891a048c376851684c32acc210410d821a133a125c7a9154108ee367899884130c1c182892082531d7c3ae8e3b0bae13ac37c84b31ec102e67a18b0a8027194429386d91615000e00988730172000c0b0812910be188c560816310f621e4099cd3110b904a643681610c4604cc820820910be21e429e856902521cec4318ec910ce1e3c1f6871f0c8e1ebc3d9850f0d861b3c3bb845310e210ac2b584f51e1d0826273904102c2218c43d88670d5e291485b88470f5a1b0c1518db104f904ce0b082b30266139a09ec9250d9e24ba099c62310f204cc0a3886310f6219c764832d1b3e291485b86af0c761b0c15187af0f5a1f043e7818104f20b440f841338e0e21dc29e886310ca1a4435787ab1a3240a2001c0b910e6004c104886d10c207fc0b18003026606f442e84e7149a1e9c3d187f50aaa15a4427853f024e21e4432813d20520fb4141886f0d160ffc229854309f63c2a001c1ff037a058c1879035000640dc7c3861b0d161a5c39382a30c9619d4216824b047624ac4c189bb0f42264211dc5550475092e490895512be1e844ab423b90ba14fc52687a30fea3c6a104c86d10c202e443981630aaa08240b0885f051214fc526879d0f461e9c68b8d130fea1e3c7f98105066215a4094873b10ee0fb428783fd08a610bc20f886b0eaa1b0c36388710ad613cc266420990e6004c099c13303ff2184104886282eb25943638960821f277c36389d4817321cc009813f031221a4436862303fe04cc192817510f202e442f815f10ce2174155810e8173188c43c82f101720bec29e83251ecd05d6099823b02ea0bec29e88671a2240c211dc13303860cec0ba853d1ade2114818420f8a262a820ffc01b02ea04cc19281ff10ee217c0af82b7021e21720ffc56903fe219c3d2887683ff070c19d8d6f0fb62c043608311178906260c4886881cf1a5407341db860e29aa0e7c61f08250626107886282eb188c43c41718556266a0a5cab511b104fe434821510c104ce560887a804f009c1c140e98fd2257a06ec2f72131004e0098872806f08941344013806e004c43a886d019603740b0879b10c5037600185b3061e151c39e8335038628f400d8b1b16b605840b1824b15221db4060866a819721d404fc21710c1004e009809b90ea21a410c8860802721d4009886c8107332c67683ab17d1009e0d3829c802700dc06e84770026009c27f85471f620c6430b85f508661a9420a874b0b66026c04185668137052c679866519e9020e0e185471f620c6430b85f509fe1a9420a815f145e04ac3a585b30e7a161459d80830a5a026c1f28e631ffe119c57a84ce813717641bf85e11b9e0802013c31900261a9420a81708027159c09583190a8e1d2c39e8013082a124440b870d0866076c041847f0b0a30e463c82c9196208ec35d40138026070c2a381890136160c2c484f306321d2c2198ccd027e04ac09983190e9616cc0e7873d0e1a30e40ed8083004a31e433f852d0d7a119c11980cb01d2009a04dc0130312070c18c85470e9604fc2a3815f038604ac18c86170e96026c04f8f4f0ef2195c19d82c302ea32c43338cba813f1c340ed81c3025616cc18c873d08321a7c0a580e305be0b1c130409b8632151c386808303b6026c04f81c302561d2c2d9873d0b0a19fc3cc86bd08320b1c13082df16420ba45488f8f0f2a16420c4c1c30632151c3a584f90312162c28d813f0929062627c83190a8e1d2c0e18189027f04fc59d41898632185c82488170e1a12540ed845f1572062429583db0592209a009c1c30632292c0098171889621ac21d8ccd06a221ba009c3190a8e070c525874b025616cc39e844b0026160c23d401390d610ec0b880130871037601b81ff01ba159a118d079079e2a3206ec165025a151c7d88a2f06321a9427486170e9616cc39e81c306822c6c1a081c30ade04b454880bb02a20fd429680dd0462119c370818709ea133c2ec8d38853b17646b6820083ff07fc01b4273856e2782137c6c10d760ad44d441ff84e6159c0b2833d0632151c00d874b0b661cf40e18d1f163631cc56c879902a2061c0ff826f05920a72139c56702ca15bc18c85470036185c3a585b30e7a070c1a08b1b16b61e6454880bb0f2a0fd429680dd171a08c4741881704960ba47c48591164613cc259858f0b5a267c21d835118a633dc13989928b5b10cc65845918b12112c3b9837b07c9163e66686670cd233542e78cd288ef00dc18c84770acf218c1098868806f21cc2a780370c69155e4b48285126d155642e809110c100de436887509ce))) (q (q (ReplayFast.packedGroup 6 0xd742f389b28083116c096854b079a0fbc20a4017822615cc1fb84a9061208cc0948341025a15dc7d980a700ea00640398601154a2ab45f58cf3184a0fc40208ba3002e10ec1b387d1097a1c246668cf719ba168c1ad85cb0971029e254802302ba079c05341eb82ba029e0bf8a9b014d044e01184a902ba079c11981290aee10b408980bb017a113c0f5814d89de3f8421d82168227008c254830902ba08cc094857703de113c03ac45b06823ecc08981170ae604b4277814d1fa610ec1568e050d42167c581807483df079c21681eb82fe029e2bf808d9036346443c887710de082476d404b95f23712011c4a9061215cc096823302521544011804b017602f40f5874b0d621a7c30a859f02a2029c046877306f60f9c1ac8fb4814f12a40f38023009608cc094855106121d2c0a886b10c2a1a7c2cf812d0ae602ec05e81eb02ba15dc284837b153607bc1e883dd1cda3dfc2698523082e029c4c041ef8aa20c243a581ef04b202620f7c23302520c241a0834c83d71cf40f581ee842f03c400a404b8aa22e4439e830900961d2a046caa511e233c2025c23302520d047d9811708ae05741198129061215dc7db821704b22a6c04c4023846604a4254873d0aa20c242b983f7068204b42bb8023011a113c1c682890e961ac434f861508061034208859f0a5a12cc2df837b08a62e8c00b817f170e33446148b8319c6012c21183790ab631ac3f7852f1081085e6da8d950401023611981290682008c7d9873d0aa204b420184b480d3085c43a40238aee08cc094844f05120e3405e80bb09521cf422b8551172215cc1fb806902fe185420684111c4a025c6688bff18ae0f642df837b004633ec6718a2501190f663b98d7d0dc6132a034c577046604a4227873d0aa20c242b9834107960f643a58403082201a4597834d04b6096401e44c983fa34d469985d91ab101c60388fde849f26f4127892e8967072442944a9846604a42bb8871001a12560d2816c88ff39f4499443b88b63fc20d2c34117322eac5978fe7174504a60d28129000e11fc3c185770876059a22ec5970b261bf221dc43b0612406414e82571032345c689845d127e26c44a8449193723b4c4c7447f834a1c1c23f442185321082246c53310f10a7614e894688ff04a424f800708fe217c22e8d17103221e429990a510ed11fe08f8577102e140c5618db118ad108623b842d0ab2127c852857b13be1084499447b953611de2ac8ee50afa14cc4ef446d84ae156424f8ac30af614cc4e6445d9542219a21dc2bf06123f1416f834c8813102431182630d1210e64c68ed3135910264d48409102e268a205c531056d102629784db056e263409189ac87b7272410c895e864f264476989c4853b264c76989ce849f258414289d4825304a4438420d9232242c51b88de837f221c441887d00ee2212094c327034a218c0038129000e218c106800d0c420cb42bb88470ae23674236829d02fe04040df4129825208362bc887a837f02dc555414d9fc2093c7e94129801a15dc0b381bf0aa63eac2b8884706721cfc0a6845b155a2aec07b8409025235820a6c00d0ae22a0c423814d0a660cb405b817f15550536008832d0abe02dc0a68d1710320f6c521820d14090f6e50989de86ef19d42f58f6c8303003426a905303020d52193c00710bd01be49c894f128e01bc4a8429d8a961ad41b28d5301ee059a14cc5330a6a24d202fcf690db62e543f6864900be167c2f8872c84a7110c0c0422187b627ca0f8c2571036346428c409181222292024c0490a7604e20e3cda7053106fe095873f08161bba0d2c0070ec906061af8fd31e961a847b640cf907e1c5a003c00710c501be182806e800f001c43240b59036095a042cb211fb501862f98ad2800f0184067808503ce1564008815d188a0c241a2812d015e3b040e3863b0bae1b0c5da80b5216e1bcc15c8e51037e120c43b887910ba219c39c8307024e1f541938181183a206440d829d19161efc3cf822106ee001c0f8415589aa3f44417408582aa00346228309068a04b40578ec10bae1bcc3068707010905562ba8a8302ba311439f812d015e3b040aa840b09d62a6c3058fe3155a21dc43c885d034a21ba0aacec1015e15d4541815d188a0c2432487070872094c43b887910de08240aa42539d8202bc324874f061215d41a2873f025a0d342a58aad08b61ad41b28b0704a6126a21cc5d7068a04b4264440b881618340f6422f845e26fa21bc0ad17fa15f42aa881b1256257440789c2819f033c43441c7868a04b40578ec109d6175c0e386f2886726ac4d18959143a26a20eac1d509510ade26f82b6832b206440d8d131a3226c40ca8a2680df157460e406180de033c0308868808f221c023887c885f266476c8992866f26c44c6406f819e14d419b887b029201ba19bc3370a6a21ec1978647152a188454d4337885e0cdc43d442f8a6a21ec19786471b56215442c879f1a321f6443c83070e8e0c1c2ad85350ece3bf454a886f09aa10b421a819f10d50cde006887110d221b443c83370656344c765858d10ed10ae26b89ce8843135461b441586ce0d945d043ff886a424a1fec43713dd0f6e26f892e86a329344b041ef8aa207ba190c6ff13fe1b2c50041ef8d66116c13f8d52816b1a2405a40cf90c607bc0678623063f084c43a43198aba) (ReplayFast.packedGroup 6 0x6ac0ab81f304a106fe0e182ea80e304440a88071046604a47f381a510e22eac00b82bf028e074484f81df0356399c02c8c0b00ae06fc3918066837f06bc0df41df83563a4c02b817883a305445d58f20837f342467384a718b501c61198129002e1b441a0825b162a01c20d5c78d1e91055e3c98f2482a315dc00b8111057e05b20a3c577134e135c1ed4111846604a41a0812d02220c4c0a381c3014a37b458a4147828a0442042c313017602f45928084828b057404d413d85ce0b647fb41159356278c0b88a54822308cc09483410aee02b67d4816c8153244c717408d92ae26c44b4404d866e26b2020c4d709ba26ba01ac0bb017a05f484f4033893e1bdc01185770a062b0c68040239ba608ec4f040178046005c24f8147025a08cc09481df0aee00d41898041015209b4040850315862e2420c81c9006602f40a881f703e62c9462b8cfd192a30ec2e4804d011900ce189849f0aee02042818ac301be0d04088811500660a340ad8149015a08042888cf1001203cc72681451f96112433882da822b0a2c0a48afb19e104461898225022a32d41fd81b717dd02a60118041006a057411981290956005c2ac8111102e418c0a480a90af9044624f8ac310ce21ec3b18876808300d41898023046604a406f8017093e0d04096857717560104040850315862e2420c81c9022200cc04b828d015a3ed429240ad81be0d040ad820103d2165c0be8066812f08941898115012d00ce24f80d31c8200ca020c03500461884119812902ba12ac00b849f0aee1bdc05688f5030620bc02040ad895611b4054c8191a2621a443d856110ed01062838027008205440ab4035846604a401184ab002e127c1a0812d0aee05b41848707069a1bdc09e81bf20c606ac47a814908ee02b440d81c30c3e197c59a87f31522192c78b80050176054457e8d79011602a401a8041151e0f944e289911382135403640ad815a127c37b886d08ee155440d8c010f3e374c1f941ab868215dc0b68309069a04b42818ac30356197c59a81ad835a2fba0dfc577102e188c2818ac3035702b4436855517fd04f600b82330252008c255857702da1c1c310849f0dee08cc0948577027a23d40c1882f0a0e009c671818586ea21aa09ec49f0dee15dc2818ac308da340440c881b1a26346443d8879136210bc09e4183888603247b6417787e627020a6c4c50325048662784a719ad042632783d6819b015c0354097964a3f6a046c1830f7637ea044c8f50b3d012e5dc8e890335010624f8577029900ce24f85770a062b0c0904023804605740258151046604a405e8017093e15dc0208abb010237d41638b2f013a00cc4ec844d18f206ac6584041862601040ae85770a062b0c0448c5680830d040968041015d022605d80bd164a30ec0668b890626051c0ef808904da2a8c0fb81f319fa325402685c90211022616386f7196a0224680404b8046057400b849f046604a41a085770096101c04b8081058e1bdc04689d9089a33dc6298089196102361198129102e0c4c54f808c812f0d0424f840702ee056c2888313025a15dc2818ac318ae338c2538d010dee20d41128f59040238140c3828d030a025c5928b6882ef390426482008097005c24f8577046604a4011815d00962b0c28181570a3d012e1898341025a2d3404082c7007a074c7e08e0503fa012c101415782ba2eac7f38e6702222fbc16381b71969053641785070243315c67184a71a010236163808d05ce080c6998d3e811b01c47de4047a0c627642be881b0f3e02341178209008d023683189d90afa206c3cf8d19045e011c76a820512b9011e83189e315a226aa011c8a1002e127c1198129068204b4184804702ae008c6ce80419d8207dc32a86f280470c24119812906820d3409685770046070c32f8b3503ba2b7454d812080470534184823302520d040238151069a1c1c00b85590aee01046fa8b2f053211ec54d88771036137c011808b011a127c37b8177037e31f46808bff03a21b1c19041bf8a0e0d9c2a580f902ee370c20b82f10ef905de1a0812d048e05dc7028630829b005c24f8817158615dc28187070dee011c0a880b10ab22a6c680857f18ae129c40c87f7085221ec31e8874808f0c24119812906820d343838017093e011c39f8ec1080e036414a863315ee39fc59e85a702fa28d208bc577011b113421b40478e0e045c00b40239a321e7c8558023008d010624f8ac3011a010208bc559093e120c855857b1032344c43d81139362219a06cc2e7044a1382053c55510d901d65d5816c8083095c3ea83fd0afd00f617380d8802f21c425482330252005c18485770ae60034020854b1f0e1c1c03a80bb017a05440a68df500e62cbc07c83671aa61ad435082590c9600f420886751af635747ae40758a9615cc1a0812d1f6601d408b807303260bbc0e48aad174603e41b38d530d6a1a8412c864b007a08042028e010ce9010600b8233025212a4255815d001a1884383801102fe27c42ad857b103634640df8ef3041a2472011c77f060622aa00bc49910e2079c2548309046604a41a0812d0aee05740118113002e02ec05e81eb0a9605345528073014e1cfc7948ec10082194c0fb874f05e63edc35a82491aa5029e1198129017602f40a686010a9615dc67981511bea2cbc07c843b06ce354c26a823d0d16)) (q (ReplayFast.packedGroup 6 0x4a40028041037a04b40e186ad068215dc03880bb017a01d4128816d01ea427a03ac0bd017605b407a906e80e306f40e183410aee07f410185db00e21dbc04b815080e306f40968b3103860d042bb816d01be276473d8110808308cc0948017004e06f40028577153e05b2013c01700820aec0028027102e01d41198129037a12ac0424041800a005c1198129037a15dc0408017046604a401381bd00ea00344388559000a205c83184ab0aee05240b680410afa01c40ca4085801a21c42ac9063029202fa03ac017000a152c1198129004e06f4356812d0aee021403a8b2f1f6a37d422f80f112fe056424d801904fd021600b8085057600142a582330252009c0de86ad068215dc04c80a91bea056c0a6816d169a146c0848abb1092126c391872b06ca103c5a38088815308cc0948017000a15dc35681bd010a0aec04c83411f9e0b9c096816d01ee0a0482b40998a960d9c07c8d53015102161198129000a005c2bb81bd010a0206040816c810b152c356834102da03dc5d581d3010a099c7e78a590131032629a8531125502e652c848904cd02ae83c8231079e0f0c17240999fd6126a013c0b9004e00344ec88710ab2051404c4071800a2aec055800d10e2156483180170d5a08cc09483411f8a1bec7e6906f01b23d643878040804f005c1198129000a01c454e8fbf004e2a942bb844f10e2061466e40b9902e001204cd063022d01364f6800d0af6095c83989bb125a0a144af4041808225a2023c00d049d01064e28a0713c500d666b802b872a21aa002c005046604a400b802b095600d41a08149008e0aec7238040808f00ac0268005046604a41a08751008e3e3a002c035002e08cc094802b037a12ac2bb800505760524020809781be05b2020c00d046604a40de88710082418c04c8860808308cc09481bd04b9001601a802b0082052402682330252001404b80b8800b02f405d831101be41ac002829308e102e61198129002e06f41a0812d11420c4c529808501e62be47838fdd0c9602e204cc5590afa20646898098812f0b9c16c81c31f79013601a800d002e08cc09481bd10e21564255812d0d161a9c831857d1032206c6898d19012e218459880df009a2b7c83981151269025e00688710ab2418c2be881b1a32426c43c4041806a052402080c8808f04f404b4041806a00341198129005621c41a0842d0082011c04b866f0405025e01a800d002e08cc09481bd10e215642558577038607240b68a53012e418c05fc57d1032344c0468099842a0132023c00d002e08cc09481bd10e210b402084ab068204b42bb813d0152080c598863b04c6418c434907d10f501062ac8017046604a40de84ab06821a2c35586a70d36418c325857d0406206440d88230386072c6898d190ef62a64046804d15be0bdc4f18171037100ae01a800d0aee2764438802b08a21404020402b806a003400b8047057e21c415d89d9046604a42bb8099089a03b405e8fb5122600ac63c817d20ae3a0c05f814719e102fe39580be82fb08cc0948577002e00d400689d9008e0afc15d809901da02f4226887106821ca412a8cf10a2a051a076ce7f089a0d0473d840702b60b640e5851102da3f2c02b82011a6a17d41df4099806a003400b8047057e21c44ec823302520d04096857701da02ec05e844d02fa02640c98251213e05b20c9c57713b211340c9409985762cf40c98251033a02643958cf118a6128c66e419383e612da0bec2590e4e06aa076c017008e0aec15f823302520d04076820303fa3f3c2ed8151880e35c2076c1c301350086010886081530d040048b3d0326056c17382d90a2205b4079902704d1011e01a89d9001a15dc02384510aee14044388041808233c2023c03513b2003400b823302520d042bb8047017602f422680a91f6a2c84076906f1ba211c4436855517f206dc5d340ed8d4e425c0be8f4d033a1c92054c035046604a402380bd002e054407680a90d4e18d20cecd791c8905f60e18634808f00d44ec823302520d042bb8151008e2bbc0358f8f00ae11340e582010cae173c1df4047806a005c1198129068204b400480ed005a00ac0548a610d561a9c34d855b040639ec4098ab718ee07b4189804682a300d44ec857702231134064cbeb036e32c2056ce411771019e1cd8cde8097135c4374035802e012c15d82330252019c31281bd0aee02b40398fff0bee110c0c180c90d363da47ca8e5310e23a6c0b68bab006a01ac5c68c0b00b2146c5968723056a11cc251819c815b012c119812900ce189400b84ab0aee01c40d28bab10e202b428081111d1201040d64111857606ac12c817d08ba1cb2056c0711756005c03386250bee3c840d5404b846604a40338625002e01c418981d100e615dc0a882330252005c033862500e20c4c0e88501175602b443883410096353c08881df848221aa0e8c1830d3608a47de41118aee110c2808111059a17ac41c8b391616356434d8b2882a308cc0948017037a15dc24a40359756189430e8034822315dc2808041179901c600b823302520d042bb858d02d9019e00b8577046604a41a0806700e202b61128341025a0c4c2d48e05153101c615d80ac80cf08cc0948151034a21c45d5801702220afc0df814700e21cac744806700a206b2038c11102a208cc09481bf17560d0409680711f6a) (ReplayFast.packedGroup 6 0x70c7ea8335004e006c12881dd000a15dc4ec844d01f6038a013c0050aee05ac0118233025200142bb8fd5037e059a011c0cb0092001411981290aee00cc01188170082135401381bd1442146c42481688083012406580330046205c83182330252156c32880050af6011c40c881b104608943b58d171a321dec04b8041009a2c0456f85811e8a0a8c345810501621c4c02d90671bea2ccc09e8190809b02cc4d04041902e21e2013c027001a156c82684df1382304c4ef4027801a01bc4ea4023806601240118817004e280c02089c50aae278a020c0490066008c40b80271406001402082bb044a08cc094833b20c636143ce8845009a08243a4404d9386259c5268934808325144a78939050a247a013c0330046205c1198129037a01240068005004e135402084dd009a0c6c05e80a90922013c4b4899d04963c7a027c0cb0bee10c4743404d812e2544784893e808300344a489bd13ae275402689a4804f01240198023102e418c006800513ee013c2bd895113ae1e044ce4023809200342418049001a00144fb80330aee008c01390630af6206c68c809701e205aa013c02300660a5c04240238092003400289f70066205c831857b1032206c68b8d19012e02640138aa10046275a019c0cb009200340028233025215dc65980330ab6010464781c7008e41cc03784d71376304c4af406f801a156c4de8c1312c1011e2ad857b1032206c68b8d19012e0264550800d137a27543048960808302fc0238313009200340658233025200cc56185770a0601047c3810314a6149c2e88de104b205e2023c005019601240198233008e00342ad8cb3158615ec40d8d190f3e206468b817701022a84037876b024610cc4f280710646307403b406f932224945268956808f00342ad8cb3158615dc28189451292251c22a83ed17062e1c6354033809232cc0068005046604a401981bd008e25444d689d701e6273c19181f120b2278c08382631339011e1198129006606f4024800d000a32cc2bb804f134e022c0238dd920e601bc19d822505763614422851880df003404580bd01be01364b080dd1329011e0028049001a32cc019804f011608cc09481bd0aee269c4fb806f0676089415d82631b0a011c40c804c80df003404580bd01be24bc4b080911329013e1198129037a0124006800513ee15ec40c881b1a2634640278dd9012e0cc482c89f9020a1b0c1e080a90132021c18d404f8092003400289f70af6206c3cf88191a2608cc094808100ea3b4c198905913f2041436183c1124a02f4526808c80670124006800513ee032c6598ac300de00cc076857b10461dec027895112d20bdc1398f7c809f032c0248233025200140068ac300de00cc076808513ee32cc192808f0046013c77e87d31556210c82c4023801a02f4298857b0fa620640118d1319c2274a047c00d129a25244fa82b680670124383803309310216024800d000a27dc06580c9010a15ec40d879f010201d438380ed064605dc15b808f138903ce21589d681bf135c14e408b928e135c4a4406d837a05aa024c233025201240de80be809315dc002816b011601b406582330252012432883491b3a20bc28d81830d420552024c08b102e01b426a8005009225344ef896513c214cc18280df13a61d247698d191786266206fc81713be14cc002894d0a96116c06f8d1903b61d1c499868b01ee125a06fc55f10aa1eac40d80d99e561e3c067c41f0af9012603684df10e20014065806d09be033c272823302520cd4184808b102e152c26a845b04a62bac4db895b060a01244c7822505722f0c71e8fc3090a24a2024c53308d208cc094804904ea24a442280f71735033e06c8948811705fc0364049860e1b2413a8de715121e74024406d8aee0014036816a80ef08242af857b10361e7c82c8aab0092249c10a892080e3259c10a89aa80db032c119812900da194406f855f0aee01dc40b854b000a0c241a48d9d0ed63e0428d851d0546149c30e86c301e6179433985d11aba36a438e835f0116126c07080f700e20a6449980cf0af503ce328867502ce104455d406d8aee00140b580df00da01da078c225057203c47e1829881e30ae4112823302520c242af857b1032206c8038d1913c625a484d89e90d162d8449b406d902e1234036887a81bf01dc40b8005129e24e429983050ab6271a03bc0df01e200143b28041800a04040658233025201bc2ad857b1036346403b88191a2e15dc28183090ed63e0415185270d862bdc02089d315422662020c1010af620743ba80410e2d01de4a6894f12723eec4a3406f820201bc4fb807706621f4c0878175060a1d0a078c0cb046604a41a480050aee05ac06f800500de157c03b810100d901de4f089e312d201dc4e7406d8abe15ec40c8d131a2e3fcc3c789f91e5604143618a23083e219c036887680df01bc4a640ed800a25044d28409066226b206fc621019503661aa8443030102fe2bb800502d5009e1988026817b003419389bc817714bc52740a98872269204cc99112ae3c7c4cd409786fa2512044c32306522632042c0c9001a27dc2bd88191036345c689879f00ea02040118327154227e41a94081801a26f41a8892e80eb251448f8a4d127101c629a87f9026d01060d781bb18fa3b1c5f740278652267200bcb091055001600b80270466)))) (q (q (ReplayFast.packedGroup 6 0x124037c49f09050126024804705fe00843a18878809301bc0108049007a40d40388535031d01c681a801121560c72024c0210aba01bc01e80470a6a15ec40d879f0276004402486210c46029a024d03510ee15742bd88190fee153439e8875149e217c096804910e2116c2b98fa70a5a2a6c05883eb0c7a109a037c0210aba011c00885350af6206c3cf805d2145011e008885c807b00444504033802239a2009c7c91fc2090c7e940118026001c008857710f61574019803d10e200340ae885f008e21e4299806f09e2293c43a809d01be21ac13084351a9901be299801110f60cc42ae80e310de29e4422884d1a2e344c3ec878f019e1d4a023c013006600f4438815d10be0034008887b206a188443780bb10e900f6019803d002600cc186801110f63b4c80c8866807b057442f4033806621e4008887b10d20c9407182b1152500ce434803303ce011c4384033802621a40198f3910dd00ce008887b01c60bd429784d7056201c2009c013002221ec43b80e310f21574797853308c22114426886902ba345c68987d901b2217a009c0e3002600840198877007a079c4388861001a0574310885f153621d4786885510b21f243ec857f20ca3f847e980e10d16091201ec877007a01263638a9b10ea1e247724033806621c4437800d02ba14bc310885f149e21d2019c011063200cc43788770a5e095c22a86c7056e20640a082cf100e0752009c01303ce21c4434804790c2003410c80748027004c010403d82ba188442f83310091004e0428868800f218c009806f004200f40038047065e42ac42e86471b560bfc0438a9510aa2a6c68c87490117188443c404780de008401e8047000d021e197800d10da21c4024903510f20a1419588611a264104089404790ba0bfc855823300ba21bc09c885b008e1e7443c88711a26003451d80758c4221d2009c06f004200f400388690026021c42e4013807a001c010806f002603ac3168878802701d400940878c8e158a03ac3010a660cbc2ae886d10ba21a41958127017202dc32d82390319004e0098869055621e2037c06f00ea03ac312802110d20a9c43640858d9a21da03ac31f10d101be0ae803c808f011c801406d802224da024c877081621b201ec85f10c615e4010c01110f5004e008887b10ea0e044364011800a2194024801300de00443c28871010a3e2c2558e1f10f201d42ac806d10dd004600880210109004603780131f16021400881e70ab2021c01e84ab1c3e21e4036c2cb10ce0a940eb80d10fbe41fc3ec809d021621b201ec06d010e079c2ac801100de021443a807d10da084c01e8862810f079c036807510dd01b60378f8b10f100f61a28575162a148407a80ef165e2e3463a803c808f1e7c05a4013809201bc7c5806d10f201bc0438965002625dc10284ab13b5004e0098046810f21e42998ae30d2221c40428aa91b4e219a042c01310d101be00987648093004c4504047841626a2009c00510ca011c2ba8233002615dc0248a831f162c9c4ec844d01fe178a024c0470aea08cc03783390e7e012418581c30116120451e87211d86197c57f8156808f01bc19c8e69010e011c0e180851925011e04f8046810f39a418680130aee021c02480110166022c80c844d023e36c4629408b80da0122043ce69061a08cc03783390e7e012458a80a5038604bc0ee8a1f010d01be023821110c501b600880e68093218443c8205008f21d4009c0af02ba0124423801309a241040724013815e01244238871061a0ce4247808d000a0574036852714423c747c380130d861b4c391851b0a22072c2cf861d1ed6023c023808b09ae03544c2406d800a2194057815d0092211c438848f10f2217c431853300ea01bc036886f10da02744354049815e0014024822b01da0b1404b40ed815e057402481530456039608f80c51d9236c46024049800a0124008887101ca2192024c0e300920d240734049800a2194057815d01ce369c0628ec915622abc43c887710be218c430886706023cbc196804881cf039443840af815e39a420984ab0c3e07fa057c57701ce188400680991cd215d40578b270a062b0c3378cf081cf39a442e84ab000e03944388877000e0134006887910de050c40f886a81cb21dc571887881c700144324033893e15dc01940df857a406407e8458813b17dc221897f06be13f458683df00b202746d48af320090376308890f1ee228ca042c47d0109035613d8992812328ac16f809105aa1b6c3f6810d01aa1a8c3a540cb926e247c492814f1245032655086af12d902fe22a80e6817b137c49940b985f2049c05c80b70f3a211411f8d0e817308d411b8ba8816f0cbc39d81e2810b0c5c04240b393b2000a054c4d505a502660a48002812f0c3c7c340918daa0392047d063000502362c9825e810f062c07f408582561de2040c42d184e15f2011c023036101de0708e0680e3157403840758b4a095a038c3250f2d01be298813480db0cb405b8435052101866288cef0946336a02dc6470c7a22f2027c59300c10136801879f1036138c12686928093087c0e040419076426a019c4df1221009e24380b8804732d463e81b3033233ec0288c94800b001411981290aee01b4002857702d6008c18882330252070c00283351faa006c57c825103ba009c30f8c0e804f008c11981290622) (q (ReplayFast.packedGroup 6 0x36c403b80ca8053000c034803310e200a40c2887b02c2111443280a910c2020c33a83771e4e42a418a816f023e36c4620408380d200cc001887109f618ec1078867057a0372014c445159a147427d897f0bee0d7c088802901050226045800280d301a4044406d8dee01b2044c03302c2058c0448860811f16ec05240898112017c0b28d9f148a175c706408980be05946cf8a450bae0c2c0018079003612ea036cdb118c1017e43a885f000618b443d805f10f201b40b1813480db04cc0b2405f90f6023c06380c51d9230b2006c87b027200cc001813d028600340b1813d1582026a006c16500be21c409e80110d860034111806d09f61aa415182bf10be219c821886480db017c0018871182201b407c886e80db0d1c02f800310e204f400886c3001a16ac13e822300da007c15f8d9a80db162409e80110d8600342d58003182201b4560827d0ada088c2a2805f08ea2b3426a87230e36028c044834710e2007c184807300de296408a80b0803f03a400f8811128e253c05f893c803f0ca4083801e81d324944c9899b017e25f200fc01f10dd022604489a5131a25043fe89a28147265c4a589d10ffa2722044c0a3011208644b080e912ad04f602f88710446047c0018c11018a3b240368db1030a300a09cc87b0272000c09e8033028718ac006414197ca337467385890132338a09ec0330272073c0b0813b8ace21d209cc033000604e40b0809a82730d1475f86d90da63db209bc4ff117504d610d8868825f0b54405412d8836107460d4121962a000a030c061024212942508c4882572f7406f8be482532fc40808bdc824f2fbc5f880f117c9048e0a586491481016602c8e28823715ac55641198886000a08bc00906dd023e3a6863d011d04561138462821f1cdc39a810f0ce9044e22384ff18ce18140878a18822311046d4410f8cfa0732022c543008904361c685e8800b0e34002410b871a0d6a084c3ab10d5040e1d6886a82030ea443540ff874e21aa07ec3a510d503ee1d8886a81f3136443540f5874221aa079c39f10d503c61ce886a81df0e6c43540ed873221aa073c39710d5038e1c9886a81bf0e4443540d7871e21aa04cc3b510d502361d9886a810b0ebc435407180e2038a040c0d701bd013e221804e80ff0e9404c406d80be01b201ec5af00790136026803280bf1b6c02f80e709ea0cfc79a8081011a2b94608807f1c762d0c04286bf043a1cb2046c0ed01ce15c427a80810a92162c1118847011903b607380ed002621aa076c0e70ae213d4040854906ae162a040c785108e059203fc0e714560b8c79a833f0ae21b6c03f85431006116c5a1808081d70e8c43540e78f0a10f202fc0330db613d40738de900260cfc2e7805f1e6a38fa073c00309ea211c79a805f0f0a059458a88a681cb1b546db407180e231542538cf881c7312c66f84a519c9016e02d8874807716f401d8d6d076e0ee4019883d0b1601962f08065169d016e02d86411185025604a889881bf32dc3338cac81b317842ea806e812f025c43540d78cd2199465740d58002360c7568401155903462da8dbc819f15bc01940bd917600ca05dc4f3006502e63998f6c816f057c0194097812e3cfc5e3839b193902d60b080328167111401940b194b21972033c3e700ce21aa037c3e300de21aa055c0ab10d502be257850d095902a631280028123056c0b2408d8db61fb402f867105821cd2042c54908ea057c09582230ada1cfc2748a531e721a5c2258403082214b438680d70eb6119c08d8090800f0fa4003886a810701ac039805907bd019e041808500ce02345f040a783fa0a0c10040a595da068452d40a190fe065c5a8409f83ea397a04cc3f9106e30240024097993e32941ca8bca811f27744ba857912950236042839917d9021e63c8c8d207a2ef2042c08300ce0ebc1cb8be280cf0ecc1d8806681070b4483083b5073e3362040cf61014101f61e38c06806f0c4401b407584d2089416340718942128c62c406f80de1ef414f89b480df1ef403783a7071e2f8a037cbd907363312036c3831dc21764523404d8a8e2922025c5931eed01263108002808f31a40d08bb2807b0f546dd4005800a10fa019c00510e500866ac820280070014001400d801a0042009c0051822000a008c3431d7d003663d8f32800f0b0c054800701060e9c66740078766422a002c00501c6011c024800700220084006887910b6157400988710a6a21bc2a58143038a0ffc43540138a6a135424f907f10de02040cf400d800e008402484d500220034438804710f21574436907f050a0cac03e88611a2621d44d885f710ce410404c8e8710d100460038049008e0214019801110e205fc00989188023004424f8ac313be309c2104033808e021402684df10e221bc43c801382864192003c03d000e012481a804b03ce3c9c00880ff10c201741de4007807a001c19a804900e2021c009802100de05fc2ae887108b612642a885350e7a13540038033025a15cc2968a9b07de0fc42be881b0f3e428c0708663092e0d9c34e8ba3165e3d7c53985dd1de1004e00880bd03ce01d449082fd017a0884036847f124a24cc10f85370552139442a80131251021e3108085801a120a038c73d0092135403884990aa221c40bf862708b600cc09681190ae614b46f883ef1c5501d6006892e80e3) (ReplayFast.packedGroup 6 0x217a05fc00302de04dc00f80cf02c90296062900f02aa033c09e408b82de000a013c02719c605fc663402781be009a03ec00d0c4202fa013c17d19a1003603b800d0e5605140a4814d004e022c419807d014a05140a48027029a022c419807d001a1cac06880ff00f503460688149004e01f4006872b17e103460a28149004e0534045883300fa003439580fd00f5022e0a2814900120e12013c02700ee0514006872b006d009e03b800d0e5605140a6802680f72f740468cd2804f2dfc013400d80ee0032037c05f013500360a4814500de42a4006808a80df05140a4800d00f601bc1c48bb880f7052403e8145001a009a01ecc5301fa316a006c003029a0344006807701d2051401b400d80ee05140a681490bca00f4071807b001a21d431e808881c7038c07bc625027d03ae2e78e0881d305240a6814501d500e601c8c4c81c7052400f40d382a202ec09e40338066034c652808d194d034e07a80ef1959009e013811701ae03f46734027999a038c679400f829e007c007814f029642a40a58077004e022e0398028801f01dc013814b00e6053c03783891772052c03b814d00e6009c007806f058e034c19e808a81a7052c03b8073004e01bc6f2814b00ee05340398027001e059407b82c7044a053c03783831a8e2c14090889e804f053c00f8077004e053c0a58073006e0e240ab403781a603a401b80ef17e1034e6798cdd01ea2faa045c14f02960e246f28d4701a500de07680e880672f2c5e480ed179d009e2448487029601cc0a685af0bfe16640138d83006e00cc045403785920b1c40b80370c6d009e0a6814b0c0201cc3128147004e022e137808a828f052c0a686010c4a296400d8487091211e403a82dd025209fa08bcccd198e03b466940e381c63372063c0c710f5041e0a4815101ca0fbc53340eb870a0e0c2c981168023004432b40e999ce02345f240a78676029a070c5cf022102a607080e919f6040c668401182c6004471d4039988e035c629400f84de0b24051400b8016041c6bd400b81d6122c00c845b02a2051c054852d001e0db401c8009001503ae3db836908de0dac2c982ed00cd0116022817481bb04cc20b851d027900d601a80dd006a03ac5eb80d717c103ae01a80ef01fe330a022c0eb010a0112075c17901ce03ac662417982f2332a0bfc10119cd037e07180df19f505f60788cd282f3037c66c404582ea03c40808cc08017051c02280a900162dca0bbc111019607620bac1751992330c0768cce82eb05d466b80e319d905d606b80fd19bd02fe82a8e22806702fc0194171a17600ca09bc1370065044e0898032808b0114019405d80ba00ca08dc11b00650196032803282df2d2c019416d8f9600ca0b5cacb006505a656680328027004c0194011802200ca0b3cc670065058e523803282c32b04019415f95ca00ca0aeca2d00650566522803282ab20f401941539aaa00ca0a8c56b0065053e2768032829b13ec019414b89f200ca0a4c4f50065051e2a18032828b13fc01941438ada00ca0a0c441006504f62c580328273161c01941358a9200ca099c545006503e607c8032805b006c00b8157005a3bd41128280825709bc16480808253160c019412794f600ca063c00d018d048e2e78d7080bf017c019406180c219a443a40ab87ca02aa08fc03300ce10b402e411582c600ca088c5ab0bf1043e02b8790821b1ffc0864107801235a207cc0e101d22a1c0818cfa81d302640848cd281c304a45f740dd81f6039c0758bd2819716ac69b40a98152032c5b8809914d9032e07d808514e902a60548a708053020c01440c9989a129467540c796fa16ac1a18d37018e1d62057cb47021d00ae0578cd100562fba063c5cf168617e205fc54309f2122423c848720d902c617088ee80f7173c03d40af825603cc0848cc6805700ac67140778b1200ca01ac03519922f540798cc0806b01dc084803480ef2f7c06f8be680831c542858040801f164c03b800f070d01d603a82c881532db40468b788117022c5e88cb101de02346558e15197102966668beb020633ca051c0a5014603fc07e8bce814b327c5e581031959028e5e3808d1941022e5e88ca301fe32c2044ccf517e6341407790a919d1020e04180d701de2f72041cbe501fe331a03bc59506ca0fd2036ccfb011a33c2034c06919a233c407f8bee80d301a466680fb17b901a6075810917d50176093814101e603d467d4029999a2fac0158cdc803f00cc0b0885f000601a43128003006601a40148ac110c61abc3d6880915ca135452286c310e2058400f818505f636c4057401f8006151400d8ae509aa29143618d9f0c9a192456083390ada18840b08163068e187456481230b3e36e400f8b0706122be2014c00300d2188443c887b005221c436386ff0066058402e8707023e01b202ec871005221ec02e803302c621941988d2b10b901762738032805300cc0b0885f00d2022443b803302c601dc014887b0662000c034856501060ccc15e901905ae243c14d810500b9020e03b802910f60cc4019856502c2058c6d8805d90ba0174703407790f60cc4034803310e215940b081630612163405481bd057e1c1c16f82091b6203240658e070f5615040708d19172e0992014c87b0662000c034803310e215940b0844502c6151456684fb0a3600a40de87070fc6))) (q (q (ReplayFast.packedGroup 6 0x4400e85af005a313407380ef18ae2ebc6de8127000d00b600e8011000a311c21680259af642a4004812720ed00760088005188e316c04680ed175e2cfc6264011800a311c216801100660d8400e8c5b004a2ebc08e8c4d083a3014052841b18ba07ec0d18c42804b00740dd8c5a803b001462383bb189a00740028c47002205ac0a180ea800b0094002834f085a03fc01c8e37175d00960028025078a313420d8c5d001a39c2012c025000600cc002834f085a05ac01a8143154e03ac602841f18b90096001800507ba0f240b58c4d028603ac00ec41b18b90016012801d0009009662d802d17ed00763348c5a800b000c00e8c5b0b4610b401e83f7000a1fec6a8810b004a30c40188c05083a0164626403190ea1894018401d885a00f462d8baf000600741fb8daf18120012016c66900fd0046001836107720f4c1e883cb0f0e04a40a58ae715d2013c001801108ca00b2008c52307a2316c1dc8c4d0b86000c1fb83cb18a6106c62e81290272052c05d8ae70d06119c630859b0b3a19fc0088c5f0cc21684380810d0009010e0b58002807f01dc62b4017894e128462b4015802e005407880f514e1005e5bc8a7501e62d7200acb59013229a2003c18510e10006003854f005a005c00080150166077a00ac017000200b4059801500cd001e00f8007006705040214007800e00b4000801f02a202f452f84cf016a041443a80c7005f09dc42f4007802e00b40008006805b01dc017802d003500be00d854f0306018a00dc01b002e000401b402181260b1c019401b801e003400b8001004200fc0598015003602d402590771c2603042ea85cf005e2602025c017000200fc05980150051006e01f80150166003400b80010036173c7098028803700fc00a800d0096384c2e885d5001e37fc023815100fa008400b801b011e066c163807505d2036c13f404b807e00540598021002e000402580d91ed9012e4c0804b01de03fc0d08c868097012c5d881971775012e20d80d717b500fe2a7800d0c0200b605d801e8043003401086010176007c2a74021801e005c00080b3002a3ab40144017804200b405a8017027500b60168017804201cc00a803b0cea043c312861d1d8e005a016c02d004200fc05f4047801a038a01fc1150275005600985ed0be60052017c831032e124c606841f191100b601680bb00e500b60a8803b026604f2010c02d005e0004010803b00e603340358fb507a60d8410080550c962adc01f80438266034a01fc20110e200fc0538b48807f0184038402d80e6000401d802107be02ec00f8021007e00b40298913002d00b601d8073000200841ef803f001a010c163833b0059010e01f8201025e00844138f95026216dc3128a57156e0d0402f403f824a01cc000803b00420f7c006813300ae38a40b6851d0086011c025803f05b22a4430e862b013500fe0998073000200ec01083df00ae012c00682c9017638a40b685290a3a3f2c0b2815b007e39fc14a809f051d012e16a83411f960592023c057093a244c023826714c216cc548827920b9011e0668bab058e0cec1458090808700ec02b8e2902da033424e8913024a01cc000802107be003c0068e7903e607e401f8e8300860b1c0c38f6d0135010e29482670b66392c35b80930c42020443a403f801a04ac0c18874804300ec02180208077050403940218b5600ec01f820100a2175419d8020807f07840b6851d00e60f740b5403b8c962adc091400780ce050408f400181c2012c003803b007e00040f283b9028205ac032804680970384003803b007e00040a0804b009a0f1c023404d82a614740b5404b828204cc0698e40807f174c1dd815307de17d4737403b800e03840a0803b07760f1406e403b807e0382003c05901c2001c01f80010076050405d8e41008d00fe0a080490cea17640c1853880770004070816b00ca028200acf6d0bf5001e07083c50002001c032816a800f38dc0504001800e2964070807906fe001c07080e900760d8c7ba8a59168a3a141238001166a189458a834b02ca169c09d400781c203a401d8141015a0dfc00a8913000d00562c9837b06fe2d5c2f085dd0bb200341e3801502f63c9c0a08675009a012a00ac13102a60fc4291801b0c4a00fc16482c702e62cd41438c63002900fe0ac8a3910e2030c23580b5007e21d404a805b0d8e28fa056c0e1028202b45fd40e98282174c1dd85b10b3e02b61f7813102d900ee10380ad00760382056c0e1078e02ec056403b8282001c01d8bb881c303a482d80e11ada055a074c0e11ada005a071c00f0a09038685485d302a203842d880e281c317fc07085fc81c738dc6b680a0810f3b846f281510279011e43a8087120a19a402340e1801a02f201ac3e1006903260648ce28197032c070816281bf174c08840d18166049c00f40bf803e059205bc44b016702cc001400b800e002c03340af883e305a04ec41b084a3062024c04902c2000c031c625113d013e13f83708093000c00f80bb02bd004e00980b700920af40b385b302250126024811902d2033c0b2809d0005012605b85f70092003408c80bf026a034c09e851d0006013c50880af01a2057435f859b045a14e419d806300ce0334578406380ca0e2c03182a081a32d1c37040af801a0aec05740b790f602fc08c8135016e034c43888671da6) (ReplayFast.packedGroup 5 0x2400f887b02a204f426a886110ee217c43c886f10ce0ca434782af0d920102000c00f0002022c00f4001801e1c1c00880030c4218e40008613003d0046068800f81ee000a004c0130039001e00380b50311001e0088007056602c2003c0111b1e02cc02480c5028604f400680471b4e001c043816301260b1c03980090cda028a004c049018a00440598d8f028604f400680471b4e001c04381631cb600240078832800f024c163804900e602cc0108007012e19347094011803e000c019807302a202f405980c51d9200145d68c25097a03bc611400b801a005c005801100ce00640224011801a005c0058011004e006653b8004802310b40058017001a0172005c00b1a8e0012005c073002e003400d800b02a204cc09e8019000a03e426084010a5a00445c2400b8896002a00bc01d0c0e00c40068073002d0076039801b801a02cc00b4007800e329404e8cae800f04b40578ca8800b01cc0028077000e179401b801b00462fac07e8bdd0bca00dc00e8ead1ada28d2011c08d0206333400e8ead036a31e200ec1270705006e00385e5006e00142f0801b011a06a4648401b8bca00dc2f0859b17d603f45ee801b1b0628d2003c01d17e22fac002800d004604440038be504d62eb420f866d17e5001e00e8bf1000a0034001802302222a045f5801906e6001c014808280472fac2e785d31c3500760028019003a2dd467980230006009466e802b0b36006a015c00d102a001c014c1510171008e002800d0052174c00180010b2e17fa00ec005003a008c006802901be174c07f826b183e107c3368cd4804700140778025001a068464585d51c25007600180ff00f600dc002801d034e3994615841f011100765c9803700320544258827e800b001400bc1df00d2005c00e802319e603ec5f84023813202145f5401d83be01a400b806d17dd005e8548151024e04f409987b6800b0014054840d016d00465408099172500160088373005602cc002801d10e2005c52f8d00803b2e14059815102ee133c71880d50e42008a002c01106e602cc00284a3003a21c2008c0b3002200b400ec271099d004600880091af9004600e801080630004225401da0ee02cc00e8171005b21c452f80c8803b35a483b840100323a84854811b0ed22a02008c0b3089602cc01580df215205440728000800b2ba4573800518a602cc00181410022316c00e8c4d0ba635f406f8e37215200240068baf02a2041c5568c57021241dc623401d800a314c0018141003a2ebc079803e803b0014629803b000500460028c53007e00146298003028204040788099188e31340f28bae800b000c0028c47085a)) (q (ReplayFast.packedGroup 2 0x40038009019602d40ac873f0266003c09e801f000a131c7f684c301560054755400f803e056425f8004801b00140828276801721a40008875016a002c082802e8017007c01980048013001c00680430015001e0a8801f0002033c0a1806e8003000c312800f0006188405a81330022001c0b080b30002) (ReplayFast.packedGroup 1 0x6000427b800510d2001c6d3801e800f007c05a887b0066000443a800d10bd0016005886910f60014019801e800b))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24957 : (runProg 6 (evenMask 217) (s24957,get4 s24957 0) p24957).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.H3 := by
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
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
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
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
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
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
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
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
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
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
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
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
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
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
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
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
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5919 := (m.poolC false [34] [12, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [54] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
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
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6165 := (m.poolC false [6, 63] [12] 0 0 (by decide))
  have Z6167 := (m.poolC false [6, 63] [60] 0 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6649 := (m.poolC false [43, 63] [12] 0 0 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 63] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h8 h12 h24 h64 h72 h76 h80 h84 h88 h103 h118 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u54 := (R u118 Z2734 118)
  have u17 := (R (R (R (R Z3973 u8 8) u12 12) u72 72) u76 76)
  have u81 := (R (R (R (R Z3974 u8 8) u12 12) u72 72) u76 76)
  have u33 := (R (R (R (R Z3975 u8 8) u12 12) u72 72) u76 76)
  have u97 := (R (R (R (R Z3976 u8 8) u12 12) u72 72) u76 76)
  have u20 := (R (R (R (R (R Z4735 u8 8) u12 12) u72 72) u76 76) u84 84)
  have u39 := (R (R (R (R (R Z4743 u8 8) u12 12) u72 72) u76 76) u103 103)
  have good : Claims4 f s24957 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3706,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z1197 u88 88),Z5453,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1951,(R (R Z7036 u64 64) u128 128),Z1951,Z1951⟩,(R Z2679 u84 84)⟩,⟨⟨(R u65 Z226 65),(R (R Z4756 u8 8) u72 72),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1388,(R (R Z6026 u64 64) u128 128),Z1388,Z1388⟩,⟨Z2171,(R (R Z7556 u64 64) u128 128),Z2171,Z2171⟩,(R u113 Z2928 113)⟩,⟨⟨(R Z509 u76 76),(R (R Z4874 u8 8) u72 72),(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R u29 Z1507 29),(R (R Z6400 u64 64) u128 128),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R Z2290 u76 76),(R (R Z7832 u64 64) u128 128),(R Z2290 u76 76),(R Z2290 u76 76)⟩,Z3054⟩,⟨⟨(R u20 Z941 20),(R (R Z4981 u12 12) u76 76),(R u20 Z941 20),(R u20 Z941 20)⟩,⟨Z1811,Z6648,Z1811,Z1811⟩,(R (R Z2461 u16 16) u64 64),Z3353⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3763,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u29 Z1266 29),Z5614,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R u39 Z1989 39),Z7138,(R u39 Z1989 39),(R u39 Z1989 39)⟩,(R u118 Z2774 118)⟩,⟨⟨Z291,(R (R Z4802 u8 8) u72 72),Z291,Z291⟩,⟨Z1412,Z6118,Z1412,Z1412⟩,⟨Z2197,Z7691,Z2197,Z2197⟩,Z2982⟩,⟨⟨(R Z562 u76 76),(R (R Z4906 u12 12) u76 76),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u29 Z1555 29),(R (R Z6446 u64 64) u128 128),(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R u109 Z2321 109),Z3087⟩,⟨⟨(R u24 (R u20 Z995 20) 24),(R (R Z5003 u12 12) u76 76),(R u24 (R u20 Z995 20) 24),(R u24 (R u20 Z995 20) 24)⟩,⟨Z1828,Z6704,Z1828,Z1828⟩,(R u49 Z2524 49),Z3454⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3866,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1327,Z5842,Z1327,Z1327⟩,⟨Z2067,Z7311,Z2067,Z2067⟩,(R u39 Z2797 39)⟩,⟨⟨(R (R Z348 u72 72) u103 103),(R (R Z4824 u8 8) u72 72),(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨(R (R Z1460 u76 76) u84 84),Z6208,(R (R Z1460 u76 76) u84 84),(R (R Z1460 u76 76) u84 84)⟩,⟨Z2230,Z7733,Z2230,Z2230⟩,Z2998⟩,⟨⟨(R u80 Z710 80),(R (R Z4926 u12 12) u76 76),(R u80 Z710 80),(R u80 Z710 80)⟩,⟨(R u93 Z1593 93),(R (R Z6532 u64 64) u128 128),(R u93 Z1593 93),(R u93 Z1593 93)⟩,(R u45 Z2339 45),(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R u29 Z1044 29),(R (R Z5026 u12 12) u76 76),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1850,Z6812,Z1850,Z1850⟩,(R u49 Z2576 49),Z3540⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R (R (R Z4736 u8 8) u12 12) u72 72) u76 76),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1354,Z5986,Z1354,Z1354⟩,⟨(R u109 Z2121 109),(R (R Z7397 u64 64) u128 128),(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z2840⟩,⟨⟨Z459,(R (R Z4848 u8 8) u72 72),Z459,Z459⟩,⟨(R u93 Z1490 93),Z6278,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2253,Z7778,Z2253,Z2253⟩,Z3034⟩,⟨⟨(R u80 Z813 80),(R (R Z4960 u12 12) u76 76),(R u80 Z813 80),(R u80 Z813 80)⟩,⟨Z1750,Z6586,Z1750,Z1750⟩,(R u45 Z2394 45),Z3263⟩,⟨⟨(R u24 Z1151 24),(R (R Z5055 u12 12) u76 76),(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨Z1866,Z6849,Z1866,Z1866⟩,(R u113 Z2617 113),Z3619⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3719,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u24 (R u20 Z1202 20) 24),Z5498,(R u24 (R u20 Z1202 20) 24),(R u24 (R u20 Z1202 20) 24)⟩,⟨Z1957,Z7091,Z1957,Z1957⟩,(R u118 (R u113 Z2714 113) 118)⟩,⟨⟨Z244,(R (R Z4767 u8 8) u72 72),Z244,Z244⟩,⟨Z1393,Z6046,Z1393,Z1393⟩,⟨Z2177,Z7601,Z2177,Z2177⟩,Z2942⟩,⟨⟨(R Z533 u12 12),(R (R Z4886 u8 8) u72 72),(R Z533 u12 12),(R Z533 u12 12)⟩,⟨(R u93 Z1527 93),Z6412,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R Z2294 u76 76),(R (R Z7842 u64 64) u128 128),(R Z2294 u76 76),(R Z2294 u76 76)⟩,Z3061⟩,⟨⟨Z981,(R (R Z4989 u12 12) u76 76),Z981,Z981⟩,⟨(R Z1815 u97 97),(R (R Z6652 u64 64) u128 128),(R Z1815 u97 97),(R Z1815 u97 97)⟩,(R u80 Z2479 80),Z3373⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3774,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u93 Z1287 93),Z5661,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u39 Z2002 39),(R (R Z7157 u64 64) u128 128),(R u39 Z2002 39),(R u39 Z2002 39)⟩,(R u118 Z2778 118)⟩,⟨⟨(R Z295 u72 72),(R (R Z4810 u8 8) u72 72),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1417,Z6146,Z1417,Z1417⟩,⟨Z2210,Z7701,Z2210,Z2210⟩,Z2986⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4911 u12 12) u76 76),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1565 29),Z6498,(R u29 Z1565 29),(R u29 Z1565 29)⟩,(R u109 Z2325 109),Z3094⟩,⟨⟨(R u20 Z999 20),(R (R Z5009 u12 12) u76 76),(R u20 Z999 20),(R u20 Z999 20)⟩,⟨Z1832,Z6735,Z1832,Z1832⟩,(R u49 Z2532 49),Z3460⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3875,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1336,Z5860,Z1336,Z1336⟩,⟨(R (R Z2078 u72 72) u103 103),Z7362,(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,Z2815⟩,⟨⟨(R Z352 u103 103),(R (R Z4831 u8 8) u72 72),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R (R Z1465 u76 76) u84 84),Z6220,(R (R Z1465 u76 76) u84 84),(R (R Z1465 u76 76) u84 84)⟩,⟨Z2236,Z7741,Z2236,Z2236⟩,Z3006⟩,⟨⟨(R Z746 u16 16),(R (R Z4931 u12 12) u76 76),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R (R Z1629 u16 16) u64 64),Z6546,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,(R u109 Z2359 109),(R (R Z3182 u54 54) u64 64)⟩,⟨⟨(R u93 Z1082 93),(R (R Z5038 u12 12) u76 76),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1854,Z6830,Z1854,Z1854⟩,(R u49 Z2588 49),Z3564⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u12 12),(R (R (R (R Z4740 u8 8) u12 12) u72 72) u76 76),(R (R Z163 u8 8) u12 12),(R (R Z163 u8 8) u12 12)⟩,⟨Z1358,Z5994,Z1358,Z1358⟩,⟨Z2136,Z7495,Z2136,Z2136⟩,(R u24 Z2859 24)⟩,⟨⟨(R Z480 u12 12),(R (R Z4855 u8 8) u72 72),(R Z480 u12 12),(R Z480 u12 12)⟩,⟨(R u93 Z1494 93),(R (R Z6292 u64 64) u128 128),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R Z2266 u12 12),(R (R Z7793 u64 64) u128 128),(R Z2266 u12 12),(R Z2266 u12 12)⟩,Z3041⟩,⟨⟨(R u80 (R Z826 u76 76) 80),(R (R Z4965 u12 12) u76 76),(R u80 (R Z826 u76 76) 80),(R u80 (R Z826 u76 76) 80)⟩,⟨(R Z1759 u97 97),(R (R Z6598 u64 64) u128 128),(R Z1759 u97 97),(R Z1759 u97 97)⟩,(R u45 Z2398 45),Z3323⟩,⟨⟨(R u24 Z1155 24),Z5148,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z1870,Z6857,Z1870,Z1870⟩,Z2649,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3735,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u24 (R u20 Z1208 20) 24),Z5547,(R u24 (R u20 Z1208 20) 24),(R u24 (R u20 Z1208 20) 24)⟩,⟨(R u118 Z1966 118),Z7101,(R u118 Z1966 118),(R u118 Z1966 118)⟩,(R u118 Z2763 118)⟩,⟨⟨Z267,(R (R Z4775 u8 8) u72 72),Z267,Z267⟩,⟨Z1402,Z6066,Z1402,Z1402⟩,⟨Z2182,(R (R Z7611 u64 64) u128 128),Z2182,Z2182⟩,Z2959⟩,⟨⟨Z550,(R (R Z4891 u8 8) u72 72),Z550,Z550⟩,⟨(R u93 Z1531 93),Z6422,(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R u109 Z2313 109),Z3068⟩,⟨⟨(R (R Z985 u81 81) u84 84),(R (R Z4993 u12 12) u76 76),(R (R Z985 u81 81) u84 84),(R (R Z985 u81 81) u84 84)⟩,⟨Z1820,Z6668,Z1820,Z1820⟩,(R u49 (R (R Z2505 u17 17) u33 33) 49),Z3417⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3823,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1304 u81 81),Z5780,(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨(R u39 Z2032 39),(R (R Z7187 u64 64) u128 128),(R u39 Z2032 39),(R u39 Z2032 39)⟩,(R u118 Z2782 118)⟩,⟨⟨Z300,(R (R Z4814 u8 8) u72 72),Z300,Z300⟩,⟨(R u20 Z1424 20),(R (R Z6167 u64 64) u128 128),(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨Z2217,(R (R Z7711 u64 64) u128 128),Z2217,Z2217⟩,Z2990⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4917 u12 12) u76 76),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1569 29),Z6508,(R u29 Z1569 29),(R u29 Z1569 29)⟩,(R u45 Z2331 45),(R Z3101 u128 128)⟩,⟨⟨(R u20 Z1003 20),(R (R Z5015 u12 12) u76 76),(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨Z1836,Z6797,Z1836,Z1836⟩,(R u113 Z2552 113),Z3465⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3880,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1344,Z5960,Z1344,Z1344⟩,⟨(R Z2082 u72 72),Z7375,(R Z2082 u72 72),(R Z2082 u72 72)⟩,Z2822⟩,⟨⟨(R u1 Z420 1),(R (R Z4838 u8 8) u72 72),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u29 Z1477 29),Z6244,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2240,(R (R Z7753 u64 64) u128 128),Z2240,Z2240⟩,Z3023⟩,⟨⟨(R u80 Z755 80),(R (R Z4936 u12 12) u76 76),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨Z1723,Z6564,Z1723,Z1723⟩,(R u109 Z2363 109),(R Z3234 u64 64)⟩,⟨⟨(R u24 Z1107 24),(R (R Z5043 u12 12) u76 76),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1858,(R (R Z6838 u64 64) u128 128),Z1858,Z1858⟩,(R u113 Z2603 113),Z3589⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R (R (R (R Z4745 u8 8) u12 12) u72 72) u76 76),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1368,Z6002,Z1368,Z1368⟩,⟨Z2152,Z7516,Z2152,Z2152⟩,Z2872⟩,⟨⟨Z495,(R (R Z4861 u8 8) u72 72),Z495,Z495⟩,⟨(R u93 Z1498 93),Z6362,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨Z2271,(R (R Z7802 u64 64) u128 128),Z2271,Z2271⟩,Z3045⟩,⟨⟨(R Z908 u17 17),(R (R Z4970 u12 12) u76 76),(R Z908 u17 17),(R Z908 u17 17)⟩,⟨(R Z1763 u97 97),Z6606,(R Z1763 u97 97),(R Z1763 u97 97)⟩,(R u109 Z2420 109),Z3328⟩,⟨⟨Z1174,Z5176,Z1174,Z1174⟩,⟨(R u109 Z1906 109),(R (R Z6873 u64 64) u128 128),(R u109 Z1906 109),(R u109 Z1906 109)⟩,Z2665,Z3647⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3758,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u24 Z1216 24),Z5568,(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨(R u39 Z1978 39),Z7120,(R u39 Z1978 39),(R u39 Z1978 39)⟩,(R u118 Z2770 118)⟩,⟨⟨(R Z273 u8 8),(R (R Z4781 u8 8) u72 72),(R Z273 u8 8),(R Z273 u8 8)⟩,⟨Z1408,Z6086,Z1408,Z1408⟩,⟨Z2186,(R (R Z7629 u64 64) u128 128),Z2186,Z2186⟩,Z2975⟩,⟨⟨Z557,(R (R Z4901 u8 8) u72 72),Z557,Z557⟩,⟨(R u93 Z1535 93),Z6434,(R u93 Z1535 93),(R u93 Z1535 93)⟩,(R u109 Z2317 109),Z3080⟩,⟨⟨(R u20 Z991 20),(R (R Z4999 u12 12) u76 76),(R u20 Z991 20),(R u20 Z991 20)⟩,⟨Z1824,Z6692,Z1824,Z1824⟩,(R u113 Z2511 113),Z3424⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3855,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1317,Z5787,Z1317,Z1317⟩,⟨Z2041,(R (R Z7271 u64 64) u128 128),Z2041,Z2041⟩,(R u118 Z2786 118)⟩,⟨⟨(R Z321 u8 8),(R (R Z4819 u8 8) u72 72),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1440,Z6184,Z1440,Z1440⟩,⟨Z2222,(R (R Z7722 u64 64) u128 128),Z2222,Z2222⟩,Z2994⟩,⟨⟨(R Z694 u16 16),(R (R Z4922 u12 12) u76 76),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1583 93),Z6520,(R u93 Z1583 93),(R u93 Z1583 93)⟩,(R u45 Z2335 45),(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨(R u24 (R u20 Z1007 20) 24),(R (R Z5020 u12 12) u76 76),(R u24 (R u20 Z1007 20) 24),(R u24 (R u20 Z1007 20) 24)⟩,⟨Z1846,Z6807,Z1846,Z1846⟩,(R u113 Z2556 113),Z3498⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3885,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1348,Z5974,Z1348,Z1348⟩,⟨(R Z2107 u33 33),Z7386,(R Z2107 u33 33),(R Z2107 u33 33)⟩,(R Z2836 u103 103)⟩,⟨⟨(R u65 Z446 65),(R (R Z4843 u8 8) u72 72),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u93 Z1486 93),Z6260,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2244,Z7770,Z2244,Z2244⟩,Z3030⟩,⟨⟨Z768,(R (R Z4955 u12 12) u76 76),Z768,Z768⟩,⟨(R Z1734 u33 33),Z6574,(R Z1734 u33 33),(R Z1734 u33 33)⟩,(R u45 Z2383 45),(R Z3258 u128 128)⟩,⟨⟨(R u118 Z1139 118),(R (R Z5047 u12 12) u76 76),(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨Z1862,Z6842,Z1862,Z1862⟩,(R u113 Z2613 113),Z3613⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R (R (R Z4749 u8 8) u12 12) u72 72) u76 76),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1382,Z6014,Z1382,Z1382⟩,⟨Z2164,(R (R Z7545 u64 64) u128 128),Z2164,Z2164⟩,(R u49 Z2895 49)⟩,⟨⟨Z505,(R (R Z4867 u8 8) u72 72),Z505,Z505⟩,⟨(R u29 Z1503 29),Z6378,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨Z2279,Z7821,Z2279,Z2279⟩,Z3049⟩,⟨⟨(R (R Z930 u81 81) u84 84),(R (R Z4977 u12 12) u76 76),(R (R Z930 u81 81) u84 84),(R (R Z930 u81 81) u84 84)⟩,⟨(R Z1789 u33 33),Z6630,(R Z1789 u33 33),(R Z1789 u33 33)⟩,(R Z2456 u64 64),Z3337⟩,⟨⟨Z1191,Z5427,Z1191,Z1191⟩,⟨Z1937,Z6984,Z1937,Z1937⟩,Z2675,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3710,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z1198 u88 88),Z5464,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u118 Z1953 118),Z7059,(R u118 Z1953 118),(R u118 Z1953 118)⟩,(R Z2680 u84 84)⟩,⟨⟨(R u65 Z227 65),(R (R Z4761 u8 8) u72 72),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1390,(R (R Z6028 u64 64) u128 128),Z1390,Z1390⟩,⟨Z2174,Z7582,Z2174,Z2174⟩,(R u113 Z2933 113)⟩,⟨⟨(R Z511 u76 76),(R (R Z4875 u8 8) u72 72),(R Z511 u76 76),(R Z511 u76 76)⟩,⟨(R u29 Z1508 29),Z6406,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R Z2291 u76 76),Z7838,(R Z2291 u76 76),(R Z2291 u76 76)⟩,Z3055⟩,⟨⟨(R Z962 u17 17),(R (R Z4982 u12 12) u76 76),(R Z962 u17 17),(R Z962 u17 17)⟩,⟨(R (R Z1812 u97 97) u103 103),(R (R Z6649 u64 64) u128 128),(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,(R u80 Z2468 80),Z3355⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3764,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1278 u17 17),Z5640,(R Z1278 u17 17),(R Z1278 u17 17)⟩,⟨(R u39 Z1990 39),(R (R Z7144 u64 64) u128 128),(R u39 Z1990 39),(R u39 Z1990 39)⟩,(R u118 Z2775 118)⟩,⟨⟨Z292,(R (R Z4804 u8 8) u72 72),Z292,Z292⟩,⟨Z1413,Z6126,Z1413,Z1413⟩,⟨Z2198,(R (R Z7696 u64 64) u128 128),Z2198,Z2198⟩,Z2983⟩,⟨⟨(R Z563 u76 76),(R (R Z4907 u12 12) u76 76),(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u29 Z1556 29),(R (R Z6448 u64 64) u128 128),(R u29 Z1556 29),(R u29 Z1556 29)⟩,(R u109 Z2322 109),Z3088⟩,⟨⟨(R u24 (R u20 Z996 20) 24),(R (R Z5005 u12 12) u76 76),(R u24 (R u20 Z996 20) 24),(R u24 (R u20 Z996 20) 24)⟩,⟨Z1829,(R (R Z6708 u64 64) u128 128),Z1829,Z1829⟩,(R u49 Z2525 49),Z3455⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3868,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1330,Z5848,Z1330,Z1330⟩,⟨Z2068,(R (R Z7331 u64 64) u128 128),Z2068,Z2068⟩,(R u39 Z2801 39)⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R (R Z4825 u8 8) u72 72),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R Z1462 u76 76),Z6210,(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨Z2231,Z7734,Z2231,Z2231⟩,Z2999⟩,⟨⟨(R u80 Z712 80),(R (R Z4927 u12 12) u76 76),(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u93 Z1594 93),Z6534,(R u93 Z1594 93),(R u93 Z1594 93)⟩,(R u109 Z2356 109),(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R u93 Z1070 93),(R (R Z5027 u12 12) u76 76),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1851,Z6815,Z1851,Z1851⟩,(R u49 Z2578 49),Z3547⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R (R (R Z4737 u8 8) u12 12) u72 72) u76 76),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1355,Z5988,Z1355,Z1355⟩,⟨(R u109 Z2122 109),Z7490,(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z2846⟩,⟨⟨Z466,(R (R Z4849 u8 8) u72 72),Z466,Z466⟩,⟨(R u93 Z1491 93),Z6284,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2254,(R (R Z7781 u64 64) u128 128),Z2254,Z2254⟩,Z3035⟩,⟨⟨(R u80 Z819 80),(R (R Z4962 u12 12) u76 76),(R u80 Z819 80),(R u80 Z819 80)⟩,⟨Z1751,Z6588,Z1751,Z1751⟩,(R u45 Z2395 45),Z3318⟩,⟨⟨(R u24 Z1152 24),(R (R Z5056 u12 12) u76 76),(R u24 Z1152 24),(R u24 Z1152 24)⟩,⟨Z1867,Z6850,Z1867,Z1867⟩,Z2626,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3726,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u24 Z1203 24),Z5521,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R u118 Z1960 118),(R (R Z7094 u64 64) u128 128),(R u118 Z1960 118),(R u118 Z1960 118)⟩,(R u113 Z2719 113)⟩,⟨⟨Z247,(R (R Z4770 u8 8) u72 72),Z247,Z247⟩,⟨Z1394,Z6050,Z1394,Z1394⟩,⟨Z2178,(R (R Z7604 u64 64) u128 128),Z2178,Z2178⟩,Z2946⟩,⟨⟨(R Z534 u12 12),(R (R Z4887 u8 8) u72 72),(R Z534 u12 12),(R Z534 u12 12)⟩,⟨(R u93 Z1528 93),Z6414,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2297 45),(R (R Z7850 u64 64) u128 128),(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3062⟩,⟨⟨Z982,(R (R Z4990 u12 12) u76 76),Z982,Z982⟩,⟨(R (R Z1817 u97 97) u103 103),Z6658,(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,(R Z2482 u128 128),Z3375⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3793,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u93 Z1292 93),Z5669,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u39 Z2003 39),(R (R Z7162 u64 64) u128 128),(R u39 Z2003 39),(R u39 Z2003 39)⟩,(R u118 Z2779 118)⟩,⟨⟨(R Z296 u72 72),(R (R Z4811 u8 8) u72 72),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R u20 Z1418 20),Z6154,(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨Z2212,(R (R Z7704 u64 64) u128 128),Z2212,Z2212⟩,Z2987⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z4912 u12 12) u76 76),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1566 29),Z6500,(R u29 Z1566 29),(R u29 Z1566 29)⟩,(R u109 Z2326 109),Z3098⟩,⟨⟨(R u24 (R u20 Z1000 20) 24),(R (R Z5010 u12 12) u76 76),(R u24 (R u20 Z1000 20) 24),(R u24 (R u20 Z1000 20) 24)⟩,⟨Z1833,Z6742,Z1833,Z1833⟩,(R u118 (R u113 Z2549 113) 118),Z3462⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3876,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1337,Z5919,Z1337,Z1337⟩,⟨(R (R Z2079 u72 72) u103 103),Z7364,(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,Z2817⟩,⟨⟨Z406,(R (R Z4835 u8 8) u72 72),Z406,Z406⟩,⟨(R u29 Z1468 29),Z6224,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2237,Z7742,Z2237,Z2237⟩,Z3009⟩,⟨⟨(R Z747 u16 16),(R (R Z4933 u12 12) u76 76),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u80 Z1638 80),Z6548,(R u80 Z1638 80),(R u80 Z1638 80)⟩,(R u109 Z2360 109),(R Z3207 u128 128)⟩,⟨⟨(R u93 Z1083 93),(R (R Z5039 u12 12) u76 76),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1855,Z6831,Z1855,Z1855⟩,(R u49 Z2589 49),Z3566⟩⟩,⟨⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),(R (R (R (R Z4741 u8 8) u12 12) u72 72) u76 76),(R (R (R Z188 u72 72) u76 76) u84 84),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨Z1359,Z5996,Z1359,Z1359⟩,⟨Z2145,Z7497,Z2145,Z2145⟩,(R (R Z2861 u54 54) u64 64)⟩,⟨⟨(R Z483 u12 12),(R (R Z4856 u8 8) u72 72),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u93 Z1495 93),Z6350,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R Z2268 u12 12),(R (R Z7796 u64 64) u128 128),(R Z2268 u12 12),(R Z2268 u12 12)⟩,Z3042⟩,⟨⟨(R u80 (R (R Z828 u72 72) u76 76) 80),(R (R Z4966 u12 12) u76 76),(R u80 (R (R Z828 u72 72) u76 76) 80),(R u80 (R (R Z828 u72 72) u76 76) 80)⟩,⟨(R Z1760 u97 97),(R (R Z6600 u64 64) u128 128),(R Z1760 u97 97),(R Z1760 u97 97)⟩,(R u109 Z2409 109),Z3324⟩,⟨⟨(R u24 Z1157 24),Z5154,(R u24 Z1157 24),(R u24 Z1157 24)⟩,⟨Z1871,(R (R Z6862 u64 64) u128 128),Z1871,Z1871⟩,Z2659,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3739,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u24 Z1210 24),Z5550,(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨(R u118 Z1967 118),Z7103,(R u118 Z1967 118),(R u118 Z1967 118)⟩,(R u118 Z2764 118)⟩,⟨⟨(R Z268 u8 8),(R (R Z4777 u8 8) u72 72),(R Z268 u8 8),(R Z268 u8 8)⟩,⟨Z1403,Z6070,Z1403,Z1403⟩,⟨Z2183,Z7612,Z2183,Z2183⟩,Z2962⟩,⟨⟨Z551,(R (R Z4895 u8 8) u72 72),Z551,Z551⟩,⟨(R u93 Z1532 93),Z6424,(R u93 Z1532 93),(R u93 Z1532 93)⟩,(R u109 Z2314 109),Z3072⟩,⟨⟨(R (R Z986 u81 81) u84 84),(R (R Z4995 u12 12) u76 76),(R (R Z986 u81 81) u84 84),(R (R Z986 u81 81) u84 84)⟩,⟨Z1821,(R (R Z6670 u64 64) u128 128),Z1821,Z1821⟩,(R u113 Z2506 113),Z3418⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3826,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1307,Z5783,Z1307,Z1307⟩,⟨(R u39 Z2033 39),(R (R Z7214 u64 64) u128 128),(R u39 Z2033 39),(R u39 Z2033 39)⟩,(R u118 Z2783 118)⟩,⟨⟨(R u39 Z315 39),(R (R Z4815 u8 8) u72 72),(R u39 Z315 39),(R u39 Z315 39)⟩,⟨Z1426,(R (R Z6168 u64 64) u128 128),Z1426,Z1426⟩,⟨Z2218,Z7712,Z2218,Z2218⟩,Z2991⟩,⟨⟨Z671,(R (R Z4918 u12 12) u76 76),Z671,Z671⟩,⟨(R u93 Z1580 93),Z6510,(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R u45 Z2332 45),Z3102⟩,⟨⟨(R u20 Z1004 20),(R (R Z5017 u12 12) u76 76),(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨Z1837,Z6800,Z1837,Z1837⟩,(R u118 (R u113 Z2553 113) 118),Z3467⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3881,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1345,Z5962,Z1345,Z1345⟩,⟨Z2083,(R (R Z7376 u64 64) u128 128),Z2083,Z2083⟩,Z2828⟩,⟨⟨(R u65 Z434 65),(R (R Z4839 u8 8) u72 72),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u29 Z1483 29),Z6250,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨Z2241,(R (R Z7758 u64 64) u128 128),Z2241,Z2241⟩,Z3026⟩,⟨⟨(R u80 Z756 80),(R (R Z4952 u12 12) u76 76),(R u80 Z756 80),(R u80 Z756 80)⟩,⟨Z1729,(R (R Z6566 u64 64) u128 128),Z1729,Z1729⟩,(R u109 Z2364 109),(R Z3235 u64 64)⟩,⟨⟨Z1127,(R (R Z5044 u12 12) u76 76),Z1127,Z1127⟩,⟨Z1859,Z6839,Z1859,Z1859⟩,(R u113 Z2604 113),Z3591⟩⟩,⟨⟨⟨(R (R (R Z192 u72 72) u76 76) u84 84),(R (R (R (R Z4746 u8 8) u12 12) u72 72) u76 76),(R (R (R Z192 u72 72) u76 76) u84 84),(R (R (R Z192 u72 72) u76 76) u84 84)⟩,⟨Z1370,Z6004,Z1370,Z1370⟩,⟨Z2154,(R (R Z7521 u64 64) u128 128),Z2154,Z2154⟩,(R u118 Z2878 118)⟩,⟨⟨Z502,(R (R Z4864 u8 8) u72 72),Z502,Z502⟩,⟨(R u93 Z1499 93),Z6366,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨Z2273,(R (R Z7807 u64 64) u128 128),Z2273,Z2273⟩,Z3046⟩,⟨⟨Z926,(R (R Z4972 u12 12) u76 76),Z926,Z926⟩,⟨Z1765,Z6608,Z1765,Z1765⟩,(R u109 Z2421 109),Z3331⟩,⟨⟨Z1186,Z5180,Z1186,Z1186⟩,⟨(R u109 Z1917 109),(R (R Z6880 u64 64) u128 128),(R u109 Z1917 109),(R u109 Z1917 109)⟩,Z2666,Z3672⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3759,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u24 (R u20 Z1219 20) 24),Z5588,(R u24 (R u20 Z1219 20) 24),(R u24 (R u20 Z1219 20) 24)⟩,⟨(R u39 Z1983 39),Z7124,(R u39 Z1983 39),(R u39 Z1983 39)⟩,(R u118 Z2771 118)⟩,⟨⟨Z281,(R (R Z4782 u8 8) u72 72),Z281,Z281⟩,⟨Z1409,(R (R Z6100 u64 64) u128 128),Z1409,Z1409⟩,⟨Z2187,(R (R Z7631 u64 64) u128 128),Z2187,Z2187⟩,Z2976⟩,⟨⟨(R Z559 u76 76),(R (R Z4902 u8 8) u72 72),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u93 Z1536 93),Z6436,(R u93 Z1536 93),(R u93 Z1536 93)⟩,(R u109 Z2318 109),Z3081⟩,⟨⟨(R u20 Z992 20),(R (R Z5000 u12 12) u76 76),(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1825,Z6694,Z1825,Z1825⟩,(R u113 Z2512 113),Z3427⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3860,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1321,Z5839,Z1321,Z1321⟩,⟨Z2042,(R (R Z7277 u64 64) u128 128),Z2042,Z2042⟩,Z2787⟩,⟨⟨Z340,(R (R Z4820 u8 8) u72 72),Z340,Z340⟩,⟨Z1443,Z6190,Z1443,Z1443⟩,⟨Z2223,(R (R Z7729 u64 64) u128 128),Z2223,Z2223⟩,Z2995⟩,⟨⟨(R Z695 u16 16),(R (R Z4923 u12 12) u76 76),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1590 93),Z6524,(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R u45 Z2336 45),(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨(R u24 (R u20 Z1008 20) 24),(R (R Z5022 u12 12) u76 76),(R u24 (R u20 Z1008 20) 24),(R u24 (R u20 Z1008 20) 24)⟩,⟨Z1847,Z6809,Z1847,Z1847⟩,(R u113 Z2557 113),Z3503⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3886,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1349,Z5976,Z1349,Z1349⟩,⟨(R u109 Z2110 109),(R (R Z7387 u64 64) u128 128),(R u109 Z2110 109),(R u109 Z2110 109)⟩,(R Z2837 u103 103)⟩,⟨⟨(R u65 Z447 65),(R (R Z4845 u8 8) u72 72),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u93 Z1487 93),Z6268,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2245,Z7774,Z2245,Z2245⟩,Z3031⟩,⟨⟨Z776,(R (R Z4956 u12 12) u76 76),Z776,Z776⟩,⟨(R Z1735 u33 33),Z6576,(R Z1735 u33 33),(R Z1735 u33 33)⟩,(R u45 (R u39 Z2384 39) 45),(R Z3259 u128 128)⟩,⟨⟨(R u118 Z1140 118),(R (R Z5051 u12 12) u76 76),(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨Z1863,Z6844,Z1863,Z1863⟩,(R u113 Z2614 113),Z3614⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R (R (R Z4750 u8 8) u12 12) u72 72) u76 76),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1383,Z6016,Z1383,Z1383⟩,⟨Z2165,Z7546,Z2165,Z2165⟩,(R u49 Z2902 49)⟩,⟨⟨(R Z506 u76 76),(R (R Z4869 u8 8) u72 72),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u29 Z1504 29),Z6386,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨Z2280,(R (R Z7822 u64 64) u128 128),Z2280,Z2280⟩,Z3050⟩,⟨⟨(R (R Z931 u81 81) u84 84),(R (R Z4978 u12 12) u76 76),(R (R Z931 u81 81) u84 84),(R (R Z931 u81 81) u84 84)⟩,⟨Z1799,Z6632,Z1799,Z1799⟩,(R (R Z2458 u16 16) u64 64),Z3339⟩,⟨⟨Z1193,Z5430,Z1193,Z1193⟩,⟨(R Z1945 u54 54),(R (R Z6991 u64 64) u128 128),(R Z1945 u54 54),(R Z1945 u54 54)⟩,(R Z2676 u84 84),Z3690⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3715,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z1199 u88 88),Z5492,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z1954,(R (R Z7067 u64 64) u128 128),Z1954,Z1954⟩,(R u118 (R u113 Z2708 113) 118)⟩,⟨⟨(R u65 Z232 65),(R (R Z4765 u8 8) u72 72),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1391,Z6030,Z1391,Z1391⟩,⟨Z2175,(R (R Z7587 u64 64) u128 128),Z2175,Z2175⟩,(R u113 Z2934 113)⟩,⟨⟨Z512,(R (R Z4883 u8 8) u72 72),Z512,Z512⟩,⟨(R u29 Z1509 29),Z6408,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R Z2292 u76 76),(R (R Z7839 u64 64) u128 128),(R Z2292 u76 76),(R Z2292 u76 76)⟩,Z3056⟩,⟨⟨Z979,(R (R Z4984 u12 12) u76 76),Z979,Z979⟩,⟨(R (R Z1813 u97 97) u103 103),(R (R Z6650 u64 64) u128 128),(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,(R u80 Z2470 80),Z3359⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3765,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u93 Z1281 93),Z5653,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u39 Z1996 39),(R (R Z7151 u64 64) u128 128),(R u39 Z1996 39),(R u39 Z1996 39)⟩,(R u118 Z2776 118)⟩,⟨⟨Z293,(R (R Z4806 u8 8) u72 72),Z293,Z293⟩,⟨Z1414,Z6130,Z1414,Z1414⟩,⟨Z2199,Z7697,Z2199,Z2199⟩,Z2984⟩,⟨⟨Z618,(R (R Z4909 u12 12) u76 76),Z618,Z618⟩,⟨(R u29 Z1557 29),Z6494,(R u29 Z1557 29),(R u29 Z1557 29)⟩,(R u109 Z2323 109),Z3092⟩,⟨⟨(R u20 Z997 20),(R (R Z5006 u12 12) u76 76),(R u20 Z997 20),(R u20 Z997 20)⟩,⟨Z1830,(R (R Z6712 u64 64) u128 128),Z1830,Z1830⟩,(R u49 Z2530 49),Z3456⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3873,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1333,Z5851,Z1333,Z1333⟩,⟨Z2070,(R (R Z7352 u64 64) u128 128),Z2070,Z2070⟩,(R u39 Z2803 39)⟩,⟨⟨(R (R Z350 u72 72) u103 103),(R (R Z4826 u8 8) u72 72),(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨(R (R Z1463 u76 76) u84 84),Z6212,(R (R Z1463 u76 76) u84 84),(R (R Z1463 u76 76) u84 84)⟩,⟨Z2232,Z7735,Z2232,Z2232⟩,Z3000⟩,⟨⟨Z722,(R (R Z4928 u12 12) u76 76),Z722,Z722⟩,⟨(R u93 Z1595 93),Z6536,(R u93 Z1595 93),(R u93 Z1595 93)⟩,(R u109 Z2357 109),(R (R Z3179 u54 54) u64 64)⟩,⟨⟨(R u93 Z1076 93),(R (R Z5028 u12 12) u76 76),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1852,(R (R Z6817 u64 64) u128 128),Z1852,Z1852⟩,(R u49 Z2586 49),Z3553⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R (R (R Z4738 u8 8) u12 12) u72 72) u76 76),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1356,Z5990,Z1356,Z1356⟩,⟨(R u109 Z2128 109),Z7492,(R u109 Z2128 109),(R u109 Z2128 109)⟩,(R u24 Z2847 24)⟩,⟨⟨Z469,(R (R Z4850 u8 8) u72 72),Z469,Z469⟩,⟨(R u93 Z1492 93),Z6288,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2259,Z7785,Z2259,Z2259⟩,Z3037⟩,⟨⟨(R u80 (R (R Z824 u72 72) u76 76) 80),(R (R Z4963 u12 12) u76 76),(R u80 (R (R Z824 u72 72) u76 76) 80),(R u80 (R (R Z824 u72 72) u76 76) 80)⟩,⟨Z1755,Z6590,Z1755,Z1755⟩,(R u45 (R u39 Z2396 39) 45),Z3319⟩,⟨⟨(R u24 Z1153 24),Z5100,(R u24 Z1153 24),(R u24 Z1153 24)⟩,⟨Z1868,(R (R Z6855 u64 64) u128 128),Z1868,Z1868⟩,Z2628,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3729,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u24 Z1205 24),Z5526,(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨(R u118 Z1962 118),Z7098,(R u118 Z1962 118),(R u118 Z1962 118)⟩,(R u113 Z2720 113)⟩,⟨⟨Z255,(R (R Z4771 u8 8) u72 72),Z255,Z255⟩,⟨Z1395,Z6052,Z1395,Z1395⟩,⟨Z2179,Z7606,Z2179,Z2179⟩,Z2947⟩,⟨⟨(R Z536 u12 12),(R (R Z4888 u8 8) u72 72),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u93 Z1529 93),Z6416,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 Z2302 45),(R (R Z7852 u64 64) u128 128),(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3066⟩,⟨⟨(R (R Z983 u81 81) u84 84),(R (R Z4991 u12 12) u76 76),(R (R Z983 u81 81) u84 84),(R (R Z983 u81 81) u84 84)⟩,⟨Z1818,Z6660,Z1818,Z1818⟩,(R u49 Z2490 49),Z3382⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3794,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u93 Z1293 93),Z5714,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2030,(R (R Z7169 u64 64) u128 128),Z2030,Z2030⟩,(R u118 Z2780 118)⟩,⟨⟨(R Z297 u72 72),(R (R Z4812 u8 8) u72 72),(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1420,Z6156,Z1420,Z1420⟩,⟨Z2213,Z7706,Z2213,Z2213⟩,Z2988⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4914 u12 12) u76 76),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1567 29),Z6502,(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R u109 Z2328 109),(R Z3099 u128 128)⟩,⟨⟨(R u24 (R u20 Z1001 20) 24),(R (R Z5011 u12 12) u76 76),(R u24 (R u20 Z1001 20) 24),(R u24 (R u20 Z1001 20) 24)⟩,⟨Z1834,(R (R Z6747 u64 64) u128 128),Z1834,Z1834⟩,(R u113 Z2550 113),Z3463⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3878,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1341,Z5939,Z1341,Z1341⟩,⟨(R (R Z2080 u72 72) u103 103),(R (R Z7369 u64 64) u128 128),(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,Z2818⟩,⟨⟨(R u1 Z408 1),(R (R Z4836 u8 8) u72 72),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u29 Z1473 29),(R (R Z6232 u64 64) u128 128),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2238,(R (R Z7747 u64 64) u128 128),Z2238,Z2238⟩,Z3011⟩,⟨⟨(R Z748 u16 16),(R (R Z4934 u12 12) u76 76),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R (R Z1654 u88 88) u128 128),Z6554,(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,(R u109 Z2361 109),Z3211⟩,⟨⟨(R Z1091 u81 81),(R (R Z5040 u12 12) u76 76),(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨Z1856,Z6832,Z1856,Z1856⟩,(R u49 Z2591 49),Z3574⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),(R (R (R (R Z4742 u8 8) u12 12) u72 72) u76 76),(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨Z1360,Z5998,Z1360,Z1360⟩,⟨Z2150,Z7498,Z2150,Z2150⟩,(R u118 Z2867 118)⟩,⟨⟨Z491,(R (R Z4857 u8 8) u72 72),Z491,Z491⟩,⟨(R u93 Z1496 93),Z6352,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨Z2269,Z7797,Z2269,Z2269⟩,Z3043⟩,⟨⟨(R u80 (R (R Z829 u72 72) u76 76) 80),(R (R Z4967 u12 12) u76 76),(R u80 (R (R Z829 u72 72) u76 76) 80),(R u80 (R (R Z829 u72 72) u76 76) 80)⟩,⟨(R Z1761 u97 97),Z6602,(R Z1761 u97 97),(R Z1761 u97 97)⟩,(R u109 Z2411 109),Z3325⟩,⟨⟨(R u24 Z1158 24),Z5158,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R u45 (R u39 Z1873 39) 45),Z6863,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,Z2660,Z3642⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3741,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R u24 (R u20 Z1212 20) 24),Z5552,(R u24 (R u20 Z1212 20) 24),(R u24 (R u20 Z1212 20) 24)⟩,⟨(R u118 Z1969 118),(R (R Z7106 u64 64) u128 128),(R u118 Z1969 118),(R u118 Z1969 118)⟩,(R u118 Z2768 118)⟩,⟨⟨(R Z270 u8 8),(R (R Z4778 u8 8) u72 72),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1406,Z6078,Z1406,Z1406⟩,⟨Z2184,(R (R Z7617 u64 64) u128 128),Z2184,Z2184⟩,Z2965⟩,⟨⟨Z555,(R (R Z4898 u8 8) u72 72),Z555,Z555⟩,⟨(R u93 Z1533 93),Z6426,(R u93 Z1533 93),(R u93 Z1533 93)⟩,(R u109 Z2315 109),(R Z3075 u64 64)⟩,⟨⟨(R Z988 u81 81),(R (R Z4996 u12 12) u76 76),(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1822,(R (R Z6672 u64 64) u128 128),Z1822,Z1822⟩,(R u113 Z2507 113),Z3420⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3830,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1310,Z5785,Z1310,Z1310⟩,⟨(R u39 Z2035 39),(R (R Z7226 u64 64) u128 128),(R u39 Z2035 39),(R u39 Z2035 39)⟩,(R u118 Z2784 118)⟩,⟨⟨Z317,(R (R Z4816 u8 8) u72 72),Z317,Z317⟩,⟨(R u20 Z1428 20),Z6178,(R u20 Z1428 20),(R u20 Z1428 20)⟩,⟨Z2219,(R (R Z7717 u64 64) u128 128),Z2219,Z2219⟩,Z2992⟩,⟨⟨Z688,(R (R Z4919 u12 12) u76 76),Z688,Z688⟩,⟨(R u93 Z1581 93),Z6512,(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R u45 Z2333 45),(R Z3103 u128 128)⟩,⟨⟨(R u20 Z1005 20),(R (R Z5018 u12 12) u76 76),(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨Z1838,Z6803,Z1838,Z1838⟩,(R u118 (R u113 Z2554 113) 118),Z3491⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3882,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1346,Z5964,Z1346,Z1346⟩,⟨(R u45 Z2084 45),Z7377,(R u45 Z2084 45),(R u45 Z2084 45)⟩,Z2831⟩,⟨⟨(R u65 Z440 65),(R (R Z4840 u8 8) u72 72),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u93 Z1484 93),Z6252,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2242,(R (R Z7765 u64 64) u128 128),Z2242,Z2242⟩,Z3028⟩,⟨⟨(R u80 Z758 80),(R (R Z4953 u12 12) u76 76),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨Z1730,(R (R Z6568 u64 64) u128 128),Z1730,Z1730⟩,(R u109 Z2365 109),Z3237⟩,⟨⟨(R u118 Z1128 118),(R (R Z5045 u12 12) u76 76),(R u118 Z1128 118),(R u118 Z1128 118)⟩,⟨Z1860,Z6840,Z1860,Z1860⟩,(R u113 Z2605 113),Z3595⟩⟩,⟨⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),(R (R (R (R Z4747 u8 8) u12 12) u72 72) u76 76),(R (R (R Z193 u72 72) u76 76) u84 84),(R (R (R Z193 u72 72) u76 76) u84 84)⟩,⟨Z1376,Z6006,Z1376,Z1376⟩,⟨Z2156,Z7535,Z2156,Z2156⟩,(R (R Z2891 u88 88) u128 128)⟩,⟨⟨Z503,(R (R Z4865 u8 8) u72 72),Z503,Z503⟩,⟨(R u29 Z1501 29),Z6368,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2274,(R (R Z7814 u64 64) u128 128),Z2274,Z2274⟩,Z3047⟩,⟨⟨Z927,(R (R Z4975 u12 12) u76 76),Z927,Z927⟩,⟨(R u39 Z1770 39),(R (R Z6626 u64 64) u128 128),(R u39 Z1770 39),(R u39 Z1770 39)⟩,(R u109 Z2424 109),Z3333⟩,⟨⟨Z1187,Z5278,Z1187,Z1187⟩,⟨(R (R Z1920 u97 97) u103 103),(R (R Z6882 u64 64) u128 128),(R (R Z1920 u97 97) u103 103),(R (R Z1920 u97 97) u103 103)⟩,Z2668,Z3675⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3760,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u24 (R Z1225 u8 8) 24),Z5598,(R u24 (R Z1225 u8 8) 24),(R u24 (R Z1225 u8 8) 24)⟩,⟨(R u39 Z1984 39),(R (R Z7127 u64 64) u128 128),(R u39 Z1984 39),(R u39 Z1984 39)⟩,(R u118 Z2772 118)⟩,⟨⟨Z282,(R (R Z4783 u8 8) u72 72),Z282,Z282⟩,⟨Z1410,Z6106,Z1410,Z1410⟩,⟨Z2188,Z7688,Z2188,Z2188⟩,Z2978⟩,⟨⟨(R Z560 u76 76),(R (R Z4903 u8 8) u72 72),(R Z560 u76 76),(R Z560 u76 76)⟩,⟨Z1553,Z6440,Z1553,Z1553⟩,(R u109 Z2319 109),Z3082⟩,⟨⟨(R u20 Z993 20),(R (R Z5001 u12 12) u76 76),(R u20 Z993 20),(R u20 Z993 20)⟩,⟨Z1826,Z6696,Z1826,Z1826⟩,(R u113 Z2515 113),Z3451⟩⟩,⟨⟨⟨Z87,Z3861,Z87,Z87⟩,⟨Z1322,Z5840,Z1322,Z1322⟩,⟨Z2044,(R (R Z7282 u64 64) u128 128),Z2044,Z2044⟩,(R u39 Z2795 39)⟩,⟨⟨Z343,(R (R Z4822 u8 8) u72 72),Z343,Z343⟩,⟨Z1446,Z6196,Z1446,Z1446⟩,⟨Z2224,(R (R Z7731 u64 64) u128 128),Z2224,Z2224⟩,Z2996⟩,⟨⟨Z696,(R (R Z4924 u12 12) u76 76),Z696,Z696⟩,⟨(R u93 Z1591 93),Z6528,(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R u45 Z2337 45),(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨(R u20 Z1009 20),(R (R Z5023 u12 12) u76 76),(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨Z1848,Z6810,Z1848,Z1848⟩,(R u113 Z2558 113),Z3506⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R (R (R Z4733 u8 8) u12 12) u72 72) u76 76),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1350,Z5978,Z1350,Z1350⟩,⟨(R u109 Z2115 109),(R (R Z7394 u64 64) u128 128),(R u109 Z2115 109),(R u109 Z2115 109)⟩,(R Z2838 u103 103)⟩,⟨⟨(R u65 Z452 65),(R (R Z4846 u8 8) u72 72),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u93 Z1488 93),Z6270,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2247,(R (R Z7775 u64 64) u128 128),Z2247,Z2247⟩,Z3032⟩,⟨⟨(R u80 Z806 80),(R (R Z4957 u12 12) u76 76),(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R Z1736 u33 33),Z6578,(R Z1736 u33 33),(R Z1736 u33 33)⟩,(R u45 Z2385 45),(R Z3260 u128 128)⟩,⟨⟨(R Z1142 u88 88),(R (R Z5053 u12 12) u76 76),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1864,(R (R Z6847 u64 64) u128 128),Z1864,Z1864⟩,(R u113 Z2615 113),Z3615⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R Z4753 u8 8) u72 72),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1384,Z6020,Z1384,Z1384⟩,⟨Z2166,(R (R Z7551 u64 64) u128 128),Z2166,Z2166⟩,(R u113 Z2921 113)⟩,⟨⟨(R Z507 u76 76),(R (R Z4872 u8 8) u72 72),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R u29 Z1505 29),Z6394,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2282,(R (R Z7829 u64 64) u128 128),Z2282,Z2282⟩,Z3051⟩,⟨⟨(R (R Z932 u81 81) u84 84),(R (R Z4979 u12 12) u76 76),(R (R Z932 u81 81) u84 84),(R (R Z932 u81 81) u84 84)⟩,⟨Z1800,Z6640,Z1800,Z1800⟩,(R (R Z2459 u16 16) u64 64),Z3351⟩,⟨⟨(R Z1195 u88 88),Z5443,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R Z1948 u54 54),(R (R Z7015 u64 64) u128 128),(R Z1948 u54 54),(R Z1948 u54 54)⟩,(R Z2677 u84 84),Z3691⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3716,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z1200,Z5496,Z1200,Z1200⟩,⟨(R u118 Z1956 118),Z7086,(R u118 Z1956 118),(R u118 Z1956 118)⟩,(R u118 (R u113 Z2713 113) 118)⟩,⟨⟨(R u65 Z233 65),(R (R Z4766 u8 8) u72 72),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1392,Z6032,Z1392,Z1392⟩,⟨Z2176,Z7588,Z2176,Z2176⟩,(R u113 Z2939 113)⟩,⟨⟨Z531,(R (R Z4885 u8 8) u72 72),Z531,Z531⟩,⟨(R u29 Z1510 29),Z6410,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R Z2293 u76 76),(R (R Z7841 u64 64) u128 128),(R Z2293 u76 76),(R Z2293 u76 76)⟩,Z3060⟩,⟨⟨Z980,(R (R Z4988 u12 12) u76 76),Z980,Z980⟩,⟨(R (R Z1814 u97 97) u103 103),(R (R Z6651 u64 64) u128 128),(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,(R u80 Z2474 80),Z3372⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3773,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u93 Z1286 93),Z5654,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u39 Z2001 39),Z7154,(R u39 Z2001 39),(R u39 Z2001 39)⟩,(R u118 Z2777 118)⟩,⟨⟨(R Z294 u72 72),(R (R Z4809 u8 8) u72 72),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u20 Z1415 20),Z6136,(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨Z2209,Z7699,Z2209,Z2209⟩,Z2985⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z4910 u12 12) u76 76),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1564 29),Z6496,(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R u109 Z2324 109),Z3093⟩,⟨⟨(R u20 Z998 20),(R (R Z5007 u12 12) u76 76),(R u20 Z998 20),(R u20 Z998 20)⟩,⟨Z1831,Z6723,Z1831,Z1831⟩,(R u49 Z2531 49),Z3458⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3874,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1335,Z5852,Z1335,Z1335⟩,⟨Z2073,(R (R Z7361 u64 64) u128 128),Z2073,Z2073⟩,(R u39 Z2807 39)⟩,⟨⟨(R (R Z351 u72 72) u103 103),(R (R Z4827 u8 8) u72 72),(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨(R (R Z1464 u76 76) u84 84),Z6218,(R (R Z1464 u76 76) u84 84),(R (R Z1464 u76 76) u84 84)⟩,⟨Z2235,(R (R Z7740 u64 64) u128 128),Z2235,Z2235⟩,Z3005⟩,⟨⟨Z724,(R (R Z4930 u12 12) u76 76),Z724,Z724⟩,⟨Z1606,Z6544,Z1606,Z1606⟩,(R u109 Z2358 109),(R Z3181 u64 64)⟩,⟨⟨(R u93 Z1077 93),(R (R Z5036 u12 12) u76 76),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1853,Z6829,Z1853,Z1853⟩,(R u49 Z2587 49),Z3555⟩⟩,⟨⟨⟨Z139,(R (R (R (R Z4739 u8 8) u12 12) u72 72) u76 76),Z139,Z139⟩,⟨Z1357,Z5992,Z1357,Z1357⟩,⟨(R Z2133 u97 97),Z7494,(R Z2133 u97 97),(R Z2133 u97 97)⟩,(R u24 Z2850 24)⟩,⟨⟨Z478,(R (R Z4852 u8 8) u72 72),Z478,Z478⟩,⟨(R u93 Z1493 93),(R (R Z6290 u64 64) u128 128),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2263,(R (R Z7786 u64 64) u128 128),Z2263,Z2263⟩,Z3038⟩,⟨⟨(R u80 (R (R Z825 u72 72) u76 76) 80),(R (R Z4964 u12 12) u76 76),(R u80 (R (R Z825 u72 72) u76 76) 80),(R u80 (R (R Z825 u72 72) u76 76) 80)⟩,⟨Z1756,Z6596,Z1756,Z1756⟩,(R u45 (R u39 Z2397 39) 45),Z3320⟩,⟨⟨(R u24 Z1154 24),Z5137,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z1869,Z6856,Z1869,Z1869⟩,(R u20 Z2646 20),Z3633⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3733,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u24 (R u20 Z1206 20) 24),Z5531,(R u24 (R u20 Z1206 20) 24),(R u24 (R u20 Z1206 20) 24)⟩,⟨Z1963,Z7099,Z1963,Z1963⟩,(R u118 Z2762 118)⟩,⟨⟨Z265,(R (R Z4773 u8 8) u72 72),Z265,Z265⟩,⟨Z1400,Z6058,Z1400,Z1400⟩,⟨Z2180,Z7608,Z2180,Z2180⟩,Z2958⟩,⟨⟨Z538,(R (R Z4890 u8 8) u72 72),Z538,Z538⟩,⟨(R u93 Z1530 93),Z6418,(R u93 Z1530 93),(R u93 Z1530 93)⟩,(R u45 Z2312 45),Z3067⟩,⟨⟨(R (R Z984 u81 81) u84 84),(R (R Z4992 u12 12) u76 76),(R (R Z984 u81 81) u84 84),(R (R Z984 u81 81) u84 84)⟩,⟨Z1819,Z6664,Z1819,Z1819⟩,(R u49 Z2492 49),Z3413⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3799,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u93 Z1299 93),Z5768,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u39 Z2031 39),(R (R Z7171 u64 64) u128 128),(R u39 Z2031 39),(R u39 Z2031 39)⟩,(R u118 Z2781 118)⟩,⟨⟨(R Z299 u72 72),(R (R Z4813 u8 8) u72 72),(R Z299 u72 72),(R Z299 u72 72)⟩,⟨(R u20 Z1422 20),(R (R Z6165 u64 64) u128 128),(R u20 Z1422 20),(R u20 Z1422 20)⟩,⟨Z2214,Z7708,Z2214,Z2214⟩,Z2989⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4915 u12 12) u76 76),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1568 29),Z6506,(R u29 Z1568 29),(R u29 Z1568 29)⟩,(R u45 Z2330 45),(R Z3100 u128 128)⟩,⟨⟨(R u24 (R u20 Z1002 20) 24),(R (R Z5014 u12 12) u76 76),(R u24 (R u20 Z1002 20) 24),(R u24 (R u20 Z1002 20) 24)⟩,⟨Z1835,(R (R Z6778 u64 64) u128 128),Z1835,Z1835⟩,(R u113 Z2551 113),Z3464⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3879,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1343,Z5954,Z1343,Z1343⟩,⟨(R (R Z2081 u72 72) u103 103),Z7370,(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,Z2820⟩,⟨⟨(R u1 Z415 1),(R (R Z4837 u8 8) u72 72),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u29 Z1475 29),Z6242,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨Z2239,Z7748,Z2239,Z2239⟩,Z3018⟩,⟨⟨Z750,(R (R Z4935 u12 12) u76 76),Z750,Z750⟩,⟨Z1712,Z6560,Z1712,Z1712⟩,(R u109 Z2362 109),(R Z3232 u64 64)⟩,⟨⟨Z1095,(R (R Z5041 u12 12) u76 76),Z1095,Z1095⟩,⟨Z1857,Z6833,Z1857,Z1857⟩,(R u113 Z2602 113),Z3575⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u84 84),(R (R (R (R Z4744 u8 8) u12 12) u72 72) u76 76),(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨Z1363,Z6000,Z1363,Z1363⟩,⟨Z2151,(R (R Z7500 u64 64) u128 128),Z2151,Z2151⟩,(R u118 Z2869 118)⟩,⟨⟨Z492,(R (R Z4858 u8 8) u72 72),Z492,Z492⟩,⟨(R u93 Z1497 93),Z6358,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨Z2270,Z7801,Z2270,Z2270⟩,Z3044⟩,⟨⟨(R u20 Z894 20),(R (R Z4968 u12 12) u76 76),(R u20 Z894 20),(R u20 Z894 20)⟩,⟨(R Z1762 u97 97),Z6604,(R Z1762 u97 97),(R Z1762 u97 97)⟩,(R u109 Z2412 109),Z3326⟩,⟨⟨Z1167,Z5174,Z1167,Z1167⟩,⟨(R u109 Z1905 109),(R (R Z6868 u64 64) u128 128),(R u109 Z1905 109),(R u109 Z1905 109)⟩,Z2662,Z3644⟩⟩⟩,⟨⟨⟨⟨Z35,Z3756,Z35,Z35⟩,⟨(R u24 (R u20 Z1214 20) 24),Z5557,(R u24 (R u20 Z1214 20) 24),(R u24 (R u20 Z1214 20) 24)⟩,⟨Z1972,Z7119,Z1972,Z1972⟩,(R u118 Z2769 118)⟩,⟨⟨(R Z271 u8 8),(R (R Z4780 u8 8) u72 72),(R Z271 u8 8),(R Z271 u8 8)⟩,⟨Z1407,Z6080,Z1407,Z1407⟩,⟨Z2185,(R (R Z7622 u64 64) u128 128),Z2185,Z2185⟩,Z2973⟩,⟨⟨Z556,(R (R Z4900 u8 8) u72 72),Z556,Z556⟩,⟨(R u93 Z1534 93),Z6428,(R u93 Z1534 93),(R u93 Z1534 93)⟩,(R u109 Z2316 109),(R Z3077 u64 64)⟩,⟨⟨(R u24 (R u20 Z990 20) 24),(R (R Z4998 u12 12) u76 76),(R u24 (R u20 Z990 20) 24),(R u24 (R u20 Z990 20) 24)⟩,⟨Z1823,Z6690,Z1823,Z1823⟩,(R u113 Z2508 113),Z3422⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3854,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1311,Z5786,Z1311,Z1311⟩,⟨(R u39 Z2038 39),(R (R Z7247 u64 64) u128 128),(R u39 Z2038 39),(R u39 Z2038 39)⟩,(R u118 Z2785 118)⟩,⟨⟨(R u39 Z320 39),(R (R Z4817 u8 8) u72 72),(R u39 Z320 39),(R u39 Z320 39)⟩,⟨(R u20 Z1431 20),Z6182,(R u20 Z1431 20),(R u20 Z1431 20)⟩,⟨Z2220,Z7719,Z2220,Z2220⟩,Z2993⟩,⟨⟨(R Z693 u16 16),(R (R Z4920 u12 12) u76 76),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u93 Z1582 93),Z6518,(R u93 Z1582 93),(R u93 Z1582 93)⟩,(R u45 Z2334 45),(R Z3104 u128 128)⟩,⟨⟨(R u24 (R u20 Z1006 20) 24),(R (R Z5019 u12 12) u76 76),(R u24 (R u20 Z1006 20) 24),(R u24 (R u20 Z1006 20) 24)⟩,⟨Z1845,(R (R Z6805 u64 64) u128 128),Z1845,Z1845⟩,(R u118 (R u113 Z2555 113) 118),Z3495⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3883,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1347,Z5968,Z1347,Z1347⟩,⟨(R u45 Z2090 45),(R (R Z7382 u64 64) u128 128),(R u45 Z2090 45),(R u45 Z2090 45)⟩,(R Z2834 u103 103)⟩,⟨⟨(R u65 Z441 65),(R (R Z4842 u8 8) u72 72),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u93 Z1485 93),Z6258,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2243,Z7769,Z2243,Z2243⟩,Z3029⟩,⟨⟨(R u80 Z759 80),(R (R Z4954 u12 12) u76 76),(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R Z1733 u33 33),Z6572,(R Z1733 u33 33),(R Z1733 u33 33)⟩,Z2382,Z3254⟩,⟨⟨Z1138,(R (R Z5046 u12 12) u76 76),Z1138,Z1138⟩,⟨Z1861,Z6841,Z1861,Z1861⟩,(R u113 Z2612 113),Z3596⟩⟩,⟨⟨⟨Z194,(R (R (R (R Z4748 u8 8) u12 12) u72 72) u76 76),Z194,Z194⟩,⟨Z1380,Z6008,Z1380,Z1380⟩,⟨Z2159,(R (R Z7538 u64 64) u128 128),Z2159,Z2159⟩,Z2893⟩,⟨⟨Z504,(R (R Z4866 u8 8) u72 72),Z504,Z504⟩,⟨(R u29 Z1502 29),Z6374,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2276,(R (R Z7817 u64 64) u128 128),Z2276,Z2276⟩,Z3048⟩,⟨⟨Z929,(R (R Z4976 u12 12) u76 76),Z929,Z929⟩,⟨(R u39 Z1783 39),(R (R Z6628 u64 64) u128 128),(R u39 Z1783 39),(R u39 Z1783 39)⟩,Z2435,Z3335⟩,⟨⟨Z1190,Z5302,Z1190,Z1190⟩,⟨Z1924,(R (R Z6931 u64 64) u128 128),Z1924,Z1924⟩,Z2671,Z3680⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3762,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u29 Z1255 29),Z5608,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u39 Z1987 39),(R (R Z7136 u64 64) u128 128),(R u39 Z1987 39),(R u39 Z1987 39)⟩,(R u118 Z2773 118)⟩,⟨⟨Z290,(R (R Z4799 u8 8) u72 72),Z290,Z290⟩,⟨Z1411,Z6114,Z1411,Z1411⟩,⟨Z2189,Z7689,Z2189,Z2189⟩,Z2979⟩,⟨⟨(R Z561 u76 76),(R (R Z4904 u12 12) u76 76),(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u29 Z1554 29),Z6444,(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u109 Z2320 109),Z3086⟩,⟨⟨(R u24 (R u20 Z994 20) 24),(R (R Z5002 u12 12) u76 76),(R u24 (R u20 Z994 20) 24),(R u24 (R u20 Z994 20) 24)⟩,⟨Z1827,(R (R Z6700 u64 64) u128 128),Z1827,Z1827⟩,(R u113 (R (R Z2521 u81 81) u97 97) 113),Z3452⟩⟩,⟨⟨⟨Z88,Z3863,Z88,Z88⟩,⟨Z1323,Z5841,Z1323,Z1323⟩,⟨(R Z2056 u8 8),(R (R Z7291 u64 64) u128 128),(R Z2056 u8 8),(R Z2056 u8 8)⟩,Z2796⟩,⟨⟨(R Z347 u72 72),(R (R Z4823 u8 8) u72 72),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1452,Z6198,Z1452,Z1452⟩,⟨Z2225,(R (R Z7732 u64 64) u128 128),Z2225,Z2225⟩,Z2997⟩,⟨⟨(R u80 Z708 80),(R (R Z4925 u12 12) u76 76),(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u93 Z1592 93),(R (R Z6530 u64 64) u128 128),(R u93 Z1592 93),(R u93 Z1592 93)⟩,(R u45 Z2338 45),(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨Z1042,(R (R Z5025 u12 12) u76 76),Z1042,Z1042⟩,⟨Z1849,Z6811,Z1849,Z1849⟩,Z2575,Z3536⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R (R (R Z4734 u8 8) u12 12) u72 72) u76 76),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1353,Z5980,Z1353,Z1353⟩,⟨(R u109 Z2116 109),(R (R Z7396 u64 64) u128 128),(R u109 Z2116 109),(R u109 Z2116 109)⟩,(R Z2839 u103 103)⟩,⟨⟨Z455,(R (R Z4847 u8 8) u72 72),Z455,Z455⟩,⟨(R u93 Z1489 93),Z6272,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2248,Z7776,Z2248,Z2248⟩,Z3033⟩,⟨⟨(R u80 Z807 80),(R (R Z4959 u12 12) u76 76),(R u80 Z807 80),(R u80 Z807 80)⟩,⟨Z1749,Z6580,Z1749,Z1749⟩,(R u45 Z2386 45),(R Z3261 u128 128)⟩,⟨⟨Z1148,(R (R Z5054 u12 12) u76 76),Z1148,Z1148⟩,⟨Z1865,Z6848,Z1865,Z1865⟩,(R u113 Z2616 113),Z3618⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z4754 u8 8) u72 72),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1385,Z6024,Z1385,Z1385⟩,⟨Z2170,Z7553,Z2170,Z2170⟩,(R u113 Z2927 113)⟩,⟨⟨(R Z508 u76 76),(R (R Z4873 u8 8) u72 72),(R Z508 u76 76),(R Z508 u76 76)⟩,⟨(R u29 Z1506 29),(R (R Z6398 u64 64) u128 128),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨Z2285,(R (R Z7831 u64 64) u128 128),Z2285,Z2285⟩,Z3052⟩,⟨⟨(R (R Z933 u81 81) u84 84),(R (R Z4980 u12 12) u76 76),(R (R Z933 u81 81) u84 84),(R (R Z933 u81 81) u84 84)⟩,⟨Z1801,Z6644,Z1801,Z1801⟩,(R (R Z2460 u16 16) u64 64),Z3352⟩,⟨⟨(R Z1196 u88 88),Z5448,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R Z1949 u54 54),(R (R Z7021 u64 64) u128 128),(R Z1949 u54 54),(R Z1949 u54 54)⟩,(R Z2678 u84 84),Z3694⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24957 ok24957)

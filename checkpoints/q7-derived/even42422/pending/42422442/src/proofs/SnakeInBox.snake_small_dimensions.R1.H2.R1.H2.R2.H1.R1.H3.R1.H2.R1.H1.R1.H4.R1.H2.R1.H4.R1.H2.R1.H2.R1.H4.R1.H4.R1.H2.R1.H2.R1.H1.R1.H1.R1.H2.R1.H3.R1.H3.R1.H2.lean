import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1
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
private def s25194 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342691) (lf 9445624779629170049080) (lf 57349)) (node (lf 125906229502117) (lf 1143997876692172824) (lf 125906229502117) (lf 125906229502117)) (node (lf 106115624304824) (lf 864786792409727022) (lf 106115624304824) (lf 106115624304824)) (node (lf 1908841) (lf 1153059504457252902) (lf 1908841) (lf 1908841))) (node (node (lf 9740205152083657170948) (lf 783715955829489692) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 11068532865973856059428) (lf 783712104586002460) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 12322920488879339913230) (lf 963870381587415094) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16309182643) (lf 1130537662727225452) (lf 16309182643) (lf 16309182643))) (node (node (lf 83418980840616371656237074) (lf 12080144436) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 9002857885867424759972) (lf 783713201815928862) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 48934106505241) (lf 17046683720) (lf 48934106505241) (lf 48934106505241)) (node (lf 2105473) (lf 9076842994153359736840) (lf 2105473) (lf 2105473))) (node (node (lf 3825410057) (lf 702645112269930520) (lf 3825410057) (lf 3825410057)) (node (lf 1564861) (lf 9371909852132142661672) (lf 1564861) (lf 1564861)) (node (lf 17114587351) (lf 10403020812) (lf 17114587351) (lf 17114587351)) (node (lf 3522863) (lf 8560118002699601379364) (lf 3522863) (lf 3522863)))) (node (node (node (lf 1089541) (lf 3195253) (lf 9445804930211334963268) (lf 1089541)) (node (lf 127005338443943) (lf 1134990677303492632) (lf 127005338443943) (lf 127005338443943)) (node (lf 97926681115941660810297348) (lf 954858786031042606) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16040960235) (lf 16846274670) (lf 16040960235) (lf 16040960235))) (node (node (lf 24740957888517) (lf 1144003926019784732) (lf 24740957888517) (lf 24740957888517)) (node (lf 11142112669538808283150) (lf 9297978754052024352796) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 102762974726246480931749908) (lf 12214730806) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 2023543) (lf 7305586267904576503816) (lf 2023543) (lf 2023543))) (node (node (lf 117108525670533) (lf 13087801408) (lf 117108525670533) (lf 117108525670533)) (node (lf 93696104703966975552176150) (lf 105563719991326) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 761939) (lf 16912449614) (lf 761939) (lf 761939)) (node (lf 17249059008) (lf 135249326424076) (lf 17249059008) (lf 17249059008))) (node (node (lf 972878684850667656) (lf 756688305114120216) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 1548349) (lf 810742497369554988) (lf 1548349) (lf 1548349)) (node (lf 1990887) (lf 1130531059349127182) (lf 1990887) (lf 1990887)) (node (lf 3522875) (lf 8560118003799113007142) (lf 3522875) (lf 3522875)))) (node (node (node (lf 11074117765) (lf 3359103) (lf 9445777919608686968920) (lf 11074117765)) (node (lf 31338833158153) (lf 86871887822876) (lf 31338833158153) (lf 31338833158153)) (node (lf 1035945575395639430) (lf 7896026217641687826484) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16980484269) (lf 891820488761327684) (lf 16980484269) (lf 16980484269))) (node (node (lf 11610988677) (lf 107212987695134) (lf 11610988677) (lf 11610988677)) (node (lf 3691421747) (lf 85769423798300) (lf 3691421747) (lf 3691421747)) (node (lf 65426915254343) (lf 1135012667535769664) (lf 65426915254343) (lf 65426915254343)) (node (lf 2056315) (lf 107761266884616) (lf 2056315) (lf 2056315))) (node (node (lf 118207768879251) (lf 139648916504654) (lf 118207768879251) (lf 118207768879251)) (node (lf 35737953558581) (lf 1134993975838375966) (lf 35737953558581) (lf 35737953558581)) (node (lf 2056415) (lf 1144031961552912470) (lf 2056415) (lf 2056415)) (node (lf 3211529) (lf 8781623037976501747732) (lf 3211529) (lf 3211529))) (node (node (lf 2080563215) (lf 783709904489005080) (lf 2080563215) (lf 2080563215)) (node (lf 12685058205) (lf 11543314476) (lf 12685058205) (lf 12685058205)) (node (lf 6778560549) (lf 1130494776001740822) (lf 6778560549) (lf 6778560549)) (node (lf 3293511) (lf 129755526299716) (lf 3293511) (lf 3293511)))) (node (node (node (lf 10134560903) (lf 83567716098072) (lf 10134560903) (lf 10134560903)) (node (lf 1044928033423917192) (lf 7084324429206577840156) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1663173) (lf 12080382004) (lf 1663173) (lf 1663173)) (node (lf 1144045712696983726) (lf 1130537660177088582) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 1171593) (lf 13087604776) (lf 1171593) (lf 1171593)) (node (lf 64325255864357) (lf 1144000075715575836) (lf 64325255864357) (lf 64325255864357)) (node (lf 135804116164807) (lf 1144019866924875840) (lf 135804116164807) (lf 135804116164807)) (node (lf 9445872513899808129212) (lf 8560172030501967134728) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 7896026205551489900678) (lf 16912769148) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 106115288703145) (lf 819747495990444072) (lf 106115288703145) (lf 106115288703145)) (node (lf 16980353237) (lf 1130485978969063432) (lf 16980353237) (lf 16980353237)) (node (lf 3309861) (lf 6789149506826970382372) (lf 3309861) (lf 3309861))) (node (node (lf 6510092313) (lf 864774696171208728) (lf 6510092313) (lf 6510092313)) (node (lf 8523341855) (lf 11543642156) (lf 8523341855) (lf 8523341855)) (node (lf 7449927751) (lf 11141341222) (lf 7449927751) (lf 7449927751)) (node (lf 3277145) (lf 129757942218856) (lf 3277145) (lf 3277145))))) (node (node (node (node (lf 1138821) (lf 3260777) (lf 7969885260326791331908) (lf 1138821)) (node (lf 8412490009117514285188) (lf 116558433779736) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 140750441922744) (lf 9371810776238875213870) (lf 140750441922744) (lf 140750441922744)) (node (lf 13282160193960349040680) (lf 16845930564) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 11342520453) (lf 878307490923020316) (lf 11342520453) (lf 11342520453)) (node (lf 130303739125925) (lf 7084360458003596869660) (lf 130303739125925) (lf 130303739125925)) (node (lf 14295916691) (lf 1135007169977630774) (lf 14295916691) (lf 14295916691)) (node (lf 13724904574675183108148) (lf 1153052355081388059) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 99516071190675) (lf 100066497790006) (lf 99516071190675) (lf 99516071190675)) (node (lf 9002857885867424645268) (lf 95668115193886) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 53332287234073) (lf 1144030862041055310) (lf 53332287234073) (lf 53332287234073)) (node (lf 70927023743073) (lf 9003083039456151584776) (lf 70927023743073) (lf 70927023743073))) (node (node (lf 84122774184073) (lf 6346391613663047041048) (lf 84122774184073) (lf 84122774184073)) (node (lf 2056381) (lf 11275206696) (lf 2056381) (lf 2056381)) (node (lf 6510321753) (lf 1130512367516958732) (lf 6510321753) (lf 6510321753)) (node (lf 3506485) (lf 8560262117887677497380) (lf 3506485) (lf 3506485)))) (node (node (node (lf 4630585349) (lf 3277175) (lf 8781623065464292442182) (lf 4630585349)) (node (lf 6715398561535624495238) (lf 9372080980121890029592) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1630279) (lf 963865985285799982) (lf 1630279) (lf 1630279)) (node (lf 16040943787) (lf 17181925504) (lf 16040943787) (lf 16040943787))) (node (node (lf 10537246859) (lf 774708756708950046) (lf 10537246859) (lf 10537246859)) (node (lf 11142328850567594819598) (lf 7896071240443822080028) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 134705007239381) (lf 9372080996614564446262) (lf 134705007239381) (lf 134705007239381)) (node (lf 140204310421719) (lf 7969732104954111623176) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 7822122132367603810436) (lf 13087146056) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 101717107859607) (lf 954849988058923038) (lf 101717107859607) (lf 101717107859607)) (node (lf 778267) (lf 117661971955796) (lf 778267) (lf 778267)) (node (lf 3219847) (lf 107761669537806) (lf 3219847) (lf 3219847))) (node (node (lf 1286299) (lf 7084324427007554584600) (lf 1286299) (lf 1286299)) (node (lf 8389140541) (lf 7822239236948668891180) (lf 8389140541) (lf 8389140541)) (node (lf 1925315) (lf 10403086356) (lf 1925315) (lf 1925315)) (node (lf 3473729) (lf 8560262118987189125158) (lf 3473729) (lf 3473729)))) (node (node (node (lf 7231862348606289805445) (lf 3473791) (lf 9445840970003470270552) (lf 7231862348606289805445)) (node (lf 101716168335525) (lf 6420223628153316507676) (lf 101716168335525) (lf 101716168335525)) (node (lf 57730333745223) (lf 7822284277342989189172) (lf 57730333745223) (lf 57730333745223)) (node (lf 69826572574767) (lf 1044942876092203076) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 43433863536647) (lf 10940039198) (lf 43433863536647) (lf 43433863536647)) (node (lf 7717969971) (lf 7896161312436369653788) (lf 7717969971) (lf 7717969971)) (node (lf 65426780905495) (lf 954868681635692608) (lf 65426780905495) (lf 65426780905495)) (node (lf 2089211) (lf 129751499767816) (lf 2089211) (lf 2089211))) (node (node (lf 100615582834823) (lf 14227767363) (lf 100615582834823) (lf 100615582834823)) (node (lf 35737953558553) (lf 9372080983420424912926) (lf 35737953558553) (lf 35737953558553)) (node (lf 1728667) (lf 917600) (lf 1728667) (lf 1728667)) (node (lf 3260685) (lf 91269531746326) (lf 3260685) (lf 3260685))) (node (node (lf 999903581552459926) (lf 7084360455804573614104) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 16980091037) (lf 7896161321232462676012) (lf 16980091037) (lf 16980091037)) (node (lf 15638241445) (lf 1130504671606538262) (lf 15638241445) (lf 15638241445)) (node (lf 3457359) (lf 118760544075846) (lf 3457359) (lf 3457359)))) (node (node (node (lf 11208351879) (lf 89620398997528) (lf 11208351879) (lf 11208351879)) (node (lf 1400875) (lf 7895981168451274506268) (lf 1400875) (lf 1400875)) (node (lf 1941701) (lf 138550545711156) (lf 1941701) (lf 1941701)) (node (lf 13577380161132323242088) (lf 1130531064315183192) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 1543675923) (lf 13087637548) (lf 1543675923) (lf 1543675923)) (node (lf 93091568025198314593337380) (lf 138548935098396) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 9076798002144061571270) (lf 138551351017536) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 115457138711704186634747998) (lf 7969885227341442498568) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 13745439023113) (lf 17046683715) (lf 13745439023113) (lf 13745439023113)) (node (lf 7084382990303170461848) (lf 864783493874843688) (lf 7084382990303170461848) (lf 7084382990303170461848)) (node (lf 16980353181) (lf 1130504670667014152) (lf 16980353181) (lf 16980353181)) (node (lf 3227943) (lf 9445480653445977653284) (lf 3227943) (lf 3227943))) (node (node (lf 1368227) (lf 864774697781821464) (lf 1368227) (lf 1368227)) (node (lf 17114341567) (lf 810743596881182766) (lf 17114341567) (lf 17114341567)) (node (lf 6912794663) (lf 882796796832153638) (lf 6912794663) (lf 6912794663)) (node (lf 3440987) (lf 130857722298476) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 1204359) (lf 3162479) (lf 9445624786226239815748) (lf 1204359)) (node (lf 30239724216359) (lf 963853890657894424) (lf 30239724216359) (lf 30239724216359)) (node (lf 614467) (lf 95665028399150) (lf 614467) (lf 614467)) (node (lf 13282160193960214593576) (lf 16846094424) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 1006739467) (lf 107212853477404) (lf 1006739467) (lf 1006739467)) (node (lf 1062952877763674276) (lf 810733702350274588) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1744981) (lf 963870382258569270) (lf 1744981) (lf 1744981)) (node (lf 139104664330421) (lf 1153056753127964699) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 117110136283283) (lf 1144014371850010678) (lf 117110136283283) (lf 117110136283283)) (node (lf 65424767508519) (lf 810734800788160542) (lf 65424767508519) (lf 65424767508519)) (node (lf 119311441764505) (lf 1135024762163740750) (lf 119311441764505) (lf 119311441764505)) (node (lf 70926889525313) (lf 90169349013516) (lf 70926889525313) (lf 70926889525313))) (node (node (lf 119307280507017) (lf 7084261376612771282968) (lf 119307280507017) (lf 119307280507017)) (node (lf 2056383) (lf 7084333445201925619756) (lf 2056383) (lf 2056383)) (node (lf 942183) (lf 1130494775464869902) (lf 942183) (lf 942183)) (node (lf 3473719) (lf 108862791794726) (lf 3473719) (lf 3473719)))) (node (node (node (lf 2483200005) (lf 3187075) (lf 9003056051943247773766) (lf 2483200005)) (node (lf 8486322024707295297670) (lf 6641539521041959993372) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 98531217785703672605851654) (lf 95665028595758) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 62129722662957) (lf 1130512370469748792) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 10537246853) (lf 864780749256523806) (lf 10537246853) (lf 10537246853)) (node (lf 131403384938639) (lf 9298023790048298139676) (lf 131403384938639) (lf 131403384938639)) (node (lf 134704470204565) (lf 12885491776) (lf 134704470204565) (lf 134704470204565)) (node (lf 140204310192311) (lf 9445471630853560107016) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1237015) (lf 138551552344136) (lf 1237015) (lf 1237015)) (node (lf 135801968320663) (lf 954849989938020382) (lf 135801968320663) (lf 135801968320663)) (node (lf 104576584825608356753915930) (lf 1135023662652325972) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3350935) (lf 7305649324896429572116) (lf 3350935) (lf 3350935))) (node (node (lf 1286173) (lf 94568200896536) (lf 1286173) (lf 1286173)) (node (lf 4094009373) (lf 864785691690139692) (lf 4094009373) (lf 4094009373)) (node (lf 8929278100447367282850) (lf 1130511268542185492) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3178821) (lf 9445804913718660546598) (lf 3178821) (lf 3178821)))) (node (node (node (lf 2617319431) (lf 878287699444989976) (lf 2617319431) (lf 2617319431)) (node (lf 128105521160359) (lf 7895963154052764991516) (lf 128105521160359) (lf 128105521160359)) (node (lf 48933166948361) (lf 9298023803242437673012) (lf 48933166948361) (lf 48933166948361)) (node (lf 110620845065368920025317422) (lf 1130537660042870852) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 10671480971) (lf 1144021518340046878) (lf 10671480971) (lf 10671480971)) (node (lf 12282388627) (lf 9298113862040845713436) (lf 12282388627) (lf 12282388627)) (node (lf 103367511432038389123694614) (lf 963875879816708160) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 70926889558125) (lf 140746616209416) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 118208171532435) (lf 1597536) (lf 118208171532435) (lf 118208171532435)) (node (lf 31339638497305) (lf 783718699374067752) (lf 31339638497305) (lf 31339638497305)) (node (lf 1810525) (lf 17046683744) (lf 1810525) (lf 1810525)) (node (lf 3277079) (lf 108861718052886) (lf 3277079) (lf 3277079))) (node (node (lf 4362330141) (lf 9371756720948718764056) (lf 4362330141) (lf 4362330141)) (node (lf 4362592303) (lf 9371900847131911159852) (lf 4362592303) (lf 4362592303)) (node (lf 16443547845) (lf 1130533258909286422) (lf 16443547845) (lf 16443547845)) (node (lf 3391829) (lf 135253218738246) (lf 3391829) (lf 3391829)))) (node (node (node (lf 13356032135) (lf 10201096216) (lf 13356032135) (lf 13356032135)) (node (lf 15772000427) (lf 9297933718055750565916) (lf 15772000427) (lf 15772000427)) (node (lf 1941645) (lf 7896071254737473241142) (lf 1941645) (lf 1941645)) (node (lf 1657395039200706664) (lf 1130538760896692312) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 14161207443) (lf 11677491246) (lf 14161207443) (lf 14161207443)) (node (lf 134702591025331) (lf 756691605259616286) (lf 134702591025331) (lf 134702591025331)) (node (lf 9076798002144061472918) (lf 139646433083464) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 115457101795695841518534718) (lf 9445624753240890982408) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 3825410071) (lf 6420169582758764707864) (lf 3825410071) (lf 3825410071)) (node (lf 516157) (lf 963862685005971496) (lf 516157) (lf 516157)) (node (lf 8523620447) (lf 1130531058946473992) (lf 8523620447) (lf 8523620447)) (node (lf 3375405) (lf 118758262374436) (lf 3375405) (lf 3375405))) (node (node (lf 29140078370853) (lf 9371810764144247308312) (lf 29140078370853) (lf 29140078370853)) (node (lf 12819226783) (lf 7896026214343152943150) (lf 12819226783) (lf 12819226783)) (node (lf 15638257831) (lf 972868789379727398) (lf 15638257831) (lf 15638257831)) (node (lf 3375457) (lf 140753461313646) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 1597579) (lf 3457393) (lf 8781695121958818873412) (lf 1597579)) (node (lf 88859811120682653817520134) (lf 10201333784) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1663171) (lf 95663954706478) (lf 1663171) (lf 1663171)) (node (lf 128108541542568) (lf 16846258284) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 13624270987) (lf 10940022812) (lf 13624270987) (lf 13624270987)) (node (lf 1062952877763625100) (lf 7822239228152575868956) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 64327135043605) (lf 9371909859828724056118) (lf 64327135043605) (lf 64327135043605)) (node (lf 1135041812513849524) (lf 81372987424776) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 99516071190661) (lf 107215269396544) (lf 99516071190661) (lf 99516071190661)) (node (lf 65424633159703) (lf 100066161770526) (lf 65424633159703) (lf 65424633159703)) (node (lf 119311374647448) (lf 138546787385422) (lf 119311374647448) (lf 119311374647448)) (node (lf 17249059068) (lf 107761535320076) (lf 17249059068) (lf 17249059068))) (node (node (lf 119309428007061) (lf 711652311524687896) (lf 119309428007061) (lf 119309428007061)) (node (lf 1400987) (lf 95669054717996) (lf 1400987) (lf 1400987)) (node (lf 1990885) (lf 882790748645785614) (lf 1990885) (lf 1990885)) (node (lf 3277113) (lf 130853024677926) (lf 3277113) (lf 3277113)))) (node (node (node (lf 10000343173) (lf 3416479) (lf 9445831952908610863174) (lf 10000343173)) (node (lf 57727112241189) (lf 7822131141761518780444) (lf 57727112241189) (lf 57727112241189)) (node (lf 126458200121538) (lf 11677859886) (lf 126458200121538) (lf 126458200121538)) (node (lf 15906726061) (lf 1071957876786708536) (lf 15906726061) (lf 15906726061))) (node (node (lf 1286285) (lf 954849988058832926) (lf 1286285) (lf 1286285)) (node (lf 1071961176664260750) (lf 10469572636) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 9002984002601856041108) (lf 963875879145553984) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1144050111280234678) (lf 7969741112153366380552) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 47832447049751) (lf 10939662414) (lf 47832447049751) (lf 47832447049751)) (node (lf 9076626847213796245654) (lf 117658348077086) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 2056413) (lf 14362083414) (lf 2056413) (lf 2056413)) (node (lf 3514795) (lf 127553281785876) (lf 3514795) (lf 3514795))) (node (node (lf 990878240020267148) (lf 7084333434206809341976) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12953559213) (lf 864785693971841068) (lf 12953559213) (lf 12953559213)) (node (lf 7047258181) (lf 1130531059751780372) (lf 7047258181) (lf 7047258181)) (node (lf 3342661) (lf 140749837434936) (lf 3342661) (lf 3342661)))) (node (node (node (lf 2617434119) (lf 783715955561054232) (lf 2617434119) (lf 2617434119)) (node (lf 128104447385737) (lf 9371702679952213475356) (lf 128104447385737) (lf 128104447385737)) (node (lf 7181295691) (lf 12080234548) (lf 7181295691) (lf 7181295691)) (node (lf 1144045712696983726) (lf 972886381565771846) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 11745353871) (lf 107213658587176) (lf 11745353871) (lf 11745353871)) (node (lf 31339638579221) (lf 9298122869240100470812) (lf 31339638579221) (lf 31339638579221)) (node (lf 122610110881943) (lf 9371909865326282195008) (lf 122610110881943) (lf 122610110881943)) (node (lf 114852565098911132447113276) (lf 8707691939896383438856) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 6715326495144419672198) (lf 917571) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 101717107974297) (lf 810740296735686696) (lf 101717107974297) (lf 101717107974297)) (node (lf 8389369941) (lf 1144052852273938544) (lf 8389369941) (lf 8389369941)) (node (lf 3359007) (lf 7969822184643240591382) (lf 3359007) (lf 3359007))) (node (node (lf 6510092319) (lf 819738701508034584) (lf 6510092319) (lf 6510092319)) (node (lf 4228309023) (lf 9371909854331165917228) (lf 4228309023) (lf 4228309023)) (node (lf 7449944167) (lf 11007123492) (lf 7449944167) (lf 7449944167)) (node (lf 3473751) (lf 130856380121176) (lf 3473751) (lf 3473751)))) (node (node (node (lf 9740205143286557491204) (lf 878288799225069596) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1417261) (lf 783712102304301084) (lf 1417261) (lf 1417261)) (node (lf 43435743043599) (lf 9298023804341949300790) (lf 43435743043599) (lf 43435743043599)) (node (lf 16577896691) (lf 1071984265065775208) (lf 16577896691) (lf 16577896691))) (node (node (lf 29139004497941) (lf 107214463893556) (lf 29139004497941) (lf 29139004497941)) (node (lf 134702591025317) (lf 7822194193255813709854) (lf 134702591025317) (lf 134702591025317)) (node (lf 48934106603593) (lf 139646433230920) (lf 48934106603593) (lf 48934106603593)) (node (lf 9445881521099734106302) (lf 9002983960264349253640) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 48932092846103) (lf 702645109988229144) (lf 48932092846103) (lf 48932092846103)) (node (lf 516139) (lf 1144006672785145896) (lf 516139) (lf 516139)) (node (lf 6376054815) (lf 1130538755527983112) (lf 6376054815) (lf 6376054815)) (node (lf 3408175) (lf 134151425392676) (lf 3408175) (lf 3408175))) (node (node (lf 95119098552453) (lf 83569326800920) (lf 95119098552453) (lf 95119098552453)) (node (lf 8657575993) (lf 864786790799114286) (lf 8657575993) (lf 8657575993)) (node (lf 16577781959) (lf 1071947981182058534) (lf 16577781959) (lf 16577781959)) (node (lf 3514795) (lf 8707746009480191049784) (lf 3514795) (lf 3514795)))))) (node (node (node (node (node (lf 155653) (lf 3178857) (lf 9445777902016500924472) (lf 155653)) (node (lf 125906229436549) (lf 7896161310237346398232) (lf 125906229436549) (lf 125906229436549)) (node (lf 1153027620231151800) (lf 864786793483468846) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 57731139051561) (lf 12349300792) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 10268778631) (lf 819744752848519196) (lf 10268778631) (lf 10268778631)) (node (lf 11068532857727317475340) (lf 95667980976156) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 100949364644899552838074382) (lf 100062001217590) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 2007157) (lf 1130537662861443182) (lf 2007157) (lf 2007157))) (node (node (lf 83418980840614172431630340) (lf 13087703092) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 9002857885867424759956) (lf 7822203200455068467230) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 53332287332425) (lf 963886874261880910) (lf 53332287332425) (lf 53332287332425)) (node (lf 70927023841393) (lf 9445777875628221857800) (lf 70927023841393) (lf 70927023841393))) (node (node (lf 5972893705) (lf 85772107743256) (lf 5972893705) (lf 5972893705)) (node (lf 1548467) (lf 11275075624) (lf 1548467) (lf 1548467)) (node (lf 14967038111) (lf 16845471756) (lf 14967038111) (lf 14967038111)) (node (lf 3375413) (lf 9445561718239270469668) (lf 3375413) (lf 3375413)))) (node (node (node (lf 872488965) (lf 3342709) (lf 9445831951809099235396) (lf 872488965)) (node (lf 127005875314855) (lf 1143997876692451352) (lf 127005875314855) (lf 127005875314855)) (node (lf 11953940565910645915652) (lf 116559910174766) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 15906726091) (lf 16846323828) (lf 15906726091) (lf 15906726091))) (node (node (lf 1206980094170578948) (lf 1144021518205829148) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 11142328850567594852390) (lf 9371765730346996776988) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 119311307530437) (lf 1135007169977909302) (lf 119311307530437) (lf 119311307530437)) (node (lf 69826975260759) (lf 6125057697579801018376) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 117110136348821) (lf 1135012667535679552) (lf 117110136348821) (lf 117110136348821)) (node (lf 93696104730989123407757334) (lf 9298023791147809767454) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 761931) (lf 17046683726) (lf 761931) (lf 761931)) (node (lf 17249042624) (lf 140746884644876) (lf 17249042624) (lf 17249042624))) (node (node (lf 972878684850651272) (lf 756688306724732952) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 4362575925) (lf 98967589650476) (lf 4362575925) (lf 4362575925)) (node (lf 1892547) (lf 1130485979774369812) (lf 1892547) (lf 1892547)) (node (lf 3350935) (lf 9445561719338782097446) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11074183301) (lf 3383707) (lf 9076870059731589120088) (lf 11074183301)) (node (lf 57728185999397) (lf 9297870667660967264284) (lf 57728185999397) (lf 57728185999397)) (node (lf 48933166964805) (lf 819754094670823476) (lf 48933166964805) (lf 48933166964805)) (node (lf 1135037413930598572) (lf 1130512371275055172) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 11611119757) (lf 89620801781790) (lf 11611119757) (lf 11611119757)) (node (lf 3557187603) (lf 10469621788) (lf 3557187603) (lf 3557187603)) (node (lf 48934106488855) (lf 1144019866924728384) (lf 48934106488855) (lf 48934106488855)) (node (lf 1024123) (lf 108860778528776) (lf 1024123) (lf 1024123))) (node (node (lf 87421443301511) (lf 139651063988302) (lf 87421443301511) (lf 87421443301511)) (node (lf 31339772813353) (lf 1144001175227334686) (lf 31339772813353) (lf 31339772813353)) (node (lf 1826971) (lf 138552827412566) (lf 1826971) (lf 1826971)) (node (lf 3260681) (lf 9002983966861419020308) (lf 3260681) (lf 3260681))) (node (node (lf 86441664369572064459407374) (lf 95667712540696) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 16980091061) (lf 954857684640317484) (lf 16980091061) (lf 16980091061)) (node (lf 15906709733) (lf 10403102742) (lf 15906709733) (lf 15906709733)) (node (lf 3342663) (lf 134153572876356) (lf 3342663) (lf 3342663)))) (node (node (node (lf 11208302727) (lf 107212584845336) (lf 11208302727) (lf 11208302727)) (node (lf 8560118005452542083208) (lf 774704902646890524) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 1941707) (lf 1135006070466150452) (lf 1941707) (lf 1941707)) (node (lf 62129856946281) (lf 1130538759688732742) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1155209) (lf 107213927022636) (lf 1155209) (lf 1155209)) (node (lf 64325255864341) (lf 10469900316) (lf 64325255864341) (lf 64325255864341)) (node (lf 135804116164759) (lf 12885819456) (lf 135804116164759) (lf 135804116164759)) (node (lf 9335178535360133824700) (lf 8707745983091911983112) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 7896026205551422750854) (lf 16912449603) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 106115288703129) (lf 819747496393097256) (lf 106115288703129) (lf 106115288703129)) (node (lf 14832803997) (lf 1130494775062216712) (lf 14832803997) (lf 14832803997)) (node (lf 3326245) (lf 7969741127546529169444) (lf 3326245) (lf 3326245))) (node (node (lf 303139) (lf 864774696573861912) (lf 303139) (lf 303139)) (node (lf 12953575607) (lf 138550008840236) (lf 12953575607) (lf 12953575607)) (node (lf 7449927719) (lf 16845684774) (lf 7449927719) (lf 7449927719)) (node (lf 3293529) (lf 134155988795496) (lf 3293529) (lf 3293529))))) (node (node (node (node (lf 1204357) (lf 3309929) (lf 8560181070686570725444) (lf 1204357)) (node (lf 8412526037914533249156) (lf 9298113859841822457880) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 140750441906360) (lf 95662746697774) (lf 140750441906360) (lf 140750441906360)) (node (lf 108807456308923179341512744) (lf 13288824902) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 92919001325701) (lf 107212853329948) (lf 92919001325701) (lf 92919001325701)) (node (lf 130304812884133) (lf 810733700068573212) (lf 130304812884133) (lf 130304812884133)) (node (lf 14430134419) (lf 954863184077553718) (lf 14430134419) (lf 14430134419)) (node (lf 139104664576213) (lf 1153052355081494638) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 117108257235091) (lf 12215148598) (lf 117108257235091) (lf 117108257235091)) (node (lf 1499191) (lf 9371729702649489375262) (lf 1499191) (lf 1499191)) (node (lf 12691792317210438565912) (lf 117654187327566) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 70927023743041) (lf 9445804897225986129928) (lf 70927023743041) (lf 70927023743041))) (node (node (lf 101715094462613) (lf 6420178589958019465240) (lf 101715094462613) (lf 101715094462613)) (node (lf 1564851) (lf 138549740404776) (lf 1564851) (lf 1564851)) (node (lf 8657838169) (lf 1044920335097200652) (lf 8657838169) (lf 8657838169)) (node (lf 3359031) (lf 9076870031144286797860) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1409392645) (lf 3309943) (lf 9445705852119044259910) (lf 1409392645)) (node (lf 8486322024707362447522) (lf 6198817663272125448220) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 47834058006599) (lf 117659421818926) (lf 47834058006599) (lf 47834058006599)) (node (lf 9224444023324234301610) (lf 882806692436803640) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 11610988683) (lf 878296495940796446) (lf 11610988683) (lf 11610988683)) (node (lf 91277957943849737030778894) (lf 864776896805077020) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 134704738771141) (lf 954868679756546112) (lf 134704738771141) (lf 134704738771141)) (node (lf 140204310421687) (lf 8560027915313891016712) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 7822230220957885309074) (lf 589859) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 135802102669479) (lf 963857187447881758) (lf 135802102669479) (lf 135802102669479)) (node (lf 680011) (lf 9298122900026426048596) (lf 680011) (lf 680011)) (node (lf 3260675) (lf 130851414065166) (lf 3260675) (lf 3260675))) (node (node (lf 1302683) (lf 7822194189957278826520) (lf 1302683) (lf 1302683)) (node (lf 4094074925) (lf 7896026213243641315372) (lf 4094074925) (lf 4094074925)) (node (lf 1925283) (lf 16845537300) (lf 1925283) (lf 1925283)) (node (lf 3506497) (lf 9445777892120896274470) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1105927) (lf 3506559) (lf 9445840978799563292776) (lf 1105927)) (node (lf 92919941079177) (lf 6715371533333206204444) (lf 92919941079177) (lf 92919941079177)) (node (lf 48933166964745) (lf 864790090944610356) (lf 48933166964745) (lf 48933166964745)) (node (lf 62129856700463) (lf 1130531062973005892) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 43433863667727) (lf 10603749406) (lf 43433863667727) (lf 43433863667727)) (node (lf 12282405043) (lf 954848889352650780) (lf 12282405043) (lf 12282405043)) (node (lf 103367511432038939215151174) (lf 116561118134336) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2056435) (lf 130851011411976) (lf 2056435) (lf 2056435))) (node (node (lf 118207768879239) (lf 14362001475) (lf 118207768879239) (lf 118207768879239)) (node (lf 31339772715033) (lf 774711499716657192) (lf 31339772715033) (lf 31339772715033)) (node (lf 2056395) (lf 138546787516512) (lf 2056395) (lf 2056395)) (node (lf 3211535) (lf 7305658333195195957270) (lf 3211535) (lf 3211535))) (node (node (lf 999903581552459918) (lf 7896017195049270280216) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 9298023808193998979228) (lf 954857685445673004) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 16443613413) (lf 1130511268676403222) (lf 16443613413) (lf 16443613413)) (node (lf 3490127) (lf 127556637229126) (lf 3490127) (lf 3490127)))) (node (node (node (lf 13355835527) (lf 107212585041944) (lf 13355835527) (lf 13355835527)) (node (lf 3154485291) (lf 774704904257503260) (lf 3154485291) (lf 3154485291)) (node (lf 1613965) (lf 139650057355316) (lf 1613965) (lf 1613965)) (node (lf 13577380161132323242088) (lf 1130533263338471512) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 10134659219) (lf 95668451147822) (lf 10134659219) (lf 10134659219)) (node (lf 93091568025198314593337364) (lf 139648446742556) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 8191327264458147414166) (lf 139650862661696) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 115457138711704186634747966) (lf 8560181037701221892104) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 31337759301653) (lf 17047249022) (lf 31337759301653) (lf 31337759301653)) (node (lf 833265998702641304) (lf 105564391079976) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 1826911) (lf 1130511267736879112) (lf 1826911) (lf 1826911)) (node (lf 3260711) (lf 101166076067876) (lf 3260711) (lf 3260711))) (node (node (lf 1400995) (lf 864774698855563288) (lf 1400995) (lf 1400995)) (node (lf 12819292335) (lf 98967723868206) (lf 12819292335) (lf 12819292335)) (node (lf 16040927463) (lf 1130511269750145062) (lf 16040927463) (lf 16040927463)) (node (lf 3473755) (lf 135255768875116) (lf 3473755) (lf 3473755))))) (node (node (node (node (lf 1335431) (lf 3285391) (lf 8560262135479863541828) (lf 1335431)) (node (lf 56628003282983) (lf 117657945423896) (lf 56628003282983) (lf 56628003282983)) (node (lf 680003) (lf 11677532206) (lf 680003) (lf 680003)) (node (lf 15638249700) (lf 15570526312) (lf 15638249700) (lf 15638249700))) (node (node (lf 9597722763) (lf 89620667564060) (lf 9597722763) (lf 9597722763)) (node (lf 1062944631225090188) (lf 98966515908636) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 64327403610181) (lf 963870383332311094) (lf 64327403610181) (lf 64327403610181)) (node (lf 134705544077493) (lf 1153059509825962102) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 86321931657349) (lf 105564055601216) (lf 86321931657349) (lf 86321931657349)) (node (lf 65424767508503) (lf 810734801861902366) (lf 65424767508503) (lf 65424767508503)) (node (lf 14564376788) (lf 1144031961552699470) (lf 14564376788) (lf 14564376788)) (node (lf 70926889394241) (lf 7305649320498383061004) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 119309428007063) (lf 711652309242986520) (lf 119309428007063) (lf 119309428007063)) (node (lf 1466539) (lf 783720897994670124) (lf 1466539) (lf 1466539)) (node (lf 106994141370981130044981282) (lf 10403037198) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3506487) (lf 118758396592166) (lf 3506487) (lf 3506487)))) (node (node (node (lf 4630683653) (lf 3219847) (lf 9003074066341757288518) (lf 4630683653)) (node (lf 1384489) (lf 6715326497336932417564) (lf 1384489) (lf 1384489)) (node (lf 98531217821732469624815622) (lf 11677728814) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 68727060930605) (lf 1130522266074546232) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 11610988677) (lf 864777994370547742) (lf 11610988677) (lf 11610988677)) (node (lf 855780147877691534) (lf 9371810766343270563868) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 9003002018649834406084) (lf 1135012667535720512) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 135805189939383) (lf 91268592222216) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 30238650343447) (lf 139651063988296) (lf 30238650343447) (lf 30238650343447)) (node (lf 7010591510958326464662) (lf 116558836432926) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1827037) (lf 1144030862041284692) (lf 1827037) (lf 1827037)) (node (lf 3416479) (lf 91269397528596) (lf 3416479) (lf 3416479))) (node (node (lf 1946329101) (lf 9297933715856727310360) (lf 1946329101) (lf 1946329101)) (node (lf 8389107757) (lf 7822284272944942678060) (lf 8389107757) (lf 8389107757)) (node (lf 1876069) (lf 891797948303196180) (lf 1876069) (lf 1876069)) (node (lf 3195205) (lf 127555697705016) (lf 3195205) (lf 3195205)))) (node (node (node (lf 4764803079) (lf 734173610880778264) (lf 4764803079) (lf 4764803079)) (node (lf 128104447402121) (lf 756690505747988508) (lf 128104447402121) (lf 128104447402121)) (node (lf 57729259970569) (lf 12080185396) (lf 57729259970569) (lf 57729259970569)) (node (lf 140203773485231) (lf 1130538759554515012) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 11745222795) (lf 774711505823563816) (lf 11745222795) (lf 11745222795)) (node (lf 8929043885775664726162) (lf 9371900838335818137628) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 119311441748167) (lf 963875880890449984) (lf 119311441748167) (lf 119311441748167)) (node (lf 114852675792889672658419772) (lf 7231952413996934955016) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 100615985488007) (lf 138546787385411) (lf 100615985488007) (lf 100615985488007)) (node (lf 11511025036863824265240) (lf 783718700582027304) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 6510321749) (lf 1144052852273938528) (lf 6510321749) (lf 6510321749)) (node (lf 3326231) (lf 118757322850326) (lf 3326231) (lf 3326231))) (node (node (lf 6509813789) (lf 7084369463003828371480) (lf 6509813789) (lf 6509813789)) (node (lf 4362592287) (lf 963864885774172204) (lf 4362592287) (lf 4362592287)) (node (lf 16443547813) (lf 1130534358420930582) (lf 16443547813) (lf 16443547813)) (node (lf 3424597) (lf 140750776959046) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1122313) (lf 13087473688) (lf 1122313) (lf 1122313)) (node (lf 11745452171) (lf 9371720694350722990108) (lf 11745452171) (lf 11745452171)) (node (lf 15906414733) (lf 864791190456238134) (lf 15906414733) (lf 15906414733)) (node (lf 1990771) (lf 1153040260453302299) (lf 1990771) (lf 1990771))) (node (node (lf 14161436819) (lf 13087653934) (lf 14161436819) (lf 14161436819)) (node (lf 134702322573477) (lf 92369580261406) (lf 134702322573477) (lf 134702322573477)) (node (lf 9076798001593970114710) (lf 14227767368) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 141304358953199) (lf 8560262102494514708488) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 5972893719) (lf 6641530511643681980440) (lf 5972893719) (lf 5972893719)) (node (lf 499763) (lf 92365419773992) (lf 499763) (lf 499763)) (node (lf 6510338079) (lf 1130533257969762312) (lf 6510338079) (lf 6510338079)) (node (lf 3391789) (lf 127554355527716) (lf 3391789) (lf 3391789))) (node (node (lf 88255274378863047984037892) (lf 10201137176) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 17114325167) (lf 819750796135940142) (lf 17114325167) (lf 17114325167)) (node (lf 16577847527) (lf 1130522264866586662) (lf 16577847527) (lf 16577847527)) (node (lf 3408225) (lf 140753863966836) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 1335443) (lf 3482023) (lf 9003056050843736145988) (lf 1335443)) (node (lf 88859811120685952352403462) (lf 1134990677303361560) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1728707) (lf 11677581358) (lf 1728707) (lf 1728707)) (node (lf 15638249640) (lf 15972810779) (lf 15638249640) (lf 15638249640))) (node (node (lf 7453250302387237781643) (lf 10469531676) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1433647) (lf 7896026204447548293148) (lf 1433647) (lf 1433647)) (node (lf 102762974726248130400632900) (lf 12214599734) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1103514964915290292) (lf 8781316786604770230280) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 117108257235077) (lf 105564055928896) (lf 117108257235077) (lf 117108257235077)) (node (lf 93694038668630720082395158) (lf 864777995108745246) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 14564376728) (lf 139646433230926) (lf 14564376728) (lf 14564376728)) (node (lf 141304291885248) (lf 108861046964236) (lf 141304291885248) (lf 141304291885248))) (node (node (lf 119309428007049) (lf 86871619387416) (lf 119309428007049) (lf 119309428007049)) (node (lf 2056363) (lf 7084360466799689891884) (lf 2056363) (lf 2056363)) (node (lf 1876163) (lf 891797947900542990) (lf 1876163) (lf 1876163)) (node (lf 3359035) (lf 134151559610406) (lf 3359035) (lf 3359035)))) (node (node (node (lf 11074084997) (lf 3441021) (lf 8707908156658962727000) (lf 11074084997)) (node (lf 31338833174537) (lf 7895918118056491204636) (lf 31338833174537) (lf 31338833174537)) (node (lf 117661100425350) (lf 138550143057966) (lf 117661100425350) (lf 117661100425350)) (node (lf 16980484325) (lf 1130537659237564472) (lf 16980484325) (lf 16980484325))) (node (node (lf 1417357) (lf 963857187447791646) (lf 1417357) (lf 1417357)) (node (lf 1071961176664227982) (lf 954848888547295260) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 9003002017000365523092) (lf 105559559356480) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1112522164304265398) (lf 8560036922513145774088) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 84023517546404981246148614) (lf 1335374) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 9076653869361651826838) (lf 10603986974) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1810587) (lf 1144031961552781398) (lf 1810587) (lf 1810587)) (node (lf 3547567) (lf 129752305074196) (lf 3547567) (lf 3547567))) (node (node (lf 990895282651873428) (lf 783709903281045528) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 12953559197) (lf 105564659515436) (lf 12953559197) (lf 12953559197)) (node (lf 7315693605) (lf 1130537656821645332) (lf 7315693605) (lf 7315693605)) (node (lf 3162439) (lf 108864805060676) (lf 3162439) (lf 3162439)))) (node (node (node (lf 4764917767) (lf 783709902542848024) (lf 4764917767) (lf 4764917767)) (node (lf 128105521160329) (lf 6420241642551826022428) (lf 128105521160329) (lf 128105521160329)) (node (lf 5302214667) (lf 1135006070466002996) (lf 5302214667) (lf 5302214667)) (node (lf 131407344877742) (lf 1130522267014070342) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 783713206178758790) (lf 92369916264488) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 64325255864371) (lf 9371909845535072895004) (lf 64325255864371) (lf 64325255864371)) (node (lf 135804250415303) (lf 105560633245760) (lf 135804250415303) (lf 135804250415303)) (node (lf 141304224719085) (lf 9445561702846107680776) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 7895918115861830975622) (lf 1597552) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 106115288719529) (lf 810740297138339880) (lf 106115288719529) (lf 106115288719529)) (node (lf 6241820701) (lf 139654889193596) (lf 6241820701) (lf 6241820701)) (node (lf 3490079) (lf 8707754997987748134934) (lf 3490079) (lf 3490079))) (node (node (lf 4362313753) (lf 100065759117336) (lf 4362313753) (lf 4362313753)) (node (lf 8523341879) (lf 11543511084) (lf 8523341879) (lf 8523341879)) (node (lf 7986815079) (lf 16845668388) (lf 7986815079) (lf 7986815079)) (node (lf 3490135) (lf 134154915053656) (lf 3490135) (lf 3490135)))) (node (node (node (lf 9740205152082650513412) (lf 756694358065217564) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 59926403964941) (lf 7822203199355556839452) (lf 59926403964941) (lf 59926403964941)) (node (lf 61028197523471) (lf 9371810780636921724982) (lf 61028197523471) (lf 61028197523471)) (node (lf 16443662515) (lf 1130534363923857512) (lf 16443662515) (lf 16443662515))) (node (node (lf 46731190542357) (lf 963869282075697204) (lf 46731190542357) (lf 46731190542357)) (node (lf 134702859460773) (lf 774706003769131038) (lf 134702859460773) (lf 134702859460773)) (node (lf 48934106603545) (lf 917576) (lf 48934106603545) (lf 48934106603545)) (node (lf 9445881521099733975230) (lf 9445705818034183798792) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 1677893641) (lf 7822122132363240767512) (lf 1677893641) (lf 1677893641)) (node (lf 516123) (lf 92365419823144) (lf 516123) (lf 516123)) (node (lf 8523604047) (lf 1153059502443986952) (lf 8523604047) (lf 8523604047)) (node (lf 3440943) (lf 135250937036836) (lf 3440943) (lf 3440943))) (node (node (lf 99517145063557) (lf 83570400542744) (lf 99517145063557) (lf 99517145063557)) (node (lf 11806492703664705601592) (lf 864786791201767470) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 16577781927) (lf 1130534359494672422) (lf 16577781927) (lf 16577781927)) (node (lf 3162467) (lf 9445615772429915291704) (lf 3162467) (lf 3162467)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3211625) (lf 9445795916415010439224) (lf 77978150488493595035746308)) (node (lf 6641602578041397330052) (lf 954846690329395224) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1153027620231151800) (lf 105564793733166) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 62129453998121) (lf 16845832248) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 92919001325703) (lf 878301993364799516) (lf 92919001325703) (lf 92919001325703)) (node (lf 11068532865973856010252) (lf 9297942725255005323292) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 5839167571) (lf 100063074959414) (lf 5839167571) (lf 5839167571)) (node (lf 68727329415221) (lf 1108016358136594459) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 83418980840616371656237060) (lf 1144013269854871604) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 9002839869819446395028) (lf 7895990176750040891422) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 53332287332377) (lf 116555749425230) (lf 53332287332377) (lf 53332287332377)) (node (lf 70927023841377) (lf 9003074032256896827400) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 5973155865) (lf 9297861658262689251352) (lf 5973155865) (lf 5973155865)) (node (lf 1548459) (lf 1134999473396383784) (lf 1548459) (lf 1548459)) (node (lf 17114587295) (lf 882790748511567884) (lf 17114587295) (lf 17114587295)) (node (lf 3391797) (lf 8707745998485074772004) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1409359877) (lf 3211639) (lf 8560262136579375169606) (lf 1409359877)) (node (lf 127004935774343) (lf 138548666662936) (lf 127004935774343) (lf 127004935774343)) (node (lf 14295801989) (lf 9298113871936450363438) (lf 14295801989) (lf 14295801989)) (node (lf 15906726059) (lf 16510050422) (lf 15906726059) (lf 15906726059))) (node (node (lf 1206988890263601156) (lf 756694358199435294) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 11142328842320922066958) (lf 864776895597117468) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 134704738771155) (lf 138550679928886) (lf 134704738771155) (lf 134704738771155)) (node (lf 69826975031351) (lf 90169080578056) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 117110136283269) (lf 13086867528) (lf 117110136283269) (lf 117110136283269)) (node (lf 101717107957927) (lf 9371810767442782191646) (lf 101717107957927) (lf 101717107957927)) (node (lf 761883) (lf 1144052852273938510) (lf 761883) (lf 761883)) (node (lf 3187075) (lf 9445705820233207054348) (lf 3187075) (lf 3187075))) (node (node (lf 237595) (lf 92369177608216) (lf 237595) (lf 237595)) (node (lf 4362575917) (lf 7084369473998944649260) (lf 4362575917) (lf 4362575917)) (node (lf 1892515) (lf 747682760227078164) (lf 1892515) (lf 1892515)) (node (lf 3375425) (lf 7969885243834116915238) (lf 3375425) (lf 3375425)))) (node (node (node (lf 13221666949) (lf 3408255) (lf 9445804941206451241048) (lf 13221666949)) (node (lf 57727112224777) (lf 9371657643955939688476) (lf 57727112224777) (lf 57727112224777)) (node (lf 57729259987013) (lf 9371765743541136310324) (lf 57729259987013) (lf 57729259987013)) (node (lf 1957999) (lf 972885282054144068) (lf 1957999) (lf 1957999))) (node (node (lf 1171471) (lf 107212987826206) (lf 1171471) (lf 1171471)) (node (lf 7717953587) (lf 1134992876326469660) (lf 7717953587) (lf 7717953587)) (node (lf 65426915254295) (lf 7896161332227578953792) (lf 65426915254295) (lf 65426915254295)) (node (lf 1040507) (lf 118756383326216) (lf 1040507) (lf 1040507))) (node (node (lf 100615985504407) (lf 116554675683395) (lf 100615985504407) (lf 100615985504407)) (node (lf 31339772813337) (lf 138549069316126) (lf 31339772813337) (lf 31339772813337)) (node (lf 1728715) (lf 139652339056726) (lf 1728715) (lf 1728715)) (node (lf 3293449) (lf 9445705824631253565460) (lf 3293449) (lf 3293449))) (node (node (lf 855771350710796430) (lf 9297942723055982067736) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 12684992669) (lf 94564443078700) (lf 12684992669) (lf 12684992669)) (node (lf 16443580645) (lf 16845553686) (lf 16443580645) (lf 16443580645)) (node (lf 3359055) (lf 135253084520516) (lf 3359055) (lf 3359055)))) (node (node (node (lf 13355786375) (lf 83568118751256) (lf 13355786375) (lf 13355786375)) (node (lf 1044936279962468488) (lf 774704903049543708) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 1663117) (lf 1144013269855109172) (lf 1663117) (lf 1663117)) (node (lf 70926084202601) (lf 1153059506604736582) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 9530605704) (lf 94568939372588) (lf 9530605704) (lf 9530605704)) (node (lf 64324987297813) (lf 1134992876326748188) (lf 64324987297813) (lf 64324987297813)) (node (lf 135804653068487) (lf 1135012667536048192) (lf 135804653068487) (lf 135804653068487)) (node (lf 2089087) (lf 8781532959386884407304) (lf 2089087) (lf 2089087))) (node (node (lf 1253401) (lf 16913031292) (lf 1253401) (lf 1253401)) (node (lf 101716973658265) (lf 819747497601056808) (lf 101716973658265) (lf 101716973658265)) (node (lf 2072797) (lf 10402988040) (lf 2072797) (lf 2072797)) (node (lf 3162407) (lf 8560036937906308562980) (lf 3162407) (lf 3162407))) (node (node (lf 319523) (lf 7822284261949826400280) (lf 319523) (lf 319523)) (node (lf 12953575599) (lf 139649520484396) (lf 12953575599) (lf 12953575599)) (node (lf 7986798663) (lf 828753601303609382) (lf 7986798663) (lf 7986798663)) (node (lf 3359067) (lf 135255500439656) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 1335429) (lf 3195245) (lf 8707755023276515573828) (lf 1335429)) (node (lf 8412526040113556504708) (lf 9371900836136794882072) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 565315) (lf 954858784151896110) (lf 565315) (lf 565315)) (node (lf 13282128667113555558440) (lf 16845946950) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 11342651529) (lf 954870333855924252) (lf 11342651529) (lf 11342651529)) (node (lf 130303739076749) (lf 7896017197248293535772) (lf 130303739076749) (lf 130303739076749)) (node (lf 16309182611) (lf 116560447045686) (lf 16309182611) (lf 16309182611)) (node (lf 139104664461525) (lf 1130538762775740532) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 99516339626131) (lf 12214362166) (lf 99516339626131) (lf 99516339626131)) (node (lf 31339772796967) (lf 7084360459103108497438) (lf 31339772796967) (lf 31339772796967)) (node (lf 12691760790363645214744) (lf 117655261069390) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 70927023611969) (lf 9445831918823750402056) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 119307280507029) (lf 6641539518842936737816) (lf 119307280507029) (lf 119307280507029)) (node (lf 1564843) (lf 139649252048936) (lf 1564843) (lf 1564843)) (node (lf 12987084341976450695256) (lf 1130531059214909452) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 3408183) (lf 101166210285606) (lf 3408183) (lf 3408183)))) (node (node (node (lf 2483134469) (lf 3342711) (lf 8707908146763358076998) (lf 2483134469)) (node (lf 8486285992611741450374) (lf 6346391615862070296604) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 56630687948871) (lf 9298122879135705120814) (lf 56630687948871) (lf 56630687948871)) (node (lf 1941613) (lf 1130511270958104632) (lf 1941613) (lf 1941613))) (node (node (lf 1155211) (lf 810734798842003486) (lf 1155211) (lf 1155211)) (node (lf 131403384971431) (lf 864776897878818844) (lf 131403384971431) (lf 131403384971431)) (node (lf 119311307415701) (lf 963875879145504832) (lf 119311307415701) (lf 119311307415701)) (node (lf 140204310323415) (lf 8707601867903835865096) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 7822230218758660702340) (lf 589891) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 135802102669463) (lf 10603839518) (lf 135802102669463) (lf 135802102669463)) (node (lf 1007691) (lf 14227865684) (lf 1007691) (lf 1007691)) (node (lf 3293443) (lf 9445705821332718682126) (lf 3293443) (lf 3293443))) (node (node (lf 1269907) (lf 7895981166252251250712) (lf 1269907) (lf 1269907)) (node (lf 4094074909) (lf 100067101294636) (lf 4094074909) (lf 4094074909)) (node (lf 1990851) (lf 1130504671472320532) (lf 1990851) (lf 1990851)) (node (lf 3522881) (lf 9445795906519405789222) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1006706695) (lf 3539327) (lf 9445804952201567518828) (lf 1006706695)) (node (lf 128104447402149) (lf 7084306414808068325404) (lf 128104447402149) (lf 128104447402149)) (node (lf 57729259986953) (lf 864790092018352180) (lf 57729259986953) (lf 57729259986953)) (node (lf 69826438324303) (lf 1130534361507938372) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 9961448981879698046982) (lf 13087522846) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 12148170899) (lf 954848890426392604) (lf 12148170899) (lf 12148170899)) (node (lf 103366625961301253300994070) (lf 9298113881832055013440) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 2056427) (lf 134149546344456) (lf 2056427) (lf 2056427))) (node (node (lf 118209782161559) (lf 1335392) (lf 118209782161559) (lf 118209782161559)) (node (lf 35737953542185) (lf 774711501327269928) (lf 35737953542185) (lf 35737953542185)) (node (lf 1663131) (lf 139646433362016) (lf 1663131) (lf 1663131)) (node (lf 3244303) (lf 101165136543766) (lf 3244303) (lf 3244303))) (node (node (lf 8191210140077751713934) (lf 810731502253277208) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1564735) (lf 954857686519414828) (lf 1564735) (lf 1564735)) (node (lf 15906676933) (lf 1130512368188047382) (lf 15906676933) (lf 15906676933)) (node (lf 3539279) (lf 129755660517446) (lf 3539279) (lf 3539279)))) (node (node (node (lf 11208417415) (lf 89620399128600) (lf 11208417415) (lf 11208417415)) (node (lf 11745468587) (lf 774704905331245084) (lf 11745468587) (lf 11745468587)) (node (lf 1941725) (lf 864791188845625398) (lf 1941725) (lf 1941725)) (node (lf 1657395039200723052) (lf 1130534362850115672) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 12013707411) (lf 95668451278894) (lf 12013707411) (lf 12013707411)) (node (lf 93091568025196665124454420) (lf 9372080982320913285148) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 9076798002144061571222) (lf 9372081002112122585152) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 115457138711704186634616894) (lf 8707754990291166740488) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 48929945346069) (lf 5829873772398985314328) (lf 48929945346069) (lf 48929945346069)) (node (lf 864792845495894168) (lf 9298023796645367906344) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 6510338135) (lf 1130512367248523272) (lf 6510338135) (lf 6510338135)) (node (lf 3309863) (lf 107763145932836) (lf 3309863) (lf 3309863))) (node (node (lf 1466531) (lf 105563317338136) (lf 1466531) (lf 1466531)) (node (lf 12819292319) (lf 7084369475098456277038) (lf 12819292319) (lf 12819292319)) (node (lf 16577798375) (lf 891803996086911014) (lf 16577798375) (lf 16577798375)) (node (lf 3490139) (lf 140753327095916) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 1597575) (lf 3375473) (lf 8707836088069808390212) (lf 1597575)) (node (lf 30239724199943) (lf 9298122867041077215256) (lf 30239724199943) (lf 30239724199943)) (node (lf 1614019) (lf 1144009971320029230) (lf 1614019) (lf 1614019)) (node (lf 128108541542568) (lf 16846225512) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 13624254603) (lf 107212853608476) (lf 13624254603) (lf 13624254603)) (node (lf 1062952877763674252) (lf 7084369465202851627036) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 48933972254741) (lf 117659958689846) (lf 48933972254741) (lf 48933972254741)) (node (lf 1135041812513980628) (lf 76974940848136) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 99516339658901) (lf 954868679756505152) (lf 99516339658901) (lf 99516339658901)) (node (lf 30239992635415) (lf 98966650126366) (lf 30239992635415) (lf 30239992635415)) (node (lf 119311374647448) (lf 7516979278) (lf 119311374647448) (lf 119311374647448)) (node (lf 70926084087873) (lf 91268860657676) (lf 70926084087873) (lf 70926084087873))) (node (node (lf 101715094446217) (lf 7895918115857467949080) (lf 101715094446217) (lf 101715094446217)) (node (lf 1466523) (lf 7822203208151649861676) (lf 1466523) (lf 1466523)) (node (lf 1892581) (lf 16845488142) (lf 1892581) (lf 1892581)) (node (lf 3522871) (lf 127554489745446) (lf 3522871) (lf 3522871)))) (node (node (node (lf 4630814725) (lf 3375485) (lf 9445795924111591833670) (lf 4630814725)) (node (lf 31338833174565) (lf 7084261378811794538524) (lf 31338833174565) (lf 31338833174565)) (node (lf 98531217821735768159698950) (lf 1135002771931267118) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 13429734148749317144620) (lf 1044936279022436408) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 1155205) (lf 878307491057238046) (lf 1155205) (lf 1155205)) (node (lf 1071961176664260774) (lf 963856087936204828) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 8117540287063797563540) (lf 1144019866924679232) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 1144050111280365782) (lf 6789149491433807593480) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 47830836387863) (lf 10939531342) (lf 47830836387863) (lf 47830836387863)) (node (lf 9076653869361651925158) (lf 9298113863140357341214) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1810643) (lf 139652204838996) (lf 1810643) (lf 1810643)) (node (lf 3449251) (lf 101165002326036) (lf 3449251) (lf 3449251))) (node (node (lf 85837127663780156267462668) (lf 9371720692151699734552) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 8389107741) (lf 7896071249239915102252) (lf 8389107741) (lf 8389107741)) (node (lf 7315726437) (lf 1130512368053829652) (lf 7315726437) (lf 7315726437)) (node (lf 3260741) (lf 129754720993336) (lf 3260741) (lf 3260741)))) (node (node (node (lf 2617368583) (lf 711652308504789016) (lf 2617368583) (lf 2617368583)) (node (lf 101716168319113) (lf 756690506821730332) (lf 101716168319113) (lf 101716168319113)) (node (lf 57730333745161) (lf 98962489589812) (lf 57730333745161) (lf 57730333745161)) (node (lf 140203773452463) (lf 1153029265336860699) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 10671480967) (lf 783718705078321192) (lf 10671480967) (lf 10671480967)) (node (lf 1482805) (lf 963856088607408156) (lf 1482805) (lf 1482805)) (node (lf 119311441748119) (lf 117660629778496) (lf 119311441748119) (lf 119311441748119)) (node (lf 114852675792889672658288700) (lf 7305739390291907379208) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 118208171532423) (lf 139648916504672) (lf 118208171532423) (lf 118208171532423)) (node (lf 106115288719541) (lf 95668786282536) (lf 106115288719541) (lf 106115288719541)) (node (lf 8389402717) (lf 16912449648) (lf 8389402717) (lf 8389402717)) (node (lf 3391773) (lf 129752439291926) (lf 3391773) (lf 3391773))) (node (node (lf 4362330137) (lf 819738700300075032) (lf 4362330137) (lf 4362330137)) (node (lf 8523358271) (lf 117659287601196) (lf 8523358271) (lf 8523358271)) (node (lf 15369543845) (lf 1130537656955863062) (lf 15369543845) (lf 15369543845)) (node (lf 3359063) (lf 127557845188696) (lf 3359063) (lf 3359063)))) (node (node (node (lf 40134926082057) (lf 1144003925751349272) (lf 40134926082057) (lf 40134926082057)) (node (lf 15772016811) (lf 6715398554930970476572) (lf 15772016811) (lf 15772016811)) (node (lf 1062970471896088716) (lf 864791191529979958) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 7986913395) (lf 1153040260453589080) (lf 7986913395) (lf 7986913395))) (node (node (lf 7748434236364146507923) (lf 1144009973803499566) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 103916265447589) (lf 9371702681051725103134) (lf 103916265447589) (lf 103916265447589)) (node (lf 1777753) (lf 14362001480) (lf 1777753) (lf 1777753)) (node (lf 141304358887647) (lf 8707836055084459556872) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 31337759301641) (lf 6715317487938654404632) (lf 31337759301641) (lf 31337759301641)) (node (lf 499755) (lf 11274879016) (lf 499755) (lf 499755)) (node (lf 6376054863) (lf 1130534357481406472) (lf 6376054863) (lf 6376054863)) (node (lf 3457325) (lf 129753378816036) (lf 3457325) (lf 3457325))) (node (node (lf 88255274414891845003001860) (lf 954846689524039704) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 17114325151) (lf 100067235512366) (lf 17114325151) (lf 17114325151)) (node (lf 16040911047) (lf 1130531060959739942) (lf 16040911047) (lf 16040911047)) (node (lf 3473761) (lf 7305793459875714990136) (lf 3473761) (lf 3473761))))) (node (node (node (node (lf 1597587) (lf 3506545) (lf 9003074065242245660740) (lf 1597587)) (node (lf 100617059377319) (lf 1143997876692320280) (lf 100617059377319) (lf 100617059377319)) (node (lf 1613893) (lf 7896161322331974303790) (lf 1613893) (lf 1613893)) (node (lf 15638233256) (lf 15973179502) (lf 15638233256) (lf 15638233256))) (node (node (lf 1155085) (lf 13087506460) (lf 1155085) (lf 1155085)) (node (lf 25841409253391) (lf 819740900531290140) (lf 25841409253391) (lf 25841409253391)) (node (lf 102762089264516544363790356) (lf 1135007169977778230) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 9298262528114529304756) (lf 6124994647185017716744) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 117110136316053) (lf 12886237248) (lf 117110136316053) (lf 117110136316053)) (node (lf 93696104730989123407855654) (lf 7822284265248361283614) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14564360344) (lf 917582) (lf 14564360344) (lf 14564360344)) (node (lf 141304291885248) (lf 127552744914956) (lf 141304291885248) (lf 141304291885248))) (node (node (lf 828746454143238280) (lf 9297870665461944008728) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 2056347) (lf 810742496161595436) (lf 2056347) (lf 2056347)) (node (lf 1876131) (lf 1130512367651176462) (lf 1876131) (lf 1876131)) (node (lf 3391803) (lf 135251071254566) (lf 3391803) (lf 3391803)))) (node (node (node (lf 13221568645) (lf 3473789) (lf 8781695132953935151192) (lf 13221568645)) (node (lf 57728185999399) (lf 711654509474201628) (lf 57728185999399) (lf 57728185999399)) (node (lf 126457193447558) (lf 139649654702126) (lf 126457193447558) (lf 126457193447558)) (node (lf 139104127590573) (lf 1130538758749208632) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 95118293049477) (lf 89620801650718) (lf 95118293049477) (lf 95118293049477)) (node (lf 8781505959233624260750) (lf 963856087936253980) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 9003002018649834291348) (lf 105560633098304) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 1144050110474928310) (lf 9445480638052814864392) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 87421443301523) (lf 639043) (lf 87421443301523) (lf 87421443301523)) (node (lf 9076653868811560468630) (lf 1134993975838244894) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1827027) (lf 14362214486) (lf 1827027) (lf 1827027)) (node (lf 3383707) (lf 140747421515796) (lf 3383707) (lf 3383707))) (node (node (lf 990895282651873420) (lf 7822203197156533583896) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 16980123837) (lf 9298023798844391161900) (lf 16980123837) (lf 16980123837)) (node (lf 7852564549) (lf 1130538756333289492) (lf 7852564549) (lf 7852564549)) (node (lf 3211591) (lf 118760409858116) (lf 3211591) (lf 3211591)))) (node (node (node (lf 4765048839) (lf 864780748853870616) (lf 4765048839) (lf 4765048839)) (node (lf 828755251310133384) (lf 6641602571436743295004) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 1925323) (lf 954862083492184116) (lf 1925323) (lf 1925323)) (node (lf 139654017663150) (lf 1044943975603830854) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 9597722761) (lf 92369916395560) (lf 9597722761) (lf 9597722761)) (node (lf 64324987412517) (lf 10469769244) (lf 64324987412517) (lf 64324987412517)) (node (lf 119311441649815) (lf 12885688384) (lf 119311441649815) (lf 119311441649815)) (node (lf 9445872513900345131196) (lf 7305793433487435923464) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 7896026205551489900690) (lf 138551552344176) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 106115288719513) (lf 7822230227550390878248) (lf 106115288719513) (lf 106115288719513)) (node (lf 8389369885) (lf 1130481580922486792) (lf 8389369885) (lf 8389369885)) (node (lf 3178789) (lf 8707836062781040951318) (lf 3178789) (lf 3178789))) (node (node (lf 6509797401) (lf 9297978751853001097240) (lf 6509797401) (lf 6509797401)) (node (lf 4228243487) (lf 1135001672419639340) (lf 4228243487) (lf 4228243487)) (node (lf 7047274567) (lf 882795697320525860) (lf 7047274567) (lf 7047274567)) (node (lf 3178841) (lf 135254426697816) (lf 3178841) (lf 3178841)))) (node (node (node (lf 79791760605869319544422404) (lf 878294296783290396) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 59926403915789) (lf 7895990175650529263644) (lf 59926403915789) (lf 59926403915789)) (node (lf 12322920488879339946054) (lf 12214403126) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 16577880275) (lf 1130537662458789992) (lf 16577880275) (lf 16577880275))) (node (node (lf 46732801155093) (lf 98962489499700) (lf 46732801155093) (lf 46732801155093)) (node (lf 134702322458773) (lf 94568603549726) (lf 134702322458773) (lf 134702322458773)) (node (lf 53332287348809) (lf 139646433361992) (lf 53332287348809) (lf 53332287348809)) (node (lf 9445881521099197104318) (lf 8707908112678497615880) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 5972893717) (lf 7895909108658213191704) (lf 5972893717) (lf 5972893717)) (node (lf 417835) (lf 116559507521576) (lf 417835) (lf 417835)) (node (lf 6375989279) (lf 1130484879725854732) (lf 6375989279) (lf 6375989279)) (node (lf 3457327) (lf 140748495257636) (lf 3457327) (lf 3457327))) (node (node (lf 125906229469349) (lf 10201186328) (lf 125906229469349) (lf 125906229469349)) (node (lf 141300197744825) (lf 7822284274044454305838) (lf 141300197744825) (lf 141300197744825)) (node (lf 15503777959) (lf 1130537658029604902) (lf 15503777959) (lf 15503777959)) (node (lf 3195235) (lf 8560181064089500958776) (lf 3195235) (lf 3195235)))))) (node (node (node (node (node (lf 1106053) (lf 3228009) (lf 9445804923614265196600) (lf 1106053)) (node (lf 8412526040113757855906) (lf 954846691403137048) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 140750441922748) (lf 9298023799943902789678) (lf 140750441922748) (lf 140750441922748)) (node (lf 13282160193960349040712) (lf 13154607172) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 10268778629) (lf 864780749122306076) (lf 10268778629) (lf 10268778629)) (node (lf 95119232770189) (lf 9371729701549977747484) (lf 95119232770189) (lf 95119232770189)) (node (lf 14430150867) (lf 12214452278) (lf 14430150867) (lf 14430150867)) (node (lf 68727329169461) (lf 1130538762373087342) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 86321931657363) (lf 107214598111286) (lf 86321931657363) (lf 86321931657363)) (node (lf 9002857884217955877012) (lf 783713203023888414) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 48933972287513) (lf 1135023662652096590) (lf 48933972287513) (lf 48933972287513)) (node (lf 70927023841345) (lf 9445795890026731372552) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 48932092846089) (lf 9371648634557661675544) (lf 48932092846089) (lf 48932092846089)) (node (lf 1548443) (lf 1144006672785342504) (lf 1548443) (lf 1548443)) (node (lf 6510338137) (lf 891797947766325260) (lf 6510338137) (lf 6510338137)) (node (lf 3424565) (lf 8707755005684329529380) (lf 3424565) (lf 3424565)))) (node (node (node (lf 2483101701) (lf 3252619) (lf 8707836089169320017990) (lf 2483101701)) (node (lf 100617059360903) (lf 139648178307096) (lf 100617059360903) (lf 100617059360903)) (node (lf 1026937276495052932) (lf 963865984212058158) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16040943819) (lf 16846340214) (lf 16040943819) (lf 16040943819))) (node (node (lf 1206988891270258692) (lf 878294296917508126) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 11142328850567594852366) (lf 7822284264148849655836) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 117112149942421) (lf 139650191573046) (lf 117112149942421) (lf 117112149942421)) (node (lf 13798700558169410289718) (lf 6789140484234552836104) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 6641530511650192507012) (lf 117660831105096) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 101717107957911) (lf 10603790366) (lf 101717107957911) (lf 101717107957911)) (node (lf 778323) (lf 963886876006727764) (lf 778323) (lf 778323)) (node (lf 3195139) (lf 90169483231246) (lf 3195139) (lf 3195139))) (node (node (lf 253979) (lf 6715389545532692463640) (lf 253979) (lf 253979)) (node (lf 4362575901) (lf 819749695416352812) (lf 4362575901) (lf 4362575901)) (node (lf 1990891) (lf 1130494775867523092) (lf 1990891) (lf 1990891)) (node (lf 3408193) (lf 8560181054193896308774) (lf 3408193) (lf 3408193)))) (node (node (node (lf 13221798021) (lf 3441023) (lf 9445831962804215513176) (lf 13221798021)) (node (lf 57728185999369) (lf 6346436651858344083484) (lf 57728185999369) (lf 57728185999369)) (node (lf 40136939708425) (lf 864790089736650804) (lf 40136939708425) (lf 40136939708425)) (node (lf 69826572574799) (lf 1130522266879852612) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 43433863536651) (lf 10603487262) (lf 43433863536651) (lf 43433863536651)) (node (lf 3691405331) (lf 1144000075715428380) (lf 3691405331) (lf 3691405331)) (node (lf 65426781003847) (lf 954868680561950784) (lf 65426781003847) (lf 65426781003847)) (node (lf 2072827) (lf 127552476479496) (lf 2072827) (lf 2072827))) (node (node (lf 118208171548823) (lf 14228414548) (lf 118208171548823) (lf 118208171548823)) (node (lf 35737953558569) (lf 139648580960286) (lf 35737953558569) (lf 35737953558569)) (node (lf 2056403) (lf 9372081014206750490710) (lf 2056403) (lf 2056403)) (node (lf 3195149) (lf 90170020102166) (lf 3195149) (lf 3195149))) (node (node (lf 999886538786652302) (lf 9371729699350954491928) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 16980091053) (lf 11543363628) (lf 16980091053) (lf 16980091053)) (node (lf 15638241477) (lf 828747553654112278) (lf 15638241477) (lf 15638241477)) (node (lf 3408207) (lf 140750642741316) (lf 3408207) (lf 3408207)))) (node (node (node (lf 10134610055) (lf 954846689523949592) (lf 10134610055) (lf 10134610055)) (node (lf 1044936279962452104) (lf 7822194192156302082076) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 1810629) (lf 12080513076) (lf 1810629) (lf 1810629)) (node (lf 70926084186217) (lf 1044953871208480856) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 1204243) (lf 11544059948) (lf 1204243) (lf 1204243)) (node (lf 93089501971846011145191444) (lf 1144000075715706908) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 135804116066455) (lf 1144019866925006912) (lf 135804116066455) (lf 135804116066455)) (node (lf 70927023792239) (lf 9445615746041636225032) (lf 70927023792239) (lf 70927023792239))) (node (node (lf 1677910037) (lf 17046986878) (lf 1677910037) (lf 1677910037)) (node (lf 106115288604825) (lf 100066832859176) (lf 106115288604825) (lf 106115288604825)) (node (lf 1810589) (lf 16845438984) (lf 1810589) (lf 1810589)) (node (lf 3211559) (lf 8781397866791225835556) (lf 3211559) (lf 3211559))) (node (node (lf 1351843) (lf 7896071238244798824472) (lf 1351843) (lf 1351843)) (node (lf 12953575583) (lf 9372080991117006307372) (lf 12953575583) (lf 12953575583)) (node (lf 7986798631) (lf 1130504672680280102) (lf 7986798631) (lf 7986798631)) (node (lf 3391835) (lf 140753058660456) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 1597573) (lf 3244397) (lf 8781541999571487998020) (lf 1597573)) (node (lf 1368103) (lf 963853889584152600) (lf 1368103) (lf 1368103)) (node (lf 581699) (lf 963865983540854830) (lf 581699) (lf 581699)) (node (lf 13282160193960348811304) (lf 14496784472) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 756688309476966532) (lf 89620667432988) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 846771849111306380) (lf 810733701276532764) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 8929188018558074372242) (lf 9298113876334496874550) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 139104664461493) (lf 1153059509691744372) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 117108525670547) (lf 13087719478) (lf 117108525670547) (lf 117108525670547)) (node (lf 31339772698647) (lf 810734799580200990) (lf 31339772698647) (lf 31339772698647)) (node (lf 12691792317210438467608) (lf 14362001486) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 70926889525345) (lf 82472767504396) (lf 70926889525345) (lf 70926889525345))) (node (node (lf 101715094462601) (lf 6715326495137909162008) (lf 101715094462601) (lf 101715094462601)) (node (lf 1564827) (lf 6715398563727063498796) (lf 1564827) (lf 1564827)) (node (lf 843877) (lf 1130538755796418572) (lf 843877) (lf 843877)) (node (lf 3424567) (lf 107763280150566) (lf 3424567) (lf 3424567)))) (node (node (node (lf 4630618117) (lf 3449251) (lf 8781695123058330501190) (lf 4630618117)) (node (lf 8486322021408760414342) (lf 6420178592157042720796) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 47834057990151) (lf 9371909855430677545006) (lf 47834057990151) (lf 47834057990151)) (node (lf 62129722712109) (lf 891813891691561016) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 11610988683) (lf 878301993499017246) (lf 11610988683) (lf 11610988683)) (node (lf 131403384971407) (lf 105563585773596) (lf 131403384971407) (lf 131403384971407)) (node (lf 121510330671253) (lf 105559559307328) (lf 121510330671253) (lf 121510330671253)) (node (lf 140204310323383) (lf 8781388844198808289288) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 7822230220957885309060) (lf 1597512) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 135801968418967) (lf 1144001175227056158) (lf 135801968418967) (lf 135801968418967)) (node (lf 614427) (lf 14227996756) (lf 614427) (lf 614427)) (node (lf 3326211) (lf 90169885884436) (lf 3326211) (lf 3326211))) (node (node (lf 1269899) (lf 774702705234247704) (lf 1269899) (lf 1269899)) (node (lf 8389107765) (lf 864785691287486508) (lf 8389107765) (lf 8389107765)) (node (lf 1990819) (lf 882790749048438804) (lf 1990819) (lf 1990819)) (node (lf 3547567) (lf 9076870032243798425638) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1543577607) (lf 734172511369134104) (lf 9445840982098098176110) (lf 1543577607)) (node (lf 101716168335497) (lf 756690504137375772) (lf 101716168335497) (lf 101716168335497)) (node (lf 57730333745221) (lf 105565196386356) (lf 57730333745221) (lf 57730333745221)) (node (lf 69826438094895) (lf 1098986069003108379) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 9961593105863866925062) (lf 1135014319085289502) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 16308936883) (lf 116558702215196) (lf 16308936883) (lf 16308936883)) (node (lf 103367511432038939215151126) (lf 9371900858127027437632) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2072701) (lf 135249057988616) (lf 2072701) (lf 2072701))) (node (node (lf 100615985488019) (lf 786499) (lf 100615985488019) (lf 100615985488019)) (node (lf 35737953542169) (lf 94569274638376) (lf 35737953542169) (lf 35737953542169)) (node (lf 9224371956932425629850) (lf 16912449632) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3277077) (lf 107762206408726) (lf 3277077) (lf 3277077))) (node (node (lf 2080612377) (lf 98966247473176) (lf 2080612377) (lf 2080612377)) (node (lf 4362592311) (lf 116559775957036) (lf 4362592311) (lf 4362592311)) (node (lf 15906676901) (lf 1130531059885998102) (lf 15906676901) (lf 15906676901)) (node (lf 3375445) (lf 130855172161606) (lf 3375445) (lf 3375445)))) (node (node (node (lf 13355901063) (lf 10939990040) (lf 13355901063) (lf 13355901063)) (node (lf 11611234443) (lf 94568469331996) (lf 11611234443) (lf 11611234443)) (node (lf 1810573) (lf 7822284278442500816950) (lf 1810573) (lf 1810573)) (node (lf 1657395039200723048) (lf 1130537661385048152) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 12013723795) (lf 11678277678) (lf 12013723795) (lf 12013723795)) (node (lf 101716973740197) (lf 7084306415907579953182) (lf 101716973740197) (lf 101716973740197)) (node (lf 9076770979996205891734) (lf 7516831816) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 115457138711704186097745982) (lf 8781541966586139164680) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 1677910025) (lf 6346382606463792283672) (lf 1677910025) (lf 1677910025)) (node (lf 864792845361676440) (lf 954855485617012776) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 6510338127) (lf 1130522262853320712) (lf 6510338127) (lf 6510338127)) (node (lf 3326247) (lf 108862657576996) (lf 3326247) (lf 3326247))) (node (node (lf 1351717) (lf 9298023787849274884120) (lf 1351717) (lf 1351717)) (node (lf 17114325175) (lf 819750794927980590) (lf 17114325175) (lf 17114325175)) (node (lf 15638257863) (lf 1130512369261789222) (lf 15638257863) (lf 15638257863)) (node (lf 3318163) (lf 135255903092846) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1335435) (lf 3408241) (lf 9445705851019532632132) (lf 1335435)) (node (lf 88859811084653856798556166) (lf 9371909843336049639448) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1630403) (lf 963865983540903982) (lf 1630403) (lf 1630403)) (node (lf 128108541542568) (lf 15838961772) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 11476787339) (lf 10469269532) (lf 11476787339) (lf 11476787339)) (node (lf 8707709974640019669132) (lf 819740899323330588) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 64327403610133) (lf 9298122883533751631926) (lf 64327403610133) (lf 64327403610133)) (node (lf 1135041812513980596) (lf 78074452492296) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 117108525703317) (lf 105564055797824) (lf 117108525703317) (lf 117108525703317)) (node (lf 65424633258023) (lf 819742000042917918) (lf 65424633258023) (lf 65424633258023)) (node (lf 119311374647448) (lf 786510) (lf 119311374647448) (lf 119311374647448)) (node (lf 141304359002305) (lf 101164465455116) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 119307280490633) (lf 711652310450946072) (lf 119307280490633) (lf 119307280490633)) (node (lf 2056371) (lf 783720899605282860) (lf 2056371) (lf 2056371)) (node (lf 1925349) (lf 828747553117241358) (lf 1925349) (lf 1925349)) (node (lf 3178809) (lf 129753513033766) (lf 3178809) (lf 3178809)))) (node (node (node (lf 9463472261) (lf 3391869) (lf 9445804931310846591046) (lf 9463472261)) (node (lf 22542605918217) (lf 711654508266242076) (lf 22542605918217) (lf 22542605918217)) (node (lf 127008023044231) (lf 1144009971320225838) (lf 127008023044231) (lf 127008023044231)) (node (lf 16980484331) (lf 1130531062167699512) (lf 16980484331) (lf 16980484331))) (node (node (lf 11611119757) (lf 107212987547678) (lf 11611119757) (lf 11611119757)) (node (lf 1071952929991475342) (lf 85769423749148) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 9003002018649834406036) (lf 954868679756595264) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1144050111280365750) (lf 7305658325498614562824) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 47832447000599) (lf 6443089987) (lf 47832447000599) (lf 47832447000599)) (node (lf 9076653869361651925142) (lf 963857188119035934) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1810635) (lf 9372081013107238862932) (lf 1810635) (lf 1810635)) (node (lf 3482023) (lf 108861583835156) (lf 3482023) (lf 3482023))) (node (node (lf 846763051944411276) (lf 6715398552731947221016) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 12953559221) (lf 864785692898099244) (lf 12953559221) (lf 12953559221)) (node (lf 7852597349) (lf 1130522263658627092) (lf 7852597349) (lf 7852597349)) (node (lf 3293509) (lf 135252279214136) (lf 3293509) (lf 3293509)))) (node (node (node (lf 4764852231) (lf 878288798956634136) (lf 4764852231) (lf 4764852231)) (node (lf 128105521160357) (lf 92369446043676) (lf 128105521160357) (lf 128105521160357)) (node (lf 1663051) (lf 98963563331636) (lf 1663051) (lf 1663051)) (node (lf 139654017663206) (lf 1153059506470518852) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 11745222791) (lf 92363808899107) (lf 11745222791) (lf 11745222791)) (node (lf 31339638579237) (lf 117658213859356) (lf 31339638579237) (lf 31339638579237)) (node (lf 122610110881991) (lf 9298122889031309770816) (lf 122610110881991) (lf 122610110881991)) (node (lf 114852675792889672121417788) (lf 8560117987306438590472) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 118209782210711) (lf 1335408) (lf 118209782210711) (lf 118209782210711)) (node (lf 101717107974313) (lf 6715425583125804515368) (lf 101717107974313) (lf 101717107974313)) (node (lf 6510321693) (lf 17046683760) (lf 6510321693) (lf 6510321693)) (node (lf 3490077) (lf 135249997512726) (lf 3490077) (lf 3490077))) (node (node (lf 6509813785) (lf 7896026202248525037592) (lf 6509813785) (lf 6509813785)) (node (lf 4228309039) (lf 9298122878036193493036) (lf 4228309039) (lf 4228309039)) (node (lf 1892455) (lf 1130538756467507222) (lf 1892455) (lf 1892455)) (node (lf 3424599) (lf 129756868477016) (lf 3424599) (lf 3424599)))) (node (node (node (lf 9740061028098481635332) (lf 734173611149213724) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 8633859947400709554314) (lf 7084333436405832597532) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 61028197556295) (lf 105565330604086) (lf 61028197556295) (lf 61028197556295)) (node (lf 7852679251) (lf 1153059507812696152) (lf 7852679251) (lf 7852679251))) (node (node (lf 1220629) (lf 864790088998453300) (lf 1220629) (lf 1220629)) (node (lf 101716973625493) (lf 7084324430306089467934) (lf 101716973625493) (lf 101716973625493)) (node (lf 53332287348821) (lf 786504) (lf 53332287348821) (lf 53332287348821)) (node (lf 9445881521099734106334) (lf 8781623031379431981064) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 48929945346057) (lf 7084252369413516525592) (lf 48929945346057) (lf 48929945346057)) (node (lf 516147) (lf 1134999473396187176) (lf 516147) (lf 516147)) (node (lf 8523604055) (lf 1130537656016338952) (lf 8523604055) (lf 8523604055)) (node (lf 3359023) (lf 130852890460196) (lf 3359023) (lf 3359023))) (node (node (lf 99517413531813) (lf 963853888912998424) (lf 99517413531813) (lf 99517413531813)) (node (lf 1581121) (lf 9371765740242601426990) (lf 1581121) (lf 1581121)) (node (lf 16040911015) (lf 1130533259983028262) (lf 16040911015) (lf 16040911015)) (node (lf 3490145) (lf 8560172056890246201400) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 7158066364012550996100) (lf 3178869) (lf 9445795923012080205892) (lf 7158066364012550996100)) (node (lf 96218610196615) (lf 10201464856) (lf 96218610196615) (lf 96218610196615)) (node (lf 11953940559313576148996) (lf 954858784957300782) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7449976939) (lf 15972917358) (lf 7449976939) (lf 7449976939))) (node (node (lf 24740957888523) (lf 1135014318951071772) (lf 24740957888523) (lf 24740957888523)) (node (lf 61026049777679) (lf 100066027552796) (lf 61026049777679) (lf 61026049777679)) (node (lf 102762974726248130400632852) (lf 1144014369366736950) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1135041811574325428) (lf 82472499068936) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 99516339626117) (lf 12885450816) (lf 99516339626117) (lf 99516339626117)) (node (lf 93696104730989123407855638) (lf 864777997390446622) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 778333) (lf 138546787516494) (lf 778333) (lf 778333)) (node (lf 141304291885248) (lf 134149814779916) (lf 141304291885248) (lf 141304291885248))) (node (node (lf 972861642219094152) (lf 9371657641756916432920) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 9224227824150015983770) (lf 7896017206044386557996) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1925351) (lf 1044920335231418382) (lf 1925351) (lf 1925351)) (node (lf 3473723) (lf 140748629475366) (lf 3473723) (lf 3473723)))) (node (node (node (lf 10000375941) (lf 3506557) (lf 9003056061838852423768) (lf 10000375941)) (node (lf 57727112241161) (lf 711654510547943452) (lf 57727112241161) (lf 57727112241161)) (node (lf 1035945575395639430) (lf 819754093462863924) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15906676909) (lf 1153059505665212472) (lf 15906676909) (lf 15906676909))) (node (node (lf 10537246853) (lf 86867861594142) (lf 10537246853) (lf 10537246853)) (node (lf 1466419) (lf 85768350056476) (lf 1466419) (lf 1466419)) (node (lf 1761367) (lf 12885540928) (lf 1761367) (lf 1761367)) (node (lf 9372058511608756486326) (lf 101164197019656) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 100615582834835) (lf 1597518) (lf 100615582834835) (lf 100615582834835)) (node (lf 1515577) (lf 10604118046) (lf 1515577) (lf 1515577)) (node (lf 1827019) (lf 1135024762163953750) (lf 1827019) (lf 1827019)) (node (lf 3178761) (lf 8560262109091584475156) (lf 3178761) (lf 3178761))) (node (node (lf 1302559) (lf 7895990173451506008088) (lf 1302559) (lf 1302559)) (node (lf 12685058221) (lf 9371810775139363586092) (lf 12685058221) (lf 12685058221)) (node (lf 7852564517) (lf 1153059503249293332) (lf 7852564517) (lf 7852564517)) (node (lf 3260743) (lf 127556503011396) (lf 3260743) (lf 3260743)))) (node (node (node (lf 9597689991) (lf 864774695835664408) (lf 9597689991) (lf 9597689991)) (node (lf 1044936279962468516) (lf 6715389547731715719196) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 1663115) (lf 117659824472116) (lf 1663115) (lf 1663115)) (node (lf 139654017630382) (lf 1130531063107223622) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 1171597) (lf 11275624488) (lf 1171597) (lf 1171597)) (node (lf 31339638464533) (lf 1134992876326617116) (lf 31339638464533) (lf 31339638464533)) (node (lf 135804250415255) (lf 1135012667535917120) (lf 135804250415255) (lf 135804250415255)) (node (lf 9445872513900345000124) (lf 7969876220142187741192) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 7896026202252887867526) (lf 139648916504688) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 101717107875993) (lf 810740298346299432) (lf 101717107875993) (lf 101717107875993)) (node (lf 1810645) (lf 1130484879457419272) (lf 1810645) (lf 1810645)) (node (lf 3195173) (lf 91270471270436) (lf 3195173) (lf 3195173))) (node (node (lf 6510092317) (lf 9371765728147973521432) (lf 6510092317) (lf 6510092317)) (node (lf 8523341871) (lf 1144008871808598060) (lf 8523341871) (lf 8523341871)) (node (lf 7047274535) (lf 891802896575283236) (lf 7047274535) (lf 7047274535)) (node (lf 3211609) (lf 140751984918616) (lf 3211609) (lf 3211609)))) (node (node (node (lf 9740205152083657170950) (lf 878296495806578716) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 11068316684945203691532) (lf 783712103512260636) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 12322920488879339945998) (lf 1135007169977581622) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16577880243) (lf 1130538761970434152) (lf 16577880243) (lf 16577880243))) (node (node (lf 46732801187861) (lf 12080930868) (lf 46732801187861) (lf 46732801187861)) (node (lf 6936804533563976614036) (lf 6715398556030482104350) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 53332287348761) (lf 16912449608) (lf 53332287348761) (lf 53332287348761)) (node (lf 9408965512754617893054) (lf 8781695088973470040072) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 48929945329673) (lf 702645111196188696) (lf 48929945329673) (lf 48929945329673)) (node (lf 94905178124558540946620442) (lf 117659019165736) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 8523603999) (lf 1130485979237498892) (lf 8523603999) (lf 8523603999)) (node (lf 3506479) (lf 7305739405685070168100) (lf 3506479) (lf 3506479))) (node (node (lf 99517413499013) (lf 1134990677303214104) (lf 99517413499013) (lf 99517413499013)) (node (lf 141300197728441) (lf 7896071250339426730030) (lf 141300197728441) (lf 141300197728441)) (node (lf 9076870068535266164902) (lf 1130538757541249062) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3309923) (lf 8707755016679445807160) (lf 3309923) (lf 3309923)))))))
set_option maxRecDepth 524288 in
private def p25194 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xe7a8bfc0e9027545f62f78762a2f7168c2d2801ea2f30c9c1cf515ba2b61f02270c4e10a9d45de26f815ea253014c8b0482d8f4620b23fec8330ffa164a30cc64b1aad08be0f4822e810317bc2e3861880ff179c894400180fe00040405175865608ba8b9c40d005210828b8c6210cb545be0c590f0a2cf10548b3516d84ea0e7a278c02909e145ae0f285e7063208628b4c5c50d35459e0228426a2cb07942f48218a1f717c487d51638f82456c10b5161881e17942608432a2bf0fd48a5c58503911d9618782e30eca452a8aec7b30f79456e3f7876ca2b316d430644d589b213542a744f1881a16f4249842089df13bc29e84f0a0db01c48365157890e13b28aac495084117462e884ab222141c620a9070a2a70c648a551518bca132421947458fde1d128a7c191087f0184047433b8bf2019421f433986720e2c19d514b83ca452a413c3e921311d36413874ca29b002c0038158a297177c02c82188873105c21c514983ca03a40b5830f0432451e09d876b10261d42184c06b08790c161848383060942fe03890bea28b051c2c184eca287136c21c41618b8e184a0aec161002205728a0c1e70082081234fc0eb024d1a6634f85990d31206e41e877590361dd289fc5dd0c1944f613582a6a277175410644a7894e153a41bc2a7106e20e43bc506f87d60cca35ec0eb02b507ce15386c520dd00b60f1802d04fa07ca35cc6b90b421af2886c37f221a20d2846c1ab211a153a898c10f226144e61f290d28f4321341bf87af0f4144de18f9135908e1e3e417878ea26717cc37986b6a263158c829512f8d6e1ad419884eaa25b0cb427541bd835206f2410c833104144ae0f5826f003d44a61888218a24f0f9420051258bd210c62078430a247103c02e843282530114094512183d217dc2d8511f83ca05bc18c80770432447632f873e8ebf1d7c4198740a237197c40151198f7620c439f511784da0aca88ac49b222720ec3e9c82f0fa5418e3619062a223105401e84268cfb16c4365867d0a9d443e2f58614a21b210c3cd510b87a20fea369c3a90da5107e206841ea21320c43dd510783a6262a882c1e303e51b4e36186d28f2f17ac309476586a61d944188796a2071a4436f510181d604a287fc58507ea1bf283ac3ed20e9354e36485810d621bea345c68d0d1616c20e4c1ab0391336e2a985030b191ca61f486fc8dc31c0c6a846798cf2338466d870319bd19e633c8d4d0e0e352a33cc70b0e22354a2e5c5650dc104be36386df0dc219e42e585b0825704ac005812e8817079c01d85d305f20954105440988160e042044727800a1ca4393444180de1102273d05d0fe1110620b84e70bf2110287ec5c9049a185a87dc1e9065209441174763882e1d8a87cc3ef0df143de19890e8a1eb171430a50f385960cd2878c0eb02bd1bfe36486fe8f33204c3cc443b882e10ea877c41503ce011c00f50ed890e153a408c831102143ae419875ea1d319e435d443b89ba10ea873c5ef21c51d8e26e843e8e631cc43b1409b835e026a3f0c8130fc1439620b843aa1c7105c21e50dd8bea17f415a506d882e43723e4d06d0f9143863108656a1bf430c41a42318d9208c42fb85fb0dfd43762fe843ca1b717ec11750d983d208c23e2c7c510861fc286bc121021e007a86ac10b0236007a869c26d057106ee2b181baa1a3157c25a50cf882e1102866c3672139432e20b85fd088142ee0d490baa19307a42fe8230a18f0eec20350c5877a101a861c8430f891d3e409874e901f209c40750c18d8e1b823d9c8330f6542fe2fe822e8fab210c3ea47378e6e1f223b9c8390ee542f682f87f28fb71fe43ed47d78e2e355239ac7350fad42c60d490b0a177159c1dd81bc8f6f1edc3f78760a173159423a50b78772425285ac567018542c62b490b08df31b2437c50b38f6620cc40250b1879206f2857c6210c8542b6420866ca1571e1c417883aa15309b415a50a78bda184a30ec5c50d2e1684309461b8c36165430e50a58b42169c32b50a38b2a165c32b48178c5a4252399c8370c661ccc40b8670908321044218814a143049421284bca13f4214319883d0cda206639b8818a10b0ec4842509d8772100284dc367080142661b19058a12f07ac0f6839ea12b09b414a50938d8e0f1c32086e2a0f31b0c83c507d879e41f23aac8390ea9424684183faa11f07dc1df828ea11b03c40e4478590721e12845c4190836153a844c485093d421e24284cea0c3418433850858aba18cc36b5083a0be1e9a39ec6c3076618cc3368815102e1cf439987c5106e1b5c28f8522a1030f0408a9052a0ff06f40dc83c1025941f6160831ea0f70d7c0d050798aba1b5283bc11d034541d60d58145039141ce2e28612a0e31744213465f90621d9232ec65d0b3e197a3fdc7a507f51eb642683fb0e771cec3d647818e761e02392c7250ff6164a837d06b0ddd41b640d8848a0d721243bec81b0ef941a663e834118a51dde4218776a0cf03ac00f41cb8356072a832c487096d098e0fd8262a0c719b436b9061902e417e41c88368eb3210c3ac475b90961fe43ad505d90862102291c52308fd416e1b09059876e100282bc593100620c43fd40c38352030c1e281bc8eaf15bc2b98b2c8e731ce43ab41bb8352045c0dd50558b4e167c0d581c9028e051435d5053835206ea828c64b0cdd) (q (ReplayFast.packedGroup 6 0x1bc2926c3e5080d492e1f282b8894b12942a752498d4a1bb2923c2c10ea1491607f81b4a4870d9c204524187d2431a3e6c0d905711e063c087cca47f1f6c425523d8bf210f291dc5d3040d41661f1835520b148e60218204a46f0874159523586b6186a7a5c5c9040d3ade03790e49d430f8c1ae84049d3b3d2c750805d00b63a72750cf4b1d6e01647504f4b809e01440298f4aa233014422585e900fa446421952338076082280ec5c50b8e4072918c75f000148be2e48796a0cf019c833522d8bd2085a076c0ed05a548ae153877d06fd48a6035882ca37312648dc47e78e6e1f9a421c0691085489e1dd8400a17f168485f52158baa4852908c043242148962c181ca8cf719ec169522380da0ca411752218086174c17e820aa43f0f8c84c46298c5209da90ec02900f9486e2d385970d3548662ec860ca42f03ac17b812ca42b011c213521389ae134c2a75071808a41c2908c2570b92483e17b820aa41b01c4873520785c2481a905c06f21cd48262f78308a40b178c0119204a40f16fc0f1462b88ba18aa5b0c30f16c1481614f807b223a085a901c2330c3548062f88614a3ff018c04751fd8fa614c28fdc5d3041547e62f890f4a3ef16548715065823a41928fac14101e947ce030818f011d47c62e48208a3df125421051ed8baa082a8f5c3b9080247a61c68294a3cf1e8437551e58baa08228f1d19309861eea8f0c03b04094656019840d01d200148ca51df822a0f042b39052a3bb177c11f82168f1b1e3418f46bd8e461c641fe86fe853303ac14c86bc90870ac4421519380b6464a87bc5fb21ed476e1ae840084eb09d42d851d9898a1a9a8ebc8050c0d47560e084c9165542ce8598606a3a70fa420351d187ce101a842c5f32109473e50f84ff1a794736851910ea39717ac89751c9892a05b428651c787de0e7a287d1610982143a8e2c3850379470e193815e8ecb01643b251c18bea433a8dfc3f5237b16140e551bb822203d28dcc5bd084146de7b884c51ef546d61dd9052a3670f9c0e2450f8f7e1f8428751b1859a03d28d3cc1702722fba83ed07d1ed545762b381b88c234574219460f84a6185a2c7c6110b1e183a798c1b31e6141c62589070a2c70194872483980ca20e28aac5850399454622f809aa25f170c30b44318bba10c288fd15b22c9440e2e18612a143087432c509f8152007a842d0a50d6941fe85187968d7f0c2c35f507d9ee608f47af48438bee08b2002c74f000920e62f790ce906717ec8974831809e447a417c1a920fd20a6361909e9027177c8d348018bc2458a118c1e904611ffe20791508ff3017441847f78d8e440a36cc55f214107d636186d883c7078c0fa41b5834a06d2211c40d08451fbe1a0907c8387069c0e1421b83ca086a219c40f0865085e0f282168dd71b1437546f18d8a1bc2376c6c50dd91ba636286e88fdb1b0c84246d58d861b5221ac40f08691b5e36186d68ddf1b1437747af889e45523cac7af0f291e7e3fc879e8f971fe43fb47a38ff21f2a397c7a30e5d1cb63f7872c8fc71fbc3f147c18fde1f023c3c82f0f0d1e7641c879c8e5720e439547e590861f923c5c8430f151fae40988288e8f20cc3a345939002164a3f4c7ff0b2514c63f485308fcf1fac29847e58fca14c23cfc7ed0a611e763f3853086ff1e7c1bf472b8f3a0dfa002c72b00091cb639680048e5f1cbc00251af8b4e190a8c8c1a92321459602e9164a253112c8944309882e0c2289dc1e7227500b62dd802ca24b017489245cb8d8e172a8d6c3e521391ca63648728887701bc21d476380de1d8a87ec5f121f903d60d680f484ef07ac13b46f78d921bda37dc6c90df51bf636486fc845b07a4116422b83d208aa0dbc1a9036d06e60d481b8841b079c106420b83ce082a103c1e7040d08260f38208845307a4114462b8d9a18aa36fc6c70dbd1b7636386dc85a707b4169448f8836123a102c1e70409071e0d581c6839b06ac0e641c583560712371c6c70dc541e61da9078a1b701b486d50fb80da43ea6a9c3ef1aa543fe36490fea19301c486450938aca424a8d5c393071a0cd288dc13d003d0a66068801e8433177c0f2911b04310a4e1498385053146a63318606a2ab00cc8aa518380ca20b62fa90e28677105c26d833a8edf1e8c3b74765847a460a09dc67509920c6409d4753847a1d9209dc13b0d4e20b43a951a7847a01fc88dd11b0c19436e0f4833121b545d60f49174a28717e48a147d190721f428aac40d0b7245528c9c40f234d12be03890ca894f12bc2534421881a10828c1c1e50bbe460a8b1c1e523260a7c8b151a7898610ca04ac0950a9d469603590cea34716dc89f51758bf645d2270c4e509c146863b785930f4620028bec06f22f9452602c9148a33f157c25b519d8bde10f620b80650879466e2818a08901b20cc406514780a605a407483190992451c8b25199832e00e404751678b8e1e6a411c76f0d121e8c411479b895a459a3a8c8430f360dfa3a1c75110261d0a8cbc5ef02c14656074816d092a00cc08151938bc211ec21850bf8b4e196a418c30f22c91f761f4905a8f771eec41887dd0a1912f60f490be897312e429a84bc884f105421351918ac606e28c7c615231b165c32d518b8bda18528c4c3930565461e1c282b2a30b0f8c19983830801460e187821880ff079403f51818cfe) (ReplayFast.packedGroup 6 0x13b2712cbb714c2074c57b42fd80860bf25cfc89d03a623325abc74100ed22a6029843282ff188489040cf8472376203fc17f1c2601fc06792f7089e2d2a3b1c8a91c0d033e0bf8e13019e383c6c0807f25ee1d8c6b28453169711a47034763807a00e47038da9088a382c0d980e11b26021c0d481ab0ec6370c0b388d3838225b23b1c1ad035613740ad45db8bb61832067ce0f02fe384c03f84691c0e06bc0d680cf11a6007a067c07f08d2381c3a6817f1c2636040f381e91bb2378411c92f7088a382c3b1882d0612370c70e8d9300b2033a469c4171c1622a622292f685bf08ec0c3807c82ff05fc3a682de8ed322f40e889168e9b06b40d7917a82ff480c0bf460f8be2183a0bfc17f1c0e36041cc838f05be17ac2f885ef1c3a378415a8e0b0e9a3594044861a8e9b01740d781ab088e481446942dfa20601fa0bfc07f0b86011c01e80451bb23594454817f05be0582067c5e301220a7c10b87690e9a033c23d90e31c150b7e6d48d6507320e3c0d781ab0bae17ac2f885ef0bda38746f082b51c16389402891471b862d2c25f82df0326453418591650eda1f0421a847b11a50b7e7128de11b5237641c3838f072a380c17f825d066a0b7c1888b56969706b41c783950356056c0b18193066905fe0228da9007a35940108e0f02fe05842f885ef0bda37847058e2509824462454c233046e48046f0407f91524bec7038047007a37646b2807f0466091411b8e131bc2171c900407f870e0e6414a88a91c2e360497d8e07173e011c0228da9007a008403f8e131bb200b43b087451aca2d2c9188e0b00a6113403d52318ec64be25a5ce131bb200b487588050b7635942eb8b4b089a382c4168e1d0c13198c3044b4b9bb209f46b281ad035648c45a5816502d24b740ac8dc280ff011c6ec8e171b0200b43b087450eba197c0228da9007a359401081ab25fa058470585f10bda014c6f08e2522ca451c03f830b1b86380c0c9914ca5fb45f497cd2f51b852e7e01e8d651c1e2e7c225845525f147e63af8076973f00f46b280451b52383c0bf80471bb209f40d485430a9248c41198245048208dc8fc8e131c0637848ba90fb0be238942768dc3045e131453489ad179203fc1ac8b9ea46348c401651f9807a35940238dd9008a14ec2a484b71696091411b8e1323f2378297dc54d0a76107423a52f99c26439c70552f78356497a97ac04f02d201da979c5eb02c145fe2e4861280e701cc07250ef81b60392472c04f02d245fa469c0db1b2522a61c38399052a15340d6853b035e06ac70b8d8121de376413e8475082a007c0f485a511523784469823321c600b4705875d0bd2017432f82170536036c47280cb1b25234e0f48de10b4a167446982390c2e384a877c54d035a14ec0d790ef08e94bc60d681af0412079c2cd801ea2c308cc30b47f78ac20f0c3fb47bb89821eec8b052ef85f2081a976c6cd0c4e153a04cc5630132024c2a7838903794bae0a88155003d4ba62b886c5034a155c3ce52dd8446098217ec2fd25b94b9e13982b8a5cb0fb42c1815703911a6e2d085950d354b8e1f6814503894b862c18147038d1f6639b87d8a5bf160c0a381c886eb0f7c32781f2850b0fb40a981c485070a141ba8282a5a31444968526d87ce0fd439051138ab21a1c0fa9113090a13ec24f525fa4be49b459352c78ad24b1a938c3850702087c93852dd8ba60832965c56925950aee2c086fa856f0aec1c682b6a5b7045c8c852a987824aa296cc08d04cd4b5e323904ea5ab124c67952d38d323fca968c11709694b3e10e91aba3560ad2856c63321594b362e4820ca597045496352c9817242c2963c3c920a54b1605c81b8a5870f9415a52c18bf608aa95fc70108114af61f2909aa57707c4173475b8afe0f84352875aa5730edc1b18404a56f01a411452b584d608441515293a52620ea959c64925630f842bf86eea55f0fa438b8404a55b0d7489352ab8b021ca292fcb272176497a954c115036d19ae2ae86330e0619ac36b4781854e1e0423f52a787ca4262952c3b724991d6e09c86f10eb6070a951c7510ee20a02950c5cf040d42ae85582e8a53f07c4140837d05d14a761c283810706087415a86f3066919ae1358835107a1ddc3ba881905460a0411c866aa537081c2e985cf0dc542ee05c90baa5330f240dd52978d0e4942856c70b07aa191c2bd90aca52b18b437152938fa6127a113c22720dd4a461ea86eca4df15ec93751db87c6476a947c3af0d0e1b52946d23f099d4a2e1ad8400a50702cc94152898afa0f8493752878be2184a942c6490ddd4a0e055801ea50307dc12e527f87f6420c36b527d8c8e42b293dc8410cd149e61609251875e494436a52778bee08aa93ac48901e949ce11b8f94a4e3035c159526f8c8e1bba936ccf703b232c2935c0b7036e0a54147811324cd49a614792678b9e082a932c3b92499498e24384eaa4c302dc858525f99ee074c55c431d84220c7292ec0b7036d06d62ae81b4a4b719248565259907e1f2c2c6525781760a52856d0ad0ddd206e40d8280a4ab0b04108837f0efa0a8a927c6c50d4a0b049274789877a493239cc5f9087106d616083af0d0e03fc17587890f0e1ce441d81b503ea02743168294a4a7193c3775251a1560baa3e4c6ef0f9211fa091c12320a51e7e3cf884a89371f4c24d524f8f42))) (q (q (ReplayFast.packedGroup 6 0x432e086811f003d42ce64d834914310f4e1e883d3160d423697581c8846308c403491bca10f16548c6427587260e141cc8274932f283c09c8996a0df0e4c1c28300a03b042400f4b17839242340af413593b2324409a8b169cf30c04181804304111ea640c87a89cbb0b3400f4e0f8d5e383a724c2b51c920ae272cc45d08be09da13ad09704ea0e7a722c3d11c893926034822e9c8b0f3c5f942cf859e0e7a720c5190ed938e603182289c6b025c13b4e2f8eda146487f4e2b83fe0a4a177c2ef073d38763888d489c2f16141fa86fe9c2719542d84e0f8d5616c2580c563160118ae138862a9c170fb41cf41238782048a701c27310010a5e1c982969bf309b41484df187be496a6c0cb511b012d2e3848b4a88f7115423d40998352026216fc05105bd22261ef92848bb715b4444438f8bb20e3a2dfc5b70bb502162df80849bdb0ebc8894de9890e4b426f2c02525e9378601991ee9bbf03bc8e1475382d61d4a460c3db1181150e0f085429bbb01749164dc78ba64bba6e1c5c3203936ce2ac928e9b5f0ef49574da9806646e2091c5630245367e26f90f69b2f105c8a147ff80b61ffa6c9c3bb0375361e02391e49b0b011c89d4d818b0a43fc3b690750be61aea5a8c3e725bd08861f98655044242a25a5c57124f92c0682981bd0126435a4bbc3c3023a1a441814919843a41ba460c5772491224605b92a88dd702e496d43178e4643fa015d05d0dde1bac29483170ea10016048802b0009222627b908690030fac91b476d8b0a0fd437d4763828a0fb4199474d8396497a2f1c5670379152632085ca86470fd48aa432186460ddc19044f180a2477223dc5b9216613c21c7c5b523510b9603080eb0312057a067c5f50cad021617281e280e70d9c12e403780e600dc0328d8525f501ce0398d64806f00dc70b84690ec6382a01bc0371c2501e602e8800806f385c2e192871c2e170c3cb8e170b8601cc03c803680ff00d42e09104806f0e641c782b51aca382c6f08549010a01fc01b874d0c250216705805d1c3a06ac02f80611b26033c6e1847b053e1db45808b510f82021421a8135137515262f085e91bf101ce70b80731c164bdc2238b4a80e701cc0818e168a8706a40d5847383be07644b6441f83a625da081c5ef220501ce70b807325ee11cc081407380e6367c97b41698b72107a081ce1308a6381a067c5e3042e0a7c6c9407380fe01ac03940a58bea196a03cce170466480c06781030a9210fc03f80712406033c08182330a9210fc03f80690b9e001c10482790a86082c17b806d0096367c6c98da91b02370c048802502d201e43a087470149152670982451bb1033e0678d648a87384c1238e02887f010421f43959bc2376411b8d6482db199469740cfa5fe020c97f806500c6017c1c7816d070e100444892f9019e364c7018e0b08f637e411e8e78819f4bfc032854300be22441c7839900c60acc0b68395019e0ccc1198549035644bc2f684f31112371c6cb8de51c5e366471c48898a86033c97f80650a9208cc89785ed09e606ac92f838f02da0e1c200805f25f222246c94891871e05b41c3840125f218841c781ab25fe017c1cc80630566019406785430a92196c28c85eb09e6497c97f805f1b2611a4032816d111238d471784451c55222697f8065019e06ac7058dc3085607040b88994887f173c1468208835b06b40e881d9112106b648c8888819f08cc0d681af00c201fc01b8d871182033c0f4914d003e105c21f81ab03223962460c06100fe00dc469874d22c120e645a887903be23020b6c2330a8615240d5816d0336063c6d7883903d245d48a684ed1b66432c72c4db38b86480241cc16d031e066c11985430a9236cc6ee85c3223220e26eecdaf1b66105c8a380ce9b6736bc0b682331b66021c3a6912e9b6705b40cd81ab24be11a47224daf810605b26d2c47b23a9366e5f88c810c9e32626ccc29f08f6469c580416d82da4bfc0308dc29b0f0a348bd416d82da3616003803700fd234e0d681af2461033e70980cf1bc114662f9865a82db08cc23480e300fe018c03285190b9e082c17b816c8a3308cc30d81ab24be384c6f08ddd088a377a0b6c0e300fe019403180e108d20cfc119853b0a92173c205820b097605b46d48131046606a42a1854903561464279918b24be059c6c28d990366234a0b6c07f009604c42a1854909d636940f28e0f05aa05b46cd8e411b66361c048919482db06ac0b68daf0886497a0b6c4c3035205b4981920512f9377e72e82391bbd37766ee82391c9136962a4853b096a150c09884eb1be237b46f48da52607130c24a816d140520c62f38830a603038c14a52ff81c601fa8a3c1ad035e451a97ec06d065208a297dc74d21c54be60d481ab25f22a9451b81d512f14be697c8b1b039e278a97cc1db03a2264a978c00701b54b765b48a5303a22bc2733c55d076a1b5a6cfce13089a382a6ccc07f1b3e039423480651b3211146cd4d8b90ba073c45841039bc208fc7094005800a040a6c2cd851b1611146c34e59a4be39167228e67088a113c72c4e459c8239242248e449ccf399c72e52318b36167400f52059b0a38ac0d982f71b5d399e2218e66a2f700ec978491983a62462889c0fd222545360d681af082a00f400f486b90d622440e788c0a28f079c01d801ea24306040005119a316) (ReplayFast.packedGroup 6 0x7645574eab9642077c52044a9a5ee13fc2848cf4894b12a42524a2b9c2e0fd422081c888e711cc0ec81df14552bbe45881d3110d29360ec81df10ed11ce2398aee946b00fc80e447383a6293220fc473083e11cc4c881dd146911ce0f08472883f075c20f4ea7807240740474ea38232012217ac3a7074a0ea453842ef85ea0bba122c6c90596471a120c2411d563a9c11c82451d453aae1208247047a3a8a753cea7047e3d82120ceab1d7208d41208ea29d733e8411b8ed69d573e047b2823b1d553aa67c48ea90472091475c4ea99d5208fc7b14f899f123bcc11b8fa8a6e74dcc50984f714113afe75f8f8d1f2a091c7594ebfa6fe3b1c11e8ebea6ff08fc11d8fb2a6fb14142848cf2a6f70f040d48e5da12e39741cf53798b42165434a520183ce07b490045e38172178a900c5af0b3a48029bbc1d710b9169e1e081a90b4e38d41674ccb9996140c658537593da141466552f7942613f44f950f7a5ee43da9b9c4ff0a0a34a29b8c4ff19a94dbe2d685a30d754db62b180c28af315e409c81c28b970fd42e5536b95ba073c50c53698c924ad29b3c26b05454d960d98f14a6c707c479752a38c664a8a991c1c1063519ae32483b10cd5491657d81cf135d0c96160934c826b0e7c19282b2826704cc09a51358b8642ba6f4c5d30d2d2d962b18de8932f158c0de40ef81de0e7a099c133132d0cbe9918b6516be0d045b440bd817a044c0db40ef865e03ba33fc2d3073d172e0d586c9212e172a077c0ef0cfd1bc61b281fb0116097233fc67f05a50c761ed86a50de244d418e455b875a156c9225361845238e4036819c947b06940d38a3c817f159c08980be855f04fc157535f8f5a23029aec3a9068236cc841910aa6b741ac152437d84d60df29acc35d081142362c1908ca4bb0f1492e5357869a3372999d347266625fa9a3c0f9268d4d562c19156a6a748ec95091411b0a48e498946dda4764a8436e42eb87460baa5f9cc550682320a05fc0bf03712fa65f4834117e54d461d486d6a69f3b1476384491d8519f62fc867ca69b09ac1d5872a83eb0ebc0fa42dd8ee61cac16e82808a930f1c2a4534b884a012299ec3e926791de61a2831e8a530a9c3c087790a521caa923c3d7248d4cee66e933b193544de1ed86f10d4a04dc89b531fa63e326a928c6870ab203f492853498e324992945c3e325151bc62bb86f0a68f03f45654807900e18d26a6c1e703d2097a68ac65d1fe130c66188d4d186d03060fc80c1052530c668a8c31268b191c60c4d158c92345284dc3e721354d0e09b8762a6830b4419b533f87ce4cf61dc8406a6770d046305339879e0f5464f45ff8d7217fa99bd2bd1705469e1f791a6a66b17bc2d84d4da3ba3532947c3ed251d4cce07c80ff1409246648c8800a663083c06282b292330e4c48c532f8682327a157c2d11231025e1578096a65b0d6c204437d87ae19242bb924e84ff0df416b827ea30b05148c2532ba1fe1db482a85188ec70f6c3529137118101a6971814500d21d8a154c5cf05514ca62e4820a855300ec10542a585520de415253278b920a4a992c3db24dd47b602391eca6474c8c621834d18e54c8e1a1834718954c8664d8d51263f1a9469c531d82c6067298dc3d524dd384e3298e12a633054c1914e79878639e437153178072097298ac3c30d22158437153138abe11d42a284baa6234c1c01d82fe8a0f141c50c50b3a1663372987c3b7224d3af66bd86671ae52cde11e8ebc826704dc0998b36a61b169c2cf86ba8407080c182530b8b021bfa984cfb51ed609f478b530785fe4bdc10446f18d4a1bc28b6c6cd22d94c162e193038c2a4bee2cf8642a5f3054c0a7801ea4fb43b403682b2859f1b2c16750ed85720acc70ec5f7045d18de70e8cdc8c53157c8764097812e18a22e5c5650b9618dc93e52f785fe174c1814e0b8596382a73cc3010b9e39e272cce59073d00ae1ef8777005514ae135827e899f11fc29584cea5eb49cc66e51a9859646a2977c3df0c920a9a968c6bb1c2d4abe1f381caa51f160c0ab81cc9d770f9c84c4eb584863e52034c069066d3a8e75a8ea304863aea942c5470a7212d2939d18d1aa1496e2c2908a861b17ac186480f901e3dcc9398ec6901f496c11f82451ebd1f262bd87c8900f203c40342278292089a93ec6c70eda43fc2c285f322c1496e75282391d65494e2d185a90cad492638c8408a46f072403381caa4630efc08f80bd036d48b682e88c0a40b359c70282471c29480634a8300a3df443c30a830d8bda1bfa14ec30d053908b61c9828e80d317ec034822ca3cf17b435b51e58bda1aec2cc86149a2b193c68a51dd8c96346a14ec3d706220a748f351d59f463af41208f68a38701840af51bda4ee4b0437c4fd98bd6196221ac64b08693f5e7ec8fd50cc63f5a8dcc577111146a60ab8336a19310ac7e4450799ee141c69644efa5824324114806d09dd0a86150837d0635387670e8d4e846316141fa8230a34f1ac437f5195874e0e94535518d8e16352214bc3bf052e0bfa8bdc1f7052545d62f585b0a2c3422c09741058af6494a080c1930391000e08280030201455629a854508e945360f68e5ca28f1b34138839e805700ac151511b8286446a8a1c63304d60a0289dc13d24e93e661088f98a2332e0c1a38c9aa22701b411651058b0a41d287bc6950605)) (q (ReplayFast.packedGroup 6 0x15041c883970a8e079c2e48dd5029a17b419a81870ea613a4359840304b21d944f98c7d069232c23b2c6cb07121b1c1cb8511031a43da3a9c6b30d8e1b2463e8cff1a0233ec67a87030d4a3a4a12cd0691961061e0f385c91baa061c90a8e0d072e0e4419a838908961acc20182591c4e208c6f1425987360e241cb8e7722ce12ac234846b06060a546c24187872e0e4419a83890eca249c359840310463104732414d83ce17246ea8dfd1c0a095409d86cd0d960e441cb90110b62243c6f7814d04b2061c19a87531cc5061e36586c91bad053636586c91c761ad435b84df029a061c72d4e3b9bde0e441cb83351cc60c44483490f921e389c1cb8391066a1d4c364896b0d8e25944ad87030d663802487c90f088e08cc36586c90d6a1adc25f84df029a0c2c7188df3030f061c4394e31a23e448a487c2330d961b246f585e9121e394c35a86b7097e137c185825922ca456c454490f921e37aa6fec13b1acd375e26f86b4921f0e441cb86a106220cd44874dd58d9a1b2c20b93349b9b008c0128d7c9b7b17bc1324c15982a191c6084dbb9bd611a46fb4da38d9a1b240674d9b88a64872304c5b50c111a16734844d1add09561cb8391066604ec2a0854704ca095434285eb0bde13cc7138391072e0ccc7028e0d07360e4415a86c91b4637046fd83130992366a6d1cdc50622132464a48238622208a620ce57088e35ea411c6c70d9231dc6528707194d1a160f3839707220ccc09d82650b92095436686cb202216c420b839707220ccc34287651046249e6bc8e63088e394a411c90f06220c646e447659ac637bc2238dea8ea70c4448746b387120e4436386c908021c6a342c5410a8e105c279839707220ccc3648907124e24cc3528e3d1bfe0c3c6eb425984b235bc72d84471c8d096612c8d6b0896390a12cc44308a235b212ac6cb0d92479a09dc2330496095480b82590d6604ec91e8685072e0e4419985410d92151c27586b88d0b0cec9d4921506764ea42568efb072e0e4419986c90d7212fc6f18e051b5645246e2413b8d66096480b8255049608cc71f939d275215042a384f300760e241cb85d5242a174424884ad0606083492e813b1c7a37fc6eb8dbd0ea63a3209dc389072e0c0c77d839106661a146f38dc91c6236b471d8319099203a409d8c4101f22a6a342cefb0d0a37046f78da71bfa0c4c26482e318811a1618886851baa368c6e685b705c619d441191648d0b1d943b587eb0d0a132473087531b691a1618886c72292325c62086a70d0a36ea9cec5410a8e13cc1cb839106664e7472d8e311bde3734731830f098a325271fc065105a092c1cb839104aa1acc1998259011a38fa20fc41f26d74dac59d4e3f87120e4420086c70d921c6c7028e3f1c424e663328e289c7f287c650834919c51ace359843b202e096471f8e11089e382271fc24b07221acc1cb825508820cd471f46b38722095480b825927324ea480885410a8e4e8c27486b31c7f0e2429c846b080206f436386c9011a4e9438d841f0cf242cc71f53a3a752485425693a2a75338249d3c4451c194e962a0839101c2072a9d1c03b07360e241cb85d50ba20c0c10693a181764e7e2348294a7334e64706939d889238429cdd39b088a1124723539b9cb6113c72153998322146a12cc2591c294e5e2fc8308a3ab38c402e8de6a02f03842a083910e99404636686cb03ce10542ea85b09df717742ef8dee9de3397c72584471ae13b9e2dc85b71ca120862dc8445227d1f7e1dd81b68bcb13042f286a68b23072492f450da3c6130c2c8850d0d1220843ef47399dce3bec77844e589ca1ce2758d1d5047608d47584efba02211448154ee79dce3bec22390169dcf110c2258ee6a24717a489153959d82110c761539383e20d447b549978776265a9c8c55f09653be605d82928f6f00d490387b708451b4677a8efb0da23be2846c3e7211941e62ae858d217a41e29a1c2c126854e3e1b19099271b10241f48718a7170ee48ed538986820fea346c5ef087118ee31d868d0dc51e86362826b0f422222949cdb30d0e4a4a779cef308a611347dd518d840a081c0038595045d46161ae9184a2771c348c6457987b215e2157c35f055d0416085913a810b0f7c0824031806202129c3c399006e18b41c38294a4ab0f5c92a524f87b6493a94fc3ab253d49ae1e2926a8533019c14c413b80ba04ea42bc3db17d92146428887903ba215a428c1d303ae21429c2ca4503ba267a9c1c3d507a20f3c5fb5377948228ce0ee899a931f263c0ee8a32a33714248cd485383c2214a577c1d926ed29365268aee9ec704247b148b5835a22d40ef88789ffb077c5904cad89ee32b27fbc5fd0b613b5666684f719ad3b4e76984451da93bce7df84471f953ba67fb84471ff93b7e3d383fa9d8f402476f8ee91de515167638ec1088a3b0a25bc5450a6e12da180c38b07020c029c0c1e72701404e28d84b4859b12241664e0b8356382a804d0092026111c812538183d60a42774c4451dd14026226845320114dfe31680369ec7122c7b152f78b8e109a919c5550aa633328fac6a519a9471e1d383a514dd46ee8dd89e509fe33128ddc50509ee279a80ed01d141613fc695501d8a0a13dc50a4fa19a8a13dc69a4f8986222d9a7c0c0b5003d0b3616691ba9ecb173c9194f63859a47d27b0c1d31d73) (ReplayFast.packedGroup 6 0x16542e7836b065a0cac0538e150bba1b2436586b5097e10a474e84330f82202c3038ebd0c0637dc3338e008c0708fc0c345fd84f20934214800300021b2c2a085390d92151c7348e471ce2177433084b31cde17f46db839d0b2a1ad489686b68bfb10a436585470d9215044198df300ba36a424c87b10cbe44248929123097e421435c8e6d0bdb0c2c10d864f0c9634ca2efcb7716de1a1c5ac45d59cde018e2e980628b1f4814278c003000215041c884db886e164224acdeb1c5a01744094279849a385413c8e210d9a1b2432e8657053617dc24a88031bc6000c1cd8391095644fc11f8d6701c20aca255c5b91c11125600191090ffe197c6f184f11ace38440008dc5086f00ec8a74279862a017c9cc827888073a3c72b84db1b7d0e76021920e862b093470a4279800633ea03dc5470a7212cc2a084290d4213a47048e1100f6388a031c0010d961b1c910806284b30964325864f19f90966678864919dd029e1cd8389260101ee2498071898234a2031d2850d29000e126800280bf1b1c36487188007018c02f807100023bc46b88e5f1b0e47b490a844b04f20b54248868508d612b46c68db91b9a06cc0bd80a700061d3c3a4406380be018c2268445086d018e038805f1ada114c2018e4280bf01c4000839b0712038c706805f088a38249cf8d8680bf01c403d805f00c6018412c8001002a0c5430d8dce862b38341c88541039a1b34365854703ce0c546fa8d910b9216c42f685eb09e637fc6d28dfa862b365436686cb03ce070418a829f1c2a38842e49174862b38341c8839b056615040e6898b1c2a05c436483910a82073458586cd0d960e5c2a381e70b9216c42f6833d09e62bfc5828d99062a44da12cc08300f50936000861a80f700ec038800100f610542cd85a3041609349cd86171cd2397c2218e4a849b023c2d18389072e093487a8e15274e1054704407b8736152c03d80e304b101ee000803b011e0594038839b07120e441cb854703ce007c073807b01c6038412a82d51d4e03d40c7813f262243b414a936108d238441ce8def1b1236747218db503ca0154206849500090e762218e0880e301c42c780010076019404784170736152c0f380e301c2026c00f82551ec6458a12ac00107360e24102820b0b9e0a5203dd14f233203d2038c071027601ec725813b000209546c3407b80e211542ef807b047e0e748368dea873b079c2ea82251bc501ee20b80010d9a152c1ce85410a72079c7048d870baa47b4808921504f2089433e82d50bae17d424885fd00f639b474384ab1d0619d4344881f0cbe454c21d8dd280f740442eb86030c1201ea301c0011b0e09e44028803101a197c301861f0cc618d2301c541082e079c29c86cd0a960e742ea867d08d23fac7359153087637422fecdbb1bf6187c33188070c11177e03884170d9a152c1ce85410a72079c2d986030b6a089433e8dbb1c1200041c8839723da485435982f909560cd47198f891ce1163e03884379ad6100e00082bd8ea6361a038c4170d9a0e6c2a586cb073a15041c885390d920e5c0f3840d029a16e42298071044a19f42d885d70bea100c025806f00d6019421b8d61067a0af46ae8d631af235d418c829f03ca2fc45f78bf70436193435191a0880705342298071089e359c0f3841700020e6c2a583970a8e00ec1048e11229e466407a801f25060966070809a849b46640cd830280e3053422784530ba6173c2ca85b9081a0c248fb804b00de01c40328d611ac635bc6b98d771aba177c12c8d750c3e0a7c12684031af109360f286750632164c111c76f0435053670a813b83ce17246ea4001829a41b42c78001029a093409d8d6d1cbe11542298e5b0446390a2c7c0010b1e38320bac04f02ea366a2c7c1e7029a08942e785fd1bfa092412682331c2a381470c858f0d9a1b2433186571c41163e2c7880b0e8a4482112c6cd0d96105c7fb4001827600046b34223829a09241c48397242a12ac25683030ec900060a6824d1c2a08cc2ee844d104200048ac807b88d23862000c14d104240442fd8225044608cc22685dd1006442445484bf10161d14029807b004600946208131000205942358926988311ac6c787ff1afd249e6be90f11afd20864108e08921f137c4114821846600a42268821100a1ecc0b448238d961b242fd86b4829b05346f145bf8086485a201c6cb0d92100a0a6c13b029a359a26dc4451b51100e2fc84db0d6907f62dc845322e50536201814d046616fc229844d0cc2208c0fe8e090d6610540f384690bbe0794366854b073a150429c8e0d1c46386433e82591c4e388433a86630c12187c4ac9056904738243b2cd850ea70e6c1c493a08d6716d42db84691d0116fe119814d080616fc096c5df00a238242dc86611c4618342dc880510161ecc3a291731b52366c2488dab02ca010c17b812d01d605bc6e246618d961b1c33045bf8806053411986cd0a961b2c1ce85410a721b1c0f384150baa1acc3b2867d1c4e16fc3a947658d661b2c3638e0d23461d4e3308e228d67202c3a2805100f6008c2358d8280cf019c878466185f237a2201c14d04ae385212cc6cd07360e4436485f524520acc330425584aa11ac6c6425587360e2404e939e80fb060403e41878d961b2435a86b7097e0c2c718414d829a04ec132414d9bfa381412a813b0712)))) (q (q (ReplayFast.packedGroup 6 0x110c22785a30b36105c3098fca819f033c0b5417387e24b7a0b5c173082a05aa0bac85110d505ce20b8fc882db0374149416b9faa11147de41699f7a111c7e44159a012112c22a84512015053622184491dc104ee2278eea825b168c2d6814725a1039e1f881ca819f168c2cd8612814f15bc492407d9fba13247a9407b83ae074c4c04079a6662d7a038cef30a89019e1d986330aaa1b5a031caf30c0a2cfa019c47325b900be2048401077a1c62002c1ad1071000e5c18d490c0a33da000c001057a019c0a680051c1a000c6d18e20800700bc2da86010006000430f86630bb2018c03380711c12359c7029205081a00a403c860b0f66202c3a281751b8a01ec708847b0f5e0b7c0198e2280f71b2426e8b7911ae11045b887fd0d46389a019c00103ce174c910803280f3176433185b50006475a038c06700c6000c6b3906d1bc608fc0964067800a3832031c003202d00ce1128da6805f0014706813b1c2a1b3436480cf005e41b400185410722378c11f8d6701c21d32017ce09005e16e400192191c4100be0018001100a1ecc70c843f1b0600bc0b44005806613d403180710bba001401984f50006000436585390d8e1b242a381e709663b9c0338e510c1a200c40491090f32464c6e5807b092e36c403c8d6b0bbe44a445482d505ee394c25f84fb1c5a07f41a985950d7d01ee27a85470a7212cc0008b7c80e3001401984f5049a000c00085390a8e392c03884b31cfa124c5b74071806613d403140059c12093401984f5000a000436586c7240a019c2e9922105f24a1434e4067806613d42a385390966000c96a8e22800b00cc27a8063007600cc27a824d000600041c48539072e151c25980051c9639f403380711b9e01e4181820b040a173c053407980760e2429c81892202038c0de40719c6e124c2de84f508520e242a083910a8e04c4261817909d614341a684011989019e2de800300ce36e46f087b50fc201c46e784c3239101c601d800123e500160028e2280cf00041ce82f70b9e029c91c4005806613d42a38539096610a42a08079000a04c426184eb00f600cc00185dd01ce379c6f5849300cd00160388079006613d42a38539096601f40028de301cf08f470240058066371401d854107220184196818f0b7e038407181cb04aa056416a80e71bc6103c0f2805d1b2a36ac6c1817d000901f624984971b9637ac6d8823d031216fc716407180f23b9c01984f50a8e14e4259800300fa01c424984971ca6372c6d88495031e16fa038c541085200cc27a854709d214e425980711c4d01f601984f50a8e177429c84b30006464c3df87eb02d6124c03e416b9ca637ac33a83190bc901f62618541085213d42a384e91a5101ee3638d431a521a1c249849718be0bdc6d84079806613d403c807b1c4d01e601985dd000601f4704849300f101f600090db1b8901e60b991e280cf05e48f140338066384202dc4770fc900ce02d803304f2000c36086c70d92019c67b8d0119fe1c042db85dd081e15542b8858d0fe21fcc82e905f0dda1ba41b8837b07be1b5c331861f071e200c408865108ee1f9433b892b0e49019e02d816d04f209340018001071215041c8840500ce38f42c88b75121e10dc75f40678006000436386c916ea340467f8cb1048e1c1c00180010a820e4426d8d7a80b709e41268e7f1cd2000c365854107221b2402d85950d6a137c2c8405b84f2093473f816d1cd2392c019800300021b3436581e700b6019c2fd85b10b1e2362033ce37000600041c883971bea019c6b884371b9e0ccc2c78b6080cf0174014823b030e17cc73d80791b42019c39f807c80cf197c88487f922ca448c6e7830b097e0634033405b9c6e392c34180010d9a1b2c1c48539072e151c0f38303097636e410582e30932003c01d8b5d0b6235c42fd823b1be900ce18a84ab02d6201440187b30baa388c13c80030002079c2e9805b0066394c0fed1090cbe1b3436586c911b22de42d885fb0be637ac72691250c9e3772019c0012442174c00186cb0d8e1a54248842103fa00cc0178d5f01c635f20b5c5d50bba000c711860d00b7000491085d30bba05b413c80030d961b1c0b58e3d1c5a36b40198695092210843d891090446367c4118dc9097e016c21942238bba10a4001800107221b241cb91d51bce10cc11f84bf1ad21ae421b833282d7000c00085410722091c11e816b09b6358a0b5c0012442174c00186cd0d961b1c0f384f11af2357c6cf85fb0d2a208c6b085b10a2205ac431416d8cc2388c13c8e270bfa198412680030d9a1b2c29c86c90a8e017c30184bb0bae17740b686b50d6e12fc26f830b0656100c02e8431224619643e1829b0445100e6f58da71b8236a402d861082db000c12685fd00be180c29c85470cc212ec2eb85fb0be6100c6f58da71c0237ec24c816c880717cc2fe86610006093402f86030a72151c25d85d71dce1774364843106161ae425f8403224510c6330805f0c0e017477385dd000617b421884038f7a1f043d9880b0805181e77385dd00061d9c32f87b31006100e20186070cca38822f6c05d0bba000c10d8cfb0c9638822ebc6c91c9636e46d484990f62197c88486090bae17ec2f98df51cf601748919125097e17b435c46098d961b2435a86b7097e0cac8918df48c0709340018001073a0bdc0cc92390b66) (q (ReplayFast.packedGroup 6 0x16f60028e5c8b7300149bd45b7800a28d22d8c005219516b600292f88b53001488d45a3800a384a13ac00504e9166e0028e0e8b2f0014580417f800a05fa2c8c00525d5163e00290d48a8f001486b4545800a4a0a14cc0050531143e002912a8a1b0014345412f800a04ba278c0050b61007e002801e89cf165c2ca85990de6428489944db890a132e2ac92928993417404244b380a6112c28744ab8312491453544978002376a24ac05f1c5110fe21f84951852191c61744958c9e192c6a0443f9a26305c3248d0c84b3096460a8c0a886f096c30d443387d24c2a214c393070a0bfa0dfc1bf1c4a29ac0e88afa880707c41414399800a02b47c0432b800a02c484f4279a37609e2185c0050b9e05fa13cccc719a213ec4f441bf837e074c0ec8a60837f28b40ef8af68313062451681dd131106260e981d712dd00161958005085225420bac0d925c5016e2bb86c5090a154c2c687f120ba1f5437686e909960dec02d416b8e421522096c0d907e2434a00ec3f10f9900662b8801583fa2222007c58301cd00164908005003a0ee400a83e90802003c0968e170b0a07241858188801f005400e83b907d210044a885a30b36003c00c816b217642641b3820b07321854407819b0311005600a801d000a44e420a80d902d6006685d8174802b254485d8279086e23cc0df8005002a006406d8f2b0c92192c4a141bf92a223cc21981bf03a642ec2014433919a09e600e933f04f21c62210c585044910661aa90f2872f15c4444416b803a0ee400285a302d60f9413692bd072e39220b5c01d0b4600540b5441587ca42a2202c3b92579100e43c80cb11150bde05b828e844b1c5c394401da176227400e82248523377c1cf4235a0fa106411a8eb4814f0f7c3d0401d803a0d9c4a88005014e0f9495e9227070a0ae406c8b9e814f168c2cd8613014d033e3198df0814f00741b3808d0b46166c00a800f04ce0994106921f21b100764a8801d26b2029c067895b0e1225aa067c01d08120d8c14840a7800a0fa437e840507d21be200ec9510e02029c1de90bb05ee033c2b8801d0842212c3e584150805108624a895a803b476c21085a9003a16b400c81ab07ce10cc84c843e882b155c44e40cf8b46029c85d859b0c2a1c5c4a889331146033c20a81d311a11256992893e85ef168c05383bd23b642ec2cd861512a2241c44280cf082a074c45740a78b52166c321800f0412029c06788e311b224c449486331eea497c0f883e7213223e2053c70112a213d417b88e31262029c49484778aaa105e92c806685ef166c2d186170b52190c4a890bb082a10dc1cc860505ee3f8220ac417082a01c40708191236510ce1f380050b46036415c91b3056e0e14911840088430e241c886c70d92106e38c840681fb156424280fd252510667c682391f65100e2c6925f09ea033a1cbc35d23590e1e1c5909886670edc8e84291801e166c10584211ef909561dc909a81cf03640734241870a0ca41594005883210541208255092a00142b380b908e90956929829104aa0ccc12085a90b36190c23890b1000909562d4859b092d0906929824107d2431412a839712a210cc24a8291031213d423b8437080616343f9896520be019c4744315877a474a120c49512a20e5c120885085ef0bdc0e9887f0c66227a17bc8ab0c66233a120c291072e095417b92530dea1bcc0c485a30b36105c20d86130a2613cc0c98191092a25442d485a30b36003c237865b261e039410682b104ce09041cc42f78b52494c37a86c90312168c84583870a260bdc28e4255872e494c1f482910d9206242d4859b0832105425584b30e2e190c2af908b070e11d406f8401062a066412a44b38abe12ac92986c90b52168c845865b070e4932255d253031216a42d1859b0b5a105420d85330dea196c255847b254e102434b8199097512ae92989510b0a0e5c42842f78cb6494c2c08189082e106c92691270de60bda1cbd2530d9212cc1cb4477895611dc4ae44b3a4a61bd492044778e1e256a148d0b524a616a42d184770521125624a925289571c3c4b24291a4a6254414886c90312105c20d88b502ea0ee41f4933d08021bcc37a8193211613cc2af8512873321f40e988a6852316a42d18387073200dc31682910cb60e1c0d589510b36003c45a8175254e4af410544998e2e152224bc5650c8512562d485a308ed11ee1f48717218911de32d847381b246fa21fc2770cfd10de46281d311290cae05c90b1065510ce2ab8553111910c63e2858c8853077c44e433383560cca210c8e1120607c447444058b024dba201c56f0ae622da1cbc1a90ace422a1c7c55f09750dc61f7858503921db41968408825b16a42d1858507ea46fc83a81c901b2196c09643538c0a19c2199c6c924b50af615e8ee91dad0cae2d4859b083210542b380b908ea030c3214315a55e05d2185c01d002a0cb48bb430387ea4b7a17bc19309e50b7e2b392c4857b3b4c22684531fe909e620c84150c8202ec85c42558b3616b420a841b0abe12ec9c78696849b0d8c204423d875e42446d9422590e607744a84223a0be36ca0fec4e70b1906b685a864280fb01f47e44189819e24ba0c3c3e7244905f67e68f6f04fa3c6a0bcc3e5222d05ae9c590d8819f033c0bc844902d6168c2cd84150c263efa0bcc16b082e10547dd416b819e) (ReplayFast.packedGroup 6 0x1c1c03941ed83da2472039c07307fa19820f6c031046607a40f381ed0d0a203a18ac1b703720e0429981c883db07b41fb872300e507b61fb8195258e063c29d83f70e4201ce0f6831500e514ee8af8650879306cc78b41ed8cae14ec039c0310d1616aa018c3c90d121fe4391859d079216bc46f8689129a1efc0f68697011a05943fc853b03d2079c7be8f9f1da23fcc013805100ee01cc3a0811721d600c23dfc7f910de078448e41f387be07ca3dec7231fd90f261e4868889931efc3de43c989920f223fcd0b500351a26344891d0caf006c1dc86568d13226446f81db0d1221ba3dfc7bf117a1ef457781d510d11f561e085e28f9b18cc3e1c55520c51f0613592ee8f7f2bbc42947bd91622bbc48b47b59d623e8c7c182371db51ebe31990628f43155492c8db283db0f040f647999b0e010c25c47798aca1b8a3b7c1ff0b7d1da6132803b04bd1d962fb82b122e11d6e01e819b23fd1d4e1ae86b88bb3071c0e285330bb11d3e23384610946153a3a6c2f923f51d26005800702bd1cfe01d91fe8cd70f7c3354289912249aa000c001051118462888610829b112c0a6463b868a4d0a1cbc709072d10661f184188c731c2c98d462b8aca18ea13ac38d04e90b7631c862a80cf1c3c033429f87560b7214ec29f05391ca691b8b168e071b1c8b0413587d604d21bec3ab06f91b362bb924e86e70f5c9b4427f86e609fa365c3b322850e6e2c28a2a85df00041774275873609d235bc58109e21bea112c581077a0fa4097c717025e0892359d221052517ee8a585fb237d19fe1e3864124ad19661f9839e83db0d940f642f7878a0bda32bc1eb03ce177e05d828e8a77177c48e44c98cae24741c0853b099219fc2f187028a770e0432b83f50bc61942264c38109921adc18a85a50b3a07a40f386cb03b60e9c46f86b3067e442c3d2905d0a76196443a453b862a14ea365c3810bc6226235bc8d50d6e178c44046b78b4a16740f481e703b6196442c46a38c963fc2344c5a50b3a07a40f38659811a184c13045ab83d21a247cf82391fcd13261c085e304661a8c34286b70d96195c0f481e7101e0654264891b110e244c3028f390366038c78e44c9867e0f3418a85ab0b4a07a436687030cfe196426488810e523e6444144c9874e077c1fd84c90f491b361f687028d971a8c119865706da0fb436586cd10ee075442746cb9b16221a326c6cb0c9a217235bc65707ea194232bc5a50b3a07a40f386b70cae08cc30a873f07fa08d2359c5a50b3a1d2232bc6b70cae16942ce873f07fa006c93086b30e93184c6a6473f8d8e1986330801a8d6f0ef420386b70e7e1e242d585a507d219641f1831503d21d2447a891104223ec432589408e930fa41f185ab0b4a196448581e911de19241088fb08d6f237c32b83bd0bc6490c35b473f8f1216ac2d283e90cb20f8c1de85e30cae230c476889312be242439f821111ba490c0e7886c8e7f0c540f48fb10c9e24e218ac957129a1cfc3808709123a0c544b3473f92ae1c544a642eb86820b04175465783561b1c32b47299102224c32488a08e4b49ec9584707a70244bc1ca47038d9a226237bc26b0c9620dc3f646cd83a223220f6c1ed03ce0bfc08e92008d97193442781df10d11b061609250899324d447584c912a91afe14f8f768cff07a40f583f10cfd187e2b886ee80571b1413586490055177e30f894c806300c479e430f8d7e0c3c2ef8f4c861f0c641878f8c8d7f3edc1878f568d6f232443781cf11311ad632780cb0eb51aa616080a6871309ac886401b80360f9c464894d21760e2229dc08512750e260e988988037006c1c4840700be006a1cac1e903ce38546ed82391bc5006e00d81eb03da0ef41cf853b006e18b437185a520e6006c0f581ed077a0e7c0d583c903d2079c354839504c21ace43d88a503a6236a354c01325fd006e00d88e68d47079c0f4869d846a1a2e11986858b4a167430a401b8036258431989568cfb3c7c13e8f788ccf3c5474a82371e2101ce4b0866711fd006e01b90970cfa0edc00d88ff00e6237c47385ab0b3a079c0f886431ee9006e1dd8899076e006c1dd800d024e23fc43785ab0b3a190c07c8f3a8cff0364159467d806e425c1db83bb0cca0ffc33f868511ce19f40cd88df03ce07c4344894d0b163dc233ec00d0036049c43788df03e219f40f38f2e8d13079c7be4685876e23fa33fc037212e0eec046886f113207744a6467d81f22262332c1e903ce19dc6a686648cef16942ce86128ccf1a1c4a3407383d2079c0394665846a237a330c1eb03da0ee49c0937f073d195e1f383bd212d19465268769111d193632681e103ba221a326c88f03b6245a1e4c1a90d8e0f2484b46358e42430230fc71312c1185e16087788117022c0fc825c8c231a44832460d857205fc159460b8c821c6225ec4bd082918260a68edc8c0f15d4301c42b090117f61f880d9038904be09786fa8bf7034400245ed839648dc2cb44f18d5a1aa4278430b84da0acc84a830b051d17962c086f6851702340d1428985120a2c1cf430f86260c3c7ce45df9eae0c447a44093812600fc00245dd839617661c081bc825f17cc8608621025d175e03590e4809b18842fa84f080470134011807687c30f84381926e8bab04fc0a48398848b1aec12286b4800b001483345d3800a42322dfc0052299))) (q (q (ReplayFast.packedGroup 6 0x46b214fd05f0d864d443698525053d151e2b78d0e8a6315bc55e44d18ade27da25bc3b30f99128628d84b68937146c8cf4245859e0912247c56f1a25120e2b78b2a88270f9420d44118e1e34f2207c3f50d8e06ac1de84210e2e360404b91810ed90e4695b822900da46ca1bdc7ed210616ba18ac00b091d0816102923b0f310a863c58777079e084415042258bf20c520aac0c525c1043e087894f03ba077c0e98557034a104c208891f119621c45a8894b127a15b40aa896908e6457c8df88f102620314112871712b2258c32586c30fce1e720aac155021e253c2ab81a50aee14c4486817511e105564a7810f082610441c8864502aa25a497487c70f3a24f20aac37b07d205541de840d8e02101a1c8c15506f60e44210894f021e074c465439192d21efc4a74155929e05544b1437b923e253c0ef810e862b433c220806b064508962ba8413081e10443b690ff0d42191424184d0839b0ef438b86de83530fbc35586fe82a3188c860410f821e253a08bc58303d20732087c89b022e043c34e837b02a20c542b440a589e2165c2f283f30149045e08b8963021e4a640d44117821e045c0d4c8710a1224b20a8c8710a0a252208bc1170aaa1b0c08784130822161c0a888350fca06f40d441518dd6162c0a881d923be0e446d9822512090e460de88b8844b13dc6d988fb060622b20d3c3f50b2105461bd8969060605442b988ca82a3247c18189490aaa1b0c20684130822232c0d3856723be1f948da89010f9e089208bc10f022e05421bdc94b09ee25220ddc1bb25b60e0c1c080b1015219e20a8c94b09fa13dc27f90bb01720dec0a881d9122a4b6c42f437b90c206f616f80b90ace06f20a8c15125b62152112c0f70d0e12820dec0bf020e06f20a8c8bb09ee22e208bc1170dd6045c0878949062a13d411281a90e0a15c42aa86c3082610443f28150844b04547b192a90656052c041819e8353069c4654151906a36cc4804117821e21c4282894903ae232c2c185470e0d02562c184870ac606a40e381cb0bba07a41c88094821f126c44d8151129e195c4a586b705be1c142b886e50d8a03dc85d87fd008a043c3fc879f044a17b43e7837b034e41743778117022a041c3ef88ac822f2154007885b0c9e2192087c563021e045c32847fd81ee1ff43fc856316ca043c090865190be076442a85830f92071c32885dc8ffb1b3c20685ed0e3a39523fcc91510ce0764089810711721f7e3e492e08f7f1c244ac465792c64b2444d4315828e4b7c970838b0702195c18a9053016214d407a87c88caf044c08387c88bdb104c208855923fa089620684130ab212720a8c94f0936226c0a885ed12c608944b4456983b2232a112c2250126232a112c569044a076448f4651815207a22f6c49b129505464a58969129e15543618151034e15cc2f687f30b1a0556387895882a3253c46586cf0d8610348af815502a246fc19580d10f921a144a4893d0ade195c07b8045023e194448086990d0e393a32bc5550fbe06dc48f83c10e26195c48047a987ea1ac48d4479d881e10442b7847c8e07122c0a8810d2361126e24d889a829304fc0a4832a8cf304143e48395038917663e485d889371c0c2b386eb217602e484090b105be02fc08381bd0cf222fc4a9879d128a23f40d3849a8cf303dc3d4896311661c4c3df41bd837a0e043e481c50bba050c33c83948f9303543e447e3a5c60a143e4c0d100351efe20988b9099622b23d4c56d0f52076449147a9834e076448a849b11ed1e7e2ac86568f3b15d449b449b8d86103420984110ab21a1c24d4651881a104c20885530ca11d061ca915e8e071c0c438473f850a0fb42b181c50396053c29f832b0b6e1a12142c0d505091c1e0f0891e8e07253c44d86b783c21a7685d891e8d1719c48df46898b0a0032342c073232119e629f85b68ce30354338454787760f9c2a3432184220c82049d15f21624b1c04991be8cef0c34309439ba37e48a41cd467181a201cc16f44838fb2120a332c1e70036109425a4661a72e13aa298c6c5082610442984657881a104c6d98687222919468fe849c8c9b16bc3d486708aef1b1420984110aee1e7c4604531810a15ec3cf449b893614c22fdc6790bf61c4c3868d5a8bf719e42fd8ce8850f0a1c17745fb8e0a33aa11dd0031e0608ec7d545ed8822104c3ce45d58c9e1f222e9c66f10824ac22dcccf50a0634a22dbc32b238a026a2d8cc611a5a1a1c6a745af874a0fea2d6c3eb06b64b3a2d5c14525c6067406880d503cd00361f483bd0aca00322d4c3c50379169616092968b470fcc854459d81b20ada2cdc7e31055092e33a91d8825f092c39f400d801a04ba112c00d0449165e00686b68b2300342fd4093801a024a2c7c00d0ba90136006804c89e300342784547801a17b2195c00d06550e660068398800b00340024545801a174a29dc00d0b6d143600685b0899300342d64395801a16a21b7c00d0b450a66006859a83db003438141eb801a165a0f4c00d0b21079e006858e80e700342a34059801a1512018c00d0531007e006850c8037003400f401780b245aa009c0470e99003633b8031046601cc1ca866500360dbc0f38665003601cc00681eb0026005c32684c907da16e20f3c665003601cc018823306d901ce0f4803103ce1a740f6801b806208cc2d2801b0772) (ReplayFast.packedGroup 6 0x244e1ea935e9223342c64186a52521243e32e8908921b4acc424877d0c920a8c10782650c02174a485c05901c924263248ff0920f1e9488549058bfa05d41f880d9027a050c466805910ad240e39188f69203074456e408ba37e457c882823101aa034409e808a91ff16c496948fd87f23ed247dc083003523e69ab8b8291ef16141fa932a8117022c00d48f583a22cea479d26115b923c62398b3a90af023407245698ad22d5a084c1090232006a36dd32f18c907de0fb836510ad18f618286db052d1856186863d0c2923be63080ff1a5923b635289da91d7192493d48e9875e0ed44b948e784d60dd22bfc57f0c9e032c0f948798b0621e2371c9750d4a25f2061c537018518f61e3863d0b8a1b8a431c6051349182676381590c1115de3258649140110be0428978884319244314277884209da08fd15f050a46fc0a7832b023e1f22216c42d085e15da471c5610d2239e246dc8c1026e236a470c2730035237e0ec8b4485234cfc14848a783ba1cfe4538aea8b4307740f5cae30e1e2ba2039c2850e7e03440f5868500e60e0c058832b099249d2061c3c5016e14e406142198b6a0862018c3c5016e00c2210c0970b410a462c283f5246e457c8df81ab0d920ef42108daf012e0a42018d15f237e1d2401881b691bb1db446ac6d321fd16a68748e168b434c3470b4201862e1c8c720410d83ee1b241df8e0b04de0fbc16581ab228e08040ff82990992385c2d08322818748c406181b70a6604343e488d48a7302dc1e292310b5206dc1428539021a143c70548db8d4a4a3246cd22d0fe1235e06c81ca82ff0774559417981b20f9c1dc826d235a44e40bc88cd214a428c0bf82491bf123560e388d185ca03923f2d1f518ed072e1f681cb038a14cc3f248cf8d4a016a466c0d924fa17f2417c8c114ea021456147e5850a1cfc0a7832b105e039401c81b8898f131c3f2448f8ada123a465d05f00cd232685e8066918b07c414048c393da1c5450f48bf974a4c945d848bd8ade15c466148bb906a417494489e2917307c47ba48a991522d1a382c7050e262bb245bc7890695223e5f2870917c10d2e1a5888e81af034c06b801a8e0b2ac43828ab2916b207c89d87151aad22ce0ee8aae91632bcc0f88afc915f0eec4cb9131065522b63e5877e896f192c25b48ab87ae4ad2454c709167d229e3848ae2914b0d2c57548a392e6074c4c648a1842207c47b4489f8a061e8244ec1d31309226e0eb8a409133266c44ac1d313051ba62b881fd0dd1224e0eb81dd1481223e6ab870f1ab522361088b4e86971c243828d5486430d2c190488b87be1b141924505936214145e748878ade15c4597488583f2216a349cb270a12266a101c693024a080a441c60518251f763ee8718910307745414867a6fa466c4f944fb800e219a150c347054112de38784b686f71c441bd40fd89f603f231bc8210c6d208e1d188228eb7093c3ad42efa35a09b41f2938707720bba14ec6c50539016e27b805a90ff03140f9487d8ade15cc58d487b8a0a2b3a408ca810c722a1a055c0b30156204243cc1e90391037e01c80e481330e9488540958b06121c04a809901aa037c342470383c2158e0ef8982812b158c2c18095016217722ecc5050f4114de2c187030a6e02c405487c903d2071a29bc5830e06047c2ec81e90f9214da43bc1fd010921d64f681d71641047e1e0811f036d21ce3248cbc8a6f072c1c685370bb921c65138709143d18863108fd890df0774574486d943e1c3c51242bb8cba146415d486b86ce0992434c5810de613ca433c00b03f208ba432c1e703450bbe177828e90c7191c4dd48618b864c9a42fc39301ea143a402d17110091ace32086b3212521762c091a690b70f9c5a892e506d6100242cd1552721215e214908e900b201432d48558aaa155c574485384ca21461868838908341b4420484fa0da48f419c48419b7a20e6132917f04b9091e7b88f9304723f5211dc23b048e3b6c11f8fa2906709b41dc9269216d20ae299853f08e912f691484bc8b9f0a542e7828e90470ebc1d68ab083eb42ac0fa482190421c543898d549043338c3878ce8903f33ac3848ce28c23158430844f189e217920f6c6f303d913a624384e900de455a409c2111f2520460f4915e85bb2ae42818ace83db0b74278415182a207b2406c6b10671202e2a98ace901315542ab8ab089db155c2a98aa6829713b4274814b105919860a385830cc24512403c03d008a067a402c27105291966364826d0cb1200e14a82930086143a2d0c8430ffd08be16985a1045d1ffe165833c848f091c11d47fd87aa0f7c42b47f98ff2277c1a089d08ff30d241a78c448fd34bb416e47e799ca36cc66445378a6e026a3efd277258210ca3e7c30d225d1f365a2870f167d1f1e3e38b430e1e2d223e3c7050e122d023dfc68714111e7e1cb808513f51b061a286c08f3b08443ccc64926b60e5a397c65d1f611cb669e87091a891c9e325913c8e0f33648fa8c708da74c3428c46b78b3246ba355c7ed179102f61e280bc8d3b19240f945938e32431a241c573090515de2bb85928cf314bc9154247848e2cda32bca7d15360844528465181ea006a311cadb010a2af22f6cd41010a343218ac315084d043e087872e8b27043c3f44591821e164a2bbc10f0e5915a608787268a4b0f941dc826d22f2)) (q (ReplayFast.packedGroup 6 0x16a62af86648ad7163c01e839887930f2479a453b810e06543284535a2820b62280c26b0afd12d61d6826b0fda07c4319881a896345c42ca90ae89331dd441e87ec827f04fc9a042a1818a1bda14fc0cb0e4d098e14f87a684933bbc77f84451dc903d61c180f481df002c00381628117025c077402b80124bc200fc5950871001601583c70c82424c1318ef90cfe0e3400282f90801001601582630cfe09bc138838d078e02ec320909509321594618865d1df24984849808b02ca0a848f5840b01ca035400284b1003e09248f6885b22aa404a124c35b0182095c124854521ca17fa258c1650a3a141c7a0817b1ded001609580430962001485c853f03910e9e33f838d078e1002063c0c71a7104a60758128863f02cc71542d78e921a7a150c02b24c2022c0b2936a824f001c093426399ba098c045c08b05420b5c50c42e985f200ba16bc02b0cfe09bc1c6864101760a4c84983c7212a1b948ed91eb219a102c3a6801301ca001c85c861b01b614fc0018b5102024c7c35c85d71e02056467b42bd8b2a428c72442a181161b940b5802a8117022c15082d719c10a8601585490e2e3372045c929063e00ac1e386410176425472285490e020fdc39082e9074e28648af91bf0262031404582bd22f6326c6198b8305421fea045c33f0116446215ed1bf22be04f43e4808701a21614015854924da48dc18183c70c8202ec84a82310aca424c0d5867b228e140434d830d03ce10948aa84b5073603040c982bd1d7e2dca280c65b0b510d569708f630f91071e1ca85350a6607240e3838b01aa1f2429d80f4863f24a4015854907ee24bc39042e991e600aa141c19d011a4c4211cc3ab04d61b3203cc0d325cd00f6168810b24e900ae6a48bdb005601e43c48701077a449c19f803d23b64a9c11c831f18c2326c1d581f10582345c99288450ee61e1417482e70d0603dc9638add11de06cc2b0929505050c7e01582d788f63542156d14123c2039211cc02b00f20ef499b803c80f32f6c619802b007a08e41b184090e020ef420083e7243e01e46d78d5119362e0c59d837320d64aca11ccbdb18c200ac03c847b17060ef432e827f122a48ec950877880f300ac1de803d06ce10041e692430e02426c6d7808d1aa22f6c61982d7167500f601583bd007a14041f3847b20b601e4893800f0bfa416435c8749119a04d45c18d51263e345c3238fe51fde428c15682091f3a08e47bd4135a39a43ec2ce4079805600f428083e720b611ec1de827f00f2101c3808d5117062f6c6198c9b1a2e22ac835808480f300ac280847b04fe197401e83e720b60b2c972835511c6145c001861b0a0e40f201ec501005616bc3c48701077a449c19f847b01ce003c2fe856b026200f46a8931f19360f6c376884d0f2a0c7c1608c60807b16bc073853d0bfa003c06c81ab005611ec1de912721761594363928b050a04d40a78329253609cc1cc801b0b3a0394851910f007200f4001851b096a141c12380791e7d16be5ed802b077a16bc28083e708f61974203870118c209fc6a88635030e031461986c5075609ac1ef8e1b03e648ac2bd82c1190518d613f86b9263e3fba280c501005516be0158565077a4a2c94d847b0cba318413f89151705140685d936a881f222c4224347811a41ea13fc27f23ba30da16dc40f237d0b5e135890c84ff19249a2402b99ba35245ed802b04c74b2449240c78a0233da015d2c9232a0fdc2b28263005624a406c800f01ce17f429f856b018e4ce413f8143027a0e6442b82d724e60bf4316834705b6213439d911907f50d1e99c8c9f170e33e41a386050c990bf61e1863485af4ce41fb832f05b20b5c38585af0f4a417416dc63912210b5e5708c65170e07c416b42d99b0a4a8423a42d79a76346c67c8eb708563dfc789818b1e6109fe1fb8a1d13b2283c38590b31225031e06c92e3143100ae131927304c64b2448091951432197447880c718660f0c6a88649005620541fb85650e424304316866c818f4ce48ca83f717d20cbc04686db00561dc4063857b17e5031e32483f7065e08cc1359195111207cc424877d0546079402a80c7151e310c0d2829c818f09ac32481f3232a0d0454e8c83034a031c05382c305ae0b6c13f82d9014215a417e48f18cba4ce41fb88f10f4a41743bb892104d600ac64f8d1b0c9622ac5c3892b06ca1c84803492b8e421974495402ba0ba00ac31c8c8292572b8468d8c65193e069432582c11d161d42480c263143224a493990750ad64b8c06292e5120224b469d8889184d2406424877d1aa21f0461948f187f6442c1ea8c3685fb3c2475782fd1d35098e48088f1125224bc50c915f237e03441ca808707ea161491b813d073208c472280c511ee1c04498892b07ea161419f911904c607ec18681611d4524c672283f7267624ae2d787a50eee24aa497d105143124b66a891b9186506a685f81a89257345c3938c329253240459d492788e2215a480d2c9120123e647c8c60924b076c56e4923a3120cf2490cc190c7230da330c66125c11b3632786cc923f03440468109033916ae1f6806886bf02341af85aa920f0d1c1508906817b09b405e8288923b0ea41a0829f1dbd246e83a92e30ad621fa482c26d120902f61e280bd016e06dc42b810701ad044e08981b8922f09b484a828f0552039248ac1f11eed) (ReplayFast.packedGroup 6 0xfd42c29237021204f4163823125be057c1df805903fe07dc12280930c7a040407886651d522daa0afd1bf07ea031416392df01521b240d580c312060f0c1cf82bf02532eec2a38cbf19c62abc63b826b0762192c0d283d70be5030e8df858507ea38d404b90551c2d024e1df8723048901361fa909880732b8c5618a6f096e2ba2018c19f0b0a0fd436480b1035646fc8af923701a2024c1df8039009a416c82c840104621d242de82690062030c26891bf018a16141fa86c913fa276c50f864b07ae1e0422b855f0e51030e9b98517018503c62c283f523ca146470b40c393b6204c4d24031a2be0fd42c2923702be03c48b78749006208c436481ab0186157c2a784a10e9a118c77c40c3a6e6145c0ee8a9f1026295a026c9ed0126030c4594039877e46fc068915f0b0a0fd436481ab0a6e13cc16e80ab03d221e4006823120b607fc18f828f0c7e0e4c0f691ef1c2e42fc026827706fe1a5418381290072219c28e8ec71d52268213bc31f0c7e01340ff83bf051e0e4c1bf8695060e04a401c88670a3a3b1c75481dd149d024e1fa82bb04ee024c4f642bb8126161415d800d144a27f450f82cd896e26c2164c97912de260425b8984857713cc8df80c513c626a44e9856f13d60b341eb864b05d21c9c216877f26ea1412049c3f50576024c13bc3b720b641648df80d107ea161491b915f0e9209dc0d385bf260d024e15d88b3012646fc06883f50b0a48dc16442bba37e03441fa85850d9206ac43c82bb076e10342af8629090e0494212854b09760bc4200440d8b0a00341fa83b709e614dc8df80c5081a077443d8ac30ade2b8c32585050efe29bc25b870315410aee27985370f1a10b439182ba8f1b0b348df80c526ea07743bccaad154a298454a87138c9615bc1eb87270e0b14143bf41e983d21c8c16e46d38c0a19ba15dc58507ea1b240d590ff0eda0aec36942cd8e020b3431b45f38f0214b49154519861a463a122c3f5035643fc3b685190be609c4122470387ae1c9a376c4ff13d90ba64f789a9096e27aa0cfc0b105d23aec0cf46db91562e32366cd131a822f6425b8d468d672e9c6428b630cd6322232bc65714d1067e0cf8cea8ccb335427e8cb0833f1c8440f82c70cba067c35c86158fca413c22dc64f10e5067e40f80a9033e116c27a84ed0ae221dc65f45b5872e230463a452389fa1632282c7cb0f46148c2c6441b89ee2b3a199c0850cc90ba605885b50d1e0ba430a833285d31acc4c186b315d61a3c359829d07ce106c174905907ce416c561864f010a21243be8a6f0db603140c383df0cae1b3427f83e720b62b0c042884b0f96193c52588db0a42141236dc3df22791b663528a9e8d9b22ac54f46578cae4d9a359d0bb0d1d1a7e35286e88d1f1f545574665872e2b02326c39715c516d62da83330786193430ac3c30e024742199c701066617ea2dac557016216d430a81dd13da0f9c513808510961f2c327856f05d214162c6866526e6141433dc18704d621fa332c4f50d224c5408886d90c5a1f240c38df1239d0ba6849864105d23be230ac0b103ba106c4f645f58ade16322a5c54b1cb1106e1f383b70835172e46089d28b6b07744fe45a79352019c4f5452f837a2a2a286c4f7211102c628681bd0162077c549450d816207844e7445d83ba273a22dc511033d116606a9318885b1b242c181ab262a0dfe231862881631f54058836d83be2a0a166c3c30b950446166811101e2467a16ec0bb077e1db487f85f310090b2608f850d0b0a0fd491b915f0e9216fc8df83c10246169c13b90f6858f0fb416592e306b205140348285123d0a762b8856f158d02c614e83f50b0a02c4049845d060644148df915f246e08c4068813d02120e5404388f70e020b1c02c81f703fe3a8c31e81010aca109430a81df14ae0b7475442c7804203140ef8297a38e151c1e88a6f15c6225c56b8ac3153e09ac32587270f021dfc3be87770a5a14bc22c845b0f4620541bf848120a219b416382c90b6a10b20f4d093017619048bd82970d1e0f0c2e5858507ea13cc0f6836d03d2385a14bc0bb0d6507a605d864107860a5c0ff867f100a09bc2fa81e888bb02c4049870281630fdc48180b0857718a422e82ba89a315b426845478ada151a279c3f5251e21743d486b102ae1ffc1ab8842853b0a741fb84f3116a4b2c311857125960f441fb856505fa18b40ef866516962b8a332cdf11581188e0ef8aea8c334b2457544f383be4b240f08982853b0fdc2fd81df053a02a457580a907ee1c7c4878ae2853b077c0f0829d0186260a217c82f0c450dd630c8d2286ab34943258d5885eb09bc8a841e9822e07a4279848b0f910a761fb81e103be0a7438687130e0a02a4514429d83be02c40548aeb016202a40ef8a6f04d6077c058857101520bd41e883f706aa1c7456b8ac3010a193c424884d123607cc3be873b153e1ae4151910b0d4a3a4414e435581524b8406283751585071e82e842e8163077c0f087d5130502a684092a9016202a40e3419f86aa04641aa8147010e067a328c7210fed193638085cb116918d62ab880a81bf1a94460923f0bb500fe34f803f01bd09de36481ab1bbe09dc1cf45ff8d920f9c0d58327065a0ffc1cf80971c2d022e0d586c907ea43fc3b691bf0116457a2ebc51110c916be16083d7269a1e3213ac2750569))))) (q (q (q (ReplayFast.packedGroup 6 0x26c14d81c1024a054c2648021016a146c2548eb70e42186c7968f25205641040488057019a1d2c3a380a303ba077c4f5886313c1049616a81090b7e07ec0fb8473001e123c3ea872102fe194417e81250b1a4dc437689e685fb077c0f0896f12f2261c4c290ad130105fe35c835705fa1c1c3f2817f08510bf60ef81e10dc6261a165c50909fa279a092c7f10fe6417482f812505960bec0ee847085f7335c0338cd2824b2ee445f8bbe8213128416a80310bfa04f40a180e70a6605d406c847305e602a41f892df03f6026c1cc839502123adc39082fd024a0bec2ed81df08350bee289848f0b1a3c947a287f103660f0a092c14302120e5409e853f0a6614f42d48425032612ec23a8ea305f604921e1c6b9091e144c56190491cea39cc796902b15ae11e426342fd8e420f0c32882fd0dbe144c23481a305f23a8a2edc2d500620fc496f86648a5f29c40ef8bbc8943477c0e081fb1d55105e51f81df163d0abe59181df148507ee85d82d5082e16fc82c82af001e11cc35c851b095207ec0ee8aeb15ae1b647ee41fb8d72284c0fd8fdc855f42ec25082af082e0704255841d09a2019c41f87cb0a5e15bc349858c8a5f28dc0ee899289430b5420b85bf076e493438c92c9082e41640e0841d270a263c349857103fa4c9459644179d76070459f81c109422bf416a92a7060e14bc2b684168ba70ecc3d744a19d7612822a5c6470d3d12860e084a1055e2d12250c2d5254e0c1c250852f89fa497a250c2d5254e0c1c2b682d303822d1c00a8b3e83831f547b0852f104e1f547b090bb038110663088a728383075c0e989830382164206fcaeb01be2a7a0e0c1d903ae0704157841903823d84157c2d51b5e1c5c1b187890b7d037e09c80de838307040ec81d7055e106696589ec855f3d840e0c1c10faa151a0e0c363055e4b2c0e98acf05aa4a9c16985d32596152c0e984a10c9a211c42487350efa2b8c13583dd03a615cc32481f303820a8c2ed820f0d421a9420c8a9e89434b2c25045d385aa4a9c183454d8c8e174a2a5c1d71362074c9658a6e85972ac40338aac855f25dc1c5802e844f15342a540d386ca0b2c10e82af044e1bc400d80d31c050d660338ca0822b0d6408a4609976613dc5da441b88362b5a2e5cbd509ee2f3a179c5fd028604f40ba80d907e2021c04682f286df06448af427586de09d211fcf9b1d9a08fc7f144838aaa154c50542738aae2aba04dc27301a6117c056809a82b315b4241414d8caa1ab4219413b9d8e18240ac814d0275123e2b8848e88e3172c4f84429897e1ae40fd83578a2e4dcc82441fb91da289a0a9c15303f5016e350805a85e723848764203847647c43da41258a6614f41f881ab024a080c25d80490c860bcc8b641fb86ae24620a9c21d1002054c1ab814f04e6006c0fd931708510c2e23880e4859f03641f881ab04da0efc09680bb059e0c2a31ec06f02bd16fe183803103ee416431e868103a612fc0ae8983097e048c4ed81390b7d1a064cd863d83ee10b60ee81d7085918c62aa8557130918be598806715f116fe9b985171ea515fe59f871516410e9e1d381d703a625f21d3c99503ba28ea183c3a7060e0b4c0188b3903ae074c2bf8a1311222b5a2bfcb3903ae074c2df938f1672075c0e985bf06c64b2c6d78a690e7e2b6c135857f157916fe85d897c8943074c57543a7860e0b4c25085bf03a60e9c38092b907d2477c39f43a7904e0e9a308cae7158e12dc57643a786c649248ef81d306c618441d38a6e8c23477c0e98aeb066621243be8ae323be0f7414f8ac28bab0844523459186c64922087c10f0c5e18c42c845bf894214bc183454783ae2252297c1d303ae42ec4c144a1860e0b4c01884a106c6209c924882723be18441d888a924be221c5a38b33165a140c43b45198e66019a279c08711f512861838031094113464ce81dd14851286519842c88bb12dc4c9442da176290220ec99903ba28fa206c57110ed0f062aa855714850ec62ab855314710e4e20e90b886ff15542a98b3486e7336c92f430780620c1c0ef81d90faa2902183cb2103a61a3a178cb2103a62aba174c4fd0aaa11dc2c688d9171d0b762818476850713dc2818c0e82930234940411585960f0408a92a902920a0a169c03105a62c240e990bb15050b4e0188b0903b2301215dc10903450a460eb81dd145d07de3ea841e8163141441f4031816200c40fb8beb1d7630120fbc03117d6270c0ee87d5150507a690a906e806307dc0f4915f0b0a0fd491b830302be00c40588c4f05220ee4200819318b2317c62984fd21910a462c2800d18ce31a462c84b7174509de38b829084ab0ee48df80d10b0a0fd4972887910b608c4060808903f218fc33b8260848b1c3c63442258b0a0fd4364855f09421ca20f4c03118d600c40f481f7033e0f7c1f38225267e0ee412a80bb08021c6430590931df2102c8f680e52172031422b85d518b1089601881e903ee089404288490efa319c5d183e70f8203148d9813d02860e64017818f01c908962978c57173a1c24324839704d62114424891b20be1df461f87ed06e6316c5ad83bd213507de01881f708ba2a4a0fbd0bb03d107b634082d283d300c40588c4e833f31ac3848c66812708d48f08ebe806302c40cf83f500624264049415f844a470470b4093a2be46fc0688395010e) (q (ReplayFast.packedGroup 6 0x54c1ae8145068e0684034808705a21f8a0a9c1a5014600c45a881531112211482f82190d5634aa10cc0a3006208641be8067191d08665a885ca841f0f9c107835d005d083e0bf8b51091e00c400a815283ef1c64921417f97a2342469984b71a6d055606480a300622d441f380ff02fe4b8c1ae814503ee055427a8347034201a404382d10f9105561ef848f041e12140aa420f81fe132c0fe81fb810a222468f41f796a21b3427b8485099603145a8848f06aa3494282877f054a083c8c2417f8cba123c1d681a502fe0f7c0fb84f7087e1bbc422905f1b66325c4458bd683ef123c0d2801503ee324c5e9840f0bd907de07f84850996347c4678ca282ff05fc27b86cc82ff123c3d0835519522f9c1eb82c104d616343f88e1f0ea103365a8848f019206940518031077a07ec84d80cd1a6a054c4448015108a172c4458c8c82a72f346828c8b0472349a066c48f075a069406684f71f42172c69e86a91929033624780cd07be054c0aac43f03fa1bba0a9c87703fa22244608c84819b123c6ab8d230c9616343f8877717ca1b6c65340c9814600c45a880c905b603345ca8c25183a30842b687ed107e1f2c2c684fd1819033614180cd185a305c343856f20f1033607f81528193028c61180c9014600c407f8b51091e0a0c01880cd0062054e24284cb187503363d08c2c8193028c5a881fb184630f46158bf5119e306a058c05b014600c45a880c902fe46fc88282db018a02c455d8acd14ce12dc56840b182a603345388a6514da29a46d9864b09ee02c2066c15302aa36cc41f87cb019905561358153158a2b9456c8aa10c9613dc1eb815482ff028c5a881f708320ccc422905f02fe2b34533806715a105fe20c833310921df4422905f006205fc97180c51b6629c43e08ae482ff054c217884520be36cc562817f15b107de5a880a300ae15941de841b14de426c94d81f703f70ef48ed41f78cba054c018839103ee07f421741f7958e2b9c52c8aa30c9604460f882111ecd03260518a8280b7028c018805b0192077c6028111237e441418180c503ee2ecc65b8cc9096e33320fbc1df01fe07dc2b781fb0c121e8429741fb83f61a1c6d984b71076334c3e9850c83f715bc6728ed518f2192c1eb870522790446051805b0192077c0888c0483ef330465c81f389ee136a088c8bd0062044497192e5018a02741ef845b0dde2114424884b20be1df43e581f30f821f9a04ecced1986339c25b8bbe80b7028c01880c903be016c8df9105060603146028c77058204a202dc8bd034a00c4088907525c64b940a283ed0a7e0314602809d0d8a0f7c22d86ef108a2124425877d0f9607cc135934d0f820aac15f8cd3197a3324107805b067907ce304858c813b22f46618ccf19ce336407f864b09ee12142c685050fe620743aa87d10cda156c24e862d013a0e4a088c8bd00620eb40d281f302224b8496f80c5079a07dc22d86ef108a212442582190efa1f2c1398cdb175d07de45e8cc318f6339c5df82c10c9609ac2f9411183e607dc0f988bd034a07ec422884b0f96044410c427391161f0463a42199766222c63741fb917a16d444485ec83ef22f41d681a51986333c63d8ce7177e336407f83d70582192c13584f7090a16343f887f30fea430c3a887d1103214b424e866f08fa111465a41f3875a06946048bed17222ff45fd8c030d8a1ff41608647264a211442487550e5620642ad827b0cd9032605180c9237e457c8828303018a03441ca841b03e61de453b41f38042070614b8a8282a715b429840c9814600c406492e325ca0514062829d02a62a9c5528ab314ee2aa40bfc4f710ed054e14e817f02a62124425884d0efa1f2c39d81c1068e13d42c641c187aa0e8c1fd834d149229543e08a4682ff0a745698ac714e62b9c5438adb04d60f4432584f702ab1c1415340c981460322091ca5b03e22922064c03101922aec5338aa715a62a6453d8085074a4e0c1a087ac81930a740648a61154a2acc5568a7710ee09ac32384f703e6055455440c9853a00c49c18123046605fc0a98849109621343be88190f961cec1d183fb068229d46508a5f152e19243938df104d60a8c33780c919b608620bfc03107464e0c14e8ac714e62b9c5518a8706820fec3d287ab0eee1f2c393858d018a13dc9708ada82470e8c9c1812302a6213439d83fb069a0d0452541538666204453c41238cba2b1c5398a5915ce2a8c543864b04d6387c70d92548223163466d8cac819b163466d84f71569015e3ea80cd00ae04262a3937680af0b5406685bf02a6042409180570b12155c2aa85210a3e11cc0079059022218c456c8aed11b62a82088c0d90bfa003c98a86910a360c2c08891c282a7042409180cd00ae155c2aa81530c620784558415385aa03342df84730ca2042606680570faa0b542df85890aa6155c290851f12f607842768473001e41645698ac911b62a62066c2d502a600c40668109104e015c2a8908104e5042602b855121020fdc09240cd85aa054c01880570aa242042a985570aaa03340bf81090b220d8c1c3897682ff015c2a890810c6903361fb81d90199054e02b85512102155c9538aaf00ae4a9c0518551210204960ec8eaa8213194440440cd9486194451c40a385e617f406c8143027a0e64072405785aa04242df81fb03ee03642fe800f08e6) (ReplayFast.packedGroup 6 0x37e09283bd00ae06640dd80df07d236bc38b835d06ce1e2436e91bd03a62a7c52b88a11505037e0e991db159e037c56b41bb83a62a4a0ccc635024a0ef40108057162a2ce459f856503322d1c1f48daf0e2e07341ae83671b8e1e2458c8af3116246f458482111ed106662b681fd2372230458492ad163105561e79388828b06647b84125841e2eec13d8283041e0084092887d25921bac92f81450376227c0aa8bfc837748cc6728cc1199a301c28181ba84f7049416f8107017e02e413d4283824a4b24375820f004221f402b8b0d163a2c8c14e8db284f7026c06b827a843300845a2420f83b2008457e812500421bac96481d906fe178c1c283a105be041c07b80bf0172015c14180d711be083c10c883b0fa60a5c343829f0a4e161c24f429f8042049437580bf05be041c06b82190bc60e84964837f041e0a7641f87cb06e50a5e5898b0f096e0b4a141d15104f7006c04180e484332cc459484b71605083e02b80670daa18bc3438b12835f06bc08840cd819a34f20e0d289158506ee1ee85f5115a0a7a0bfc87d0b19054e010805716290496092802105e104960108124828b015c6248c51189a0b745cd412982522c340e98a88825307640ef8a3082474554868408b8e46022a088c55f0a9e117c2d440b185820d043b1405b832600ba01ec4fd0a950086010803d08e6441402d8151037602c45f88c8117562a6c64984b703be325c3448c70816300f42398031058200f402d91bf00420314239910502a206ec5ea8ad71856343c69e81df096e04a416d8d42804300f42399105004202c45d68c87194212dc5fa40b180b600f488283f50b0a48dc8af813d08e646fc06881e7072a021c2128399009200840dd8bf5153e077c0a8863d18ee0b6c6448ca318fe192c2158071245e3f3a010c05b007a0fd42c29237237e03448af8395010e10940f3813d073201240f784730ada00c406281bb0582008436785550072069405883d702222f1c5f08bc10c9613f4218860282230ebc2aa86c30ada09ac9a687510fe61dc42c686cb019b13f467d40b18ada2e6461c8c1300d313f423b403980722a0a010c05b0376054401e910508e646fc062915f006203441ca8021058223dc03481290fae0b6c6908cff09fa0332034c05b0376054401e910508e646fc062915f01a20e540108c0505b630ea010c02103be070201ec05b00ae06f40bf8031007a05440348c2b1a8a325456b8d0f17aa0694058406980b6015c01e815100d205fc01881bd02a61ae4088820f0d9e1c6432e8123028a0a0c92186b3010a211482f83591759083e36786a51182211438c865d209e3a44324888b17c1054e02d81bd00ae05fc018803d00d20544088848f194e155436182c107ae2bac5f281a5269a1fcc2918d00822330f45fa83af022223020a2c56d097e15540a988451096417c3e5814500ce148c531414595822adc27e840c822315b42aa88451096417c3e586d7022218cc1748b92822315b42918c10807b157c83a92e3050a05141af853f01a215ac01e85350036079c043934a80d3016c03481111a860546288820e8223016c02b817f00d230ec01881bd1ab62ba465281a507be1b1416088c1108a4d345f1406980d2015c02d817f006206f432e821904f604441ef815116a20ef421f909b0c3e2114424877d0cae069464a888b17a905463908151050504460bf865d052e2d441de843f19322f64315909b17020e441038110852f1c840a88cd884f7086402b805b02fe197401881bd097e1ae413d8283077a18ac84d8391040e0a5c6508649175a24545b342979182211414b81a511162f84460884511161a94324888d1f5d0a5e57186a50c923a147d7837d0ba90a0e35c87210c2909ee10c805700b605fc32e803119d60ef4315909b0722081c653827397ca0dd40888b8c8433015c02d817f006206f41fb8721024605440ef8ad682a31b1c2af81ab02a1048e31180c903be2a7a082c383020901a602b805b02fe0864034812316a230aa091c6c70abe06ac5ff872102a101a602d805702fe086432e84bf0d7230f413983bd0c56426c1038bf5037a015c02d817f0062048c2ab86a51872306c03484fd1825048e53c8a810db2048c3238f8a84e712fc35c865d0e422fec60187e525ad08660de836c82a3160c96f81470a22121c27591450c520e042fc815082ff157c07385fd01b20bcc04d817f0a7e050c09e8395031a0e64212804910ae0b62107c4870cc103261d180c882ff039c2fe809b0a7a050c09e85a882ab2ecc65b84b7199103d629e80f480b706f402d411381ce17f406c85330a7e050c09e832b0b6e044c00d4153885e20bc53e40c98682244a058c40f0109028e36c8aea80b718d402d40698c8e1ba202dc05b16a202c4064806905b6028c0a98d2b1a4e2f2425b8d0282a7028c0a984fd19e5054e2b680a3237e031488280c902a605fc0aa8d0508ee2f0a0bfcba908ee322a0aac3d71a5e1bdc5e74153a37e031416d91051a0e34c40668c8e81472d4488280a305b6032401880ff02a616e48df80c50062055426585270f41055669f8c9717ae1c4c6884153814600c407f91bf018a0b6c88280c909ee121426588f7194a13dc07f848509961f5c69080cd87ae15b432585050efe1c9c5f1406980b602c40668b51091e03240d280a307ce05540bf820f09ea))) (q (q (ReplayFast.packedGroup 6 0x15c468e80cd10ed00f661c8c1b17ea00f46154151802605440ef8cea82a3004c0e6801303be15c40098557180a338c0a8801483f3241492f41f783be004a0a8c66502a2332a0f6c4fd02162c520f3c3b907ce10048d98143027a063c48541cd83a63ff202ac89f1665004e02a90bb15c6015485d80128253490c863838d0511004e094802100aa4e2c54f8a8301762ae400983e9219a295c30d82110c0a3e5495b8e3901c9004e02a802102522a0c9c58a9f0026079c5758719072e4cfc921884714ae29043c781cc83cf004c02a938f1525070623684630dea153a094c1e7038215cc0108013017a2ba41d78013004202f402a8ae907724e2c95e8ac310aa499402f83e5254e09b405d90b7270e245c14788330c5a0e7c30d8ab9097a031415491ed02521b5c09d8415107e13d432285048383008405e81c083cf008402a80bd254e2a4a009c02124c2004c57141cd85820f741a1821126461e62009c1cd0042015405d90930c823be400982f923d50736010811184da19fa009d26108f61b1c05d90930aca19042a48ef90cfe4e1c32e91eb07fa09bc1b3840b23f6004c30d80e50016001c8aa847501b614fc5a881010222106c7eb41c1920a29020d7c0bb102d027e0d785a880ab015401090b5155d015602a81d9004242d45204055804242d402a86cf120a240c04f407b80f610720ddc70f08ed024e119809282d70fac8d541638e1624220acc5590b4905561d1815482a71c3c370414986ca0522089c11311ad04a60ff84fa824b219c2834123916a4bd208ac8910229046e0ba82c6821f0b542df410b85aa0c1a079c0f303d902be05782f481bf1c3c3e1409f95c60154367871f0042241432e8a830d462b0a02ac05503a6077c2ab8021013e037c5918905120633042b78021120a301c67681fb10ee212c3e58cb319b613f4666815119ad037e0e981df1d560286010864101760f1c84a85492126037c88291bf22be028411880d101aa0e540f38425010e048c060861b03263afc5b540df82d6008204fc02105aa01e4755405580aa008404f816501be208c5588ae503b2290c4828ac5150a15bc325810b060644148df915f15b22a84062813102aa1e943d5877721861e2c28282a50902180c3f784f7042a1eea085ca8515ca1c7c4878aec81bf3ae475580210c8202ec1e390950a92424c39080a1220a46fc8af823101a203541ca81e7084a021c024812303f2186c0c98ebf14ad028690d872124da1a6c18191050b0a196c87486fe813f01e4094405580420b5403c8055156207641574079920a00c202ac0bb077e0b54320909500623ae4520402180aa008403c81d315f901e602a812501be364c537405580aa074c010925f024a037c6c98ae3024a042c03c8367011a027c06f810f04ce180428c80a0821f015c09280df1b2601542b983e906ce10041c180211b0a043c574847709ea210409d410f87d2172487e90a70f2e083419a84330016001c08d931c821701540e9809f024a037c6c98a5715c6049406f8d93021618cc033883d157220641a9410b824a037c050cd9315d1027e092847b00f3049403c81f700f204941b380df0042015c1de9127013e028203cc12500aa037c0e98d9314ae2b8c5758ab9158618142a640698ada01a202ac021167e01e40108055161212dc5964055824a015408792430e2e086203cc021167e043c092924300aa0fa41b3840124e2037c0108717011a042c1338601168a18cc033883d103219a4322807903ce175c0d1815909ea11da085c10f024a0154010815300ce20fc3e5812524860fa41b38401253a49c41c280df1b26008438b83c1011a015c0dd81a30342046c08581e701ae08340b192e70566139c2438581029506ee27a851104f616320a9d2430e2e2d12087c0df0042054c02b935315e607c40dd405580422cfc092805503ee043c02a812503ee04940e683850702015402b871926b20704103918d21460ad20e0c153004207020e6c055024a104c0fb810f80aa054c09280df1b2600840878b4514822bcc3358b08821f29145858b49096a2bd2050c08d04ce09742f8862b0c25027e04683bd0c5608340048007008243ba02ac1cd024a0ef406f81530756364c0108b3f118e2d1c5208b090ae2069413583970c92029c1ef869d108a212416182c505821dcc3be8b1905464a2c02a88b115e614ac14082130142027c08741cd81be158409283bd02a6008402b92bd2536070645881bb964e186c0318f7281bf07340dd81d301be29ba0ddc02101be2bf20a2c1d31629037e09290bb028a074c56780df0042140c92f414580422ccc06f80210a062c9a06fc1252176037c0108145037607040e98ace838315cc3d041bb967e290459980ff0996149c23b41458042015c0a240df839a008406f81fd168905160dd8b1481bf049423d81252176037c10780df0ae618d40e98aeb0b1a1fc482e81c081bf049485d80df024a05142c0800c828b008409283bd028a0ec41ae912700332d1c59f80191611051602b8021024a2c541d583bd168e29045998b3f163215942b881a501fe0b040538b09257a449c94d8af3116205149b1427b8ada2ce2107c1d315c5037e06f81cda176049206fc0df0042015c0e681d301be015c01081cd037607f42b987a1159d07f60e98ae8839b2c545998b3914822d140ccc0ff03e5) (ReplayFast.packedGroup 6 0x13420a8c12101921c0492181f302a23a841ae8383077a16ac0cc415183e61c040908151049a067a0a8c1f302a21c2438081212486329c1a580c90e7e079c16a83bd187a4cfc1c8865d0dba09ca0f9c1210e0223dc064847b03d606a60e987cc82a30544090870103523a841de834a83530544064873f035200c40f341a982a2032439f81a903cf074c45441a982a230e4650812101921cfc0d28701267e347444782391aad066645281d30f8d0546380815103a623dc59f415181922b8a090c0c90242054438a814f155d054609080c919c62b8c0ed88c2829f07744614121819215b4380858b029e1c5438681df03b2105c57380310eda43fc8df915f220a1a8432280c502622b0465081210fdd053e06482f10e0223dc091414ba1ca3adc03581c482431e443c987370fb6133a06fd16321ca01ac07240c9a5920d2c3809241104102c64dc89c9064a26a2051c65d0142015401881dd09fe004c05884bf0d72032432580a30a36410a064ca870c7629d2058c65d014201540ee801309fe0a14440864b097e146c872902908562ae2050c05503ba2b8a02ac01300aa00c44e7806d859e015a02ac013019201542c2806d216a1a2c07382df01ee07cc050406d80aa11cc064821500da06640098a0880db004c4fe805522be052c06483af0aaa0b542b684bf002601b416b855f0d9216141fa872908ae46fc06289c3044a192c341847f21be1b52036c14b042601b203cc4fd0c0e1f142fa406d80aa46fc068915f099210941fa8585246e053c1cc81a901920ebc36782d5097e004c4f689c3059a192c1dc840101620cb470b80df0cb618b42ca88030d2e4c4a02ac0c90026054485d90b505be03dc0f9806d13c627ac4f289a9096e01544dc406d8192054416f80f703e642d485d84bf0026079c2fe813100f2015450689f5215a26aa02ac013097e054485d80c905be03dc0f985fd026201e404d85e30d9e1c7c85a80b905aa01cc342812100aa0b94938806d00d20da410189a083cf03240a882df01ee07cc2f18381216a42ec2b684bf0026079c0e2813100f209644d5807300a909662aa806904b2174a03cca0700e601e20a8c013097e0324367871902a20b542b18145267e09ec06c80e70bfa493429e803f070a007485190a50d2e126a13dc0c90433004c50f89c3059a27f2064c4bf002603242c2821921764b2485a868b01ce27bc8df8a211366120c80e89ff138a03142fa83d10fe21ddc39342198026032451280130d1200f2064c4bf0026086485d92c913de288451489ff0c72212c06487cb13ba01cc241901d0be908661098013042a155c0a28a27097e004c254856d097e004c2c6851b0fe241743cf8219077a289210cc8c1097e287c4e189db13fa27cc2fe91272516218c2158eb7246a409210ac0131305084e009856283ff075c9bb41fd83ba078455741fb83ae078459141f983ae13420fbc0bb05dd07b6087801503a625ca0f3c0c50ce226ac4de8a0d11ce27d20e6c9ef03b226720d7c98903b226a20a8c2d50d324dcc28b87bf208d00f601e89828297004c50f4145802627b2066c98503be27ba058c3e703560ee48a38ddf0801028650389bd13ea12dc4d54079942227ac51180b11941018e4f381df12f90166239899a80ab26d44d689a90162269a01ec1df13d900664b881df1371005608780311319004e010801903f2004c0e98019002a004c010803d07724e2c1f490cd0802304c5938c7d16ea46fc8af83030462084406a813d22de3ccc02c9364807b00f400cc01303a600840318905002a1d5c1f9826d0026155c596801907724e2c23d933d254e10145a28b1500aa01e441f87cb0bea13d427e8b390b0205342438e490de6052a03cc1af1ccd0066010801900c70054009802101420fa484c806300f20512031c01303a6004c1d68015004202841f490cd0c360ee4200847b2716155c0e680cd02a213f40318b450606350a0a8c015014200849c583e9219a0ee420080cd039a004c1d6861b08f6155c0f381f700c707b458c806315e6054459c41ed87d2433430d83b908020c0c0f68d0f0c5a192c83141f7802a0284010938b08f60fa486683b90802186c0e680cd03ce004c2ab856d0b1a1fcc3fa905f1032399c31681ed15e61b4c3258b2c83db46fc8af839b01aa034409e83950326063c02c813b008e0a4a0f3cb45194a2e2c8af82310c0a08440c98fa8819b073459f8ca11712457c181839b0462084468e8193019a34f42158fa4839b186c61c8b0916aa457c181839b1106306c0c98c2b085613f4812415184221f7c7ca40a18026074c009802101420b5403c81cc814300540fb8b210142240a00ac015004207e400a8d0102a2008400a8c1324be33ec324938b18fa0ee403c8b5107ce426c1608cf5005e2dd419f831c82a3005401ec01303be32c200ac021002a00f41dc8111082500f60108015003324140e68012802b004c0108151002a00640e98b4680334e2c6538d57187a0ee45a8909b03ce348c6a283910c362e3406a842b042218148728fa6802b0544009801500321c64921861b03a6018c7f340198026074c009815100424e2c00a803d07be1b142ab81a5167e006458c839703da0b0442283ad0e5609a433f403d83a62c2200ac57100424e2c1dc80130aae2d4484d81e7018a00f40fd801509fa32543ce8b7e83f7)) (q (ReplayFast.packedGroup 6 0x4b9450940578026054400681dd00aa06c40f683ad0042271c5118a01142e26d42bb856f25ca061c13589df018a032201ec00d03ba01540878557004202ec1dc933f0c160a54137803d137e048450b89f7095221da01ec3b910b603042a24039801a004c0ee81510406015408781b1034a00844f789b913e21c8403183df0d8a1e7c2a492e5108a02c44e940318026077401e401380420034009855502a200c402c803900ce015c03d800f15162a3410c80e71522056c2fa4057801a07dc02b4067807201a42fe82d501b200fc03380d90bfa003c00683e50d9e00840738719005e49341c2801d0566428c85290af0bee1a5c911824f0952146c7a2817b0da101a60ff80678072003444c800f00aa25f201cc1f900421b3c38c933f007101665578031802600c402c86cf077600842094059804242d4018806702a2004c367800d001e036402c8cd9176a0bec65c8cd3106a417499281cb18e1016600690b500ae019c0098555043201a46268b9b00b2311a034c013007a42d40338079001a03f431d806900e6083a034c00d002633245d98069195501e6006802119ce2efc0348cb480cf003485a807903ae2bdc0098555163e019c41f87cb02fe142492f4079801a054485a899100f2004c2d388bb13d500c685d80cf013a008400680a7117a42d40188151002604446018b91028a028c5fc8095059606ea088c031001a0f7c22d861f108a417c6d9884b0f96008436788bd216a15542c680a3012a13fc0fe40cf813a0034053803102a2004c02a81e71371027685a80130d9e008404e8c08814f054443a40a3976633240678bfc80f3008459281d713e1004e0bc807915d205e403c80a7014606a40078ad7001a004c0d4800f0042086408886b90db2146c7ee41118352086400785fd001a044402b83bd224e1594009802125160ca494d81350a36091c52b40a395c605e40c481a901460034009810f150607ec56b839710921df40c380c50f8229ba0fdc3e7001a004c1de86410cfe1004137836b0182151456b40a38062008400680550c76028c54b41a99136003410a418983124b9456b800d0042028c5614189801a004c08781fb031207fc006801312da25c428081a883f70f8c1de928b0176190484984010cfe3be4205826f23f64bc407240a782f22abc03cd0bb259215c4010800d0e3e339400985e30faa01e44f790b5074231445de8cc10c8e07ec63c863b0582335c0078c070cba3a2405341fb801a004c03c8cc105be03dc85a8bbd0faa31442f18385074227bc2b892e500e609e4919858d10ee1fc43f98c0720ba1e1406c88010c3e2db41bb81fa80db0034009806d021d05e6010817919da42ec576417980421862073c5fd01ce15040d581788447003c4e541798a4a05e210cc00d09fe0152109c0bb216d083e6368c7500d22e920fec2fb176907ee1a892ba83e726640078a1083d7264c00789f683cf278c4f38085012a211411189e4835300340098978833f008451341998d0608920a2c00d0bb1033650889f7135a12dc4df407983f627ba02cc8c90be9008603c802103fa008403c800d042600f6006814480434b2403c802103c207740eb803d155e2c8485a858501ce2eec6028ce3096e32fa01ec02103c20162010c02102a242d403c803c80b301e46744021801a0084066819903b2016400682188033003402a8019137e0b7c97280f705d626da0ccc079001a00844f640cd80f200344f781cd019a150c2c2915f01ce01542b38723142a1db487f8e2f09c64bb20adc7f31196297203dc07b114501e603c90bb08e6224c03c847302b502861ad929d251501e623d807880f707740eb8a3080f3028403c807b21760594087819f15ae095401c40a183ba01ea03cc07b03ba42ec541819f237e0314006807b217602840cc81dd0aaa0034561864b00f22ae20cfc42d00f5066603d90bb10dd01ee006807b02b600c416a815100aa0954509415ba17622640a8c00d002501ee85d800d0042270c006802100ae01ec8df80c5033223a40188151047206944d8800d00aa1b0c033826b096e056a0ccc031001a008451089b3138a0eac1358055142a27fc972856f0c9603244ee415b906a491c4fb92e513a905460068021143d01ee85d800d004208e40c4819900f6074c22e81e6829f12b428a41238be20ce2090c56d0ae2285a085c06102b5032616083d70f0214b4064410986d61022064c6790a51003638080c90212042c0918121033e00342c08c5e82470424380812324860544084847b0212048c38083e9218e490c0f9410ba54a042a091c123257e0422091c2d5029e0dac084812302a321c485d88a68247048c08480c90e02354c9648277074d048e380834b1aa6048a0a7c14f259204240a88b5108f622a40e9873e82a30424064847b0e59053e084870106960fa486381eb02462d440d44123819210440648d428213048c08487150c6e077c9648ae2821318dc96480c919aa0bc45578303029d03263808109019222dc09140c9819204240a8847302121c043c481a8819304240a880c90e021e240f541518212032423981510e2a0bc20a8c10908e615fc064820e82130424064873f02a207744384239859225c2090c24518cd04260a88121019212fc0f982770211080e0ee81d3133507e60ff898283e7168443641e78522441a0ccc1f9113a) (ReplayFast.packedGroup 6 0x440c163860b267d01261248049089a111c80c4049a05e114c8074047803616141fa8473237e457c882830304620dbc91b810101a204f40c68741008e06f408784010a260ee41cc84250092214c9a9404788e6028c0268902803701e400d858507ea46fc8af923701a204f427980eb008e0d8c15d40478736457c09e91bf01a213cc3a08473220a08c4181804703460114021813b04ba03c2023c39b01d6051c8af813d237e034427987410606441423983f50b0a1b240d583ff06ce03c409d804708c211a42338ef90a9e030c17e414788e623da075c4730146240a00dc079014603ac5a88173028e4b8433086370e3e09fc32e80d501a2122c82284f300363c2c4038451204103ae05180eb0343054c00a40eb81d6028c38c81a083d303641cc88568343490c9ac84090ea6000c19540eb81d604660de810e81d7028c38f85fb00f2046c1978339034641dc0d080eb0232050c75b83950f920e6439c915120e207a219cc0a30e3e17ec179833384fe3452197c36500061ae4195c0390c36412a0b4c169272a3b120b4c16908a2112c7dd4329a69e0ca47e484551f950ca6225844d1fa90c9631983b3079e0d2493f431d87720c7c4428292828b0c340a2411182221f64303431b80d20d0c02a430b80b207c402a4307a176032217ec0f3073d07d62ae81f485cb418473342c78b2a4bea0d4c63320c21fb20bdcf3b02f63b220b5c0a30e31047e0d48179068a05aa089c1fd00420d3c02a8165058e076c0ea83f90192015c29c8113023e072c02c8163007a0b9400942fb81461c8a059c3bf073e16f43b780b304590be66f2874311c90bd60ad825903a20a8a178c021019a0322177c80f00cd0bae00182d31fc508b61c1822c85d3063c29d400d801a0ea493f42e5818a15ec473400d801a0f4a16ec00d268d0b6e006936a818f003406342d9801a30c213fc00d04fd0b4e00685b0859f00342594003801a000a099c00d02650b36006832e8597003451e42c9801a4cea163c00d21650b160068e448587003464842b5801a26ba157c00d172d0aae0068b06855300344e042a7801a30d2152c00d1a950a8e0068ade853f0034285429d801a2a7214bc00d18850a560068c728523003464e4289801a2812142c00d198d0a0e0068c1e8503003456a427b801a334213cc00d1a7109de0068b1084e700344f44259801a337a126c00d195d091e0068ba0848b00344e64239801a3172112c00d1895088e0068c62843300345074215801a2762107c00d1439080e006897e83ff003450d41fd801a28620fdc00d17b907e60068bc483ef00345db41f3801a268a0f6c00d16a507ae0068b4c83cf003457841e1801a2da20efc00d170907760068aaa83b3003457041d7801a2a3a0e9c00d159507360068b86838f003452941bb801a34620d7c00d157d06a60068c82833f00345bd4189801a29fa0bfc00d180105e600689f882d7003462a4163801a345a0adc00d167905660068ce082ab00345ef4151a6f241ca0a2c8610c2504d641c861a82430e048f441118aea121427c842b0999043e002802081cf084478a81b31e65018e09c87590f16018a058c07124bd01ee2f5816a800b0034058800515ba039c00680051a9e1c746a885fb07aa35240e8837b00da2cec99d835f00f502c600680b101462b746a880e791ea033e23989028163028c05380c9001a1b9438d80cd17b624140588c32819b003447a40c9801a2b72058c65d02c5029e0068d4881470034002409d801a2e845ee8db3179502160068ba117ba08f45e5407b801a23e203cc00d19ed01ce818901b088640fa036c00d11fd01a60068c9a80cf00345c140638af24cc418d4059801a2f6a02bc00d167501560068c60807b00346194039801a4c82018c00d1a5900860068cdc8033003465d4015801a353a009cd51001b003400981df03b207840a88031004200544b6897d001e25c400c81c70f49006600981df002a07840a881d912da00c44be806d12e64b944ba800d02a900560188151002607840ec87d500320054111898c803300f485a80210062054400981e103b200640f58039001e26b485681f28073006400981d903c2054401881eb007a42d401083f7035e42b44cc4019807a42d401881510026078402a8057003200e404a80cc807300342b390b5017200842b8803102a2004c0f089bd140626ac2c18038803300840a8801303c20fdc0068db30d0e20d441d905d0f0e021400c4057801a015401e803102a2004c0f089bb13ee025497289f526ba275202ac03d216a054400981e103b20fdc0d7898b132612dc4cc403d801a159c85a80b9259200842b8803102a2004c0f083f7039a28544d9800f0b0627fc4e280398bba03144734021806200340a8801303c207640ef8021130e267c50b92c90faa0b7c04a92e51452274407b8a0d13be1fe40ac4031801a054400981e103b201544cd4013801a004c0ee81510062015c034403180d2019c02c81510072004c0ee803100c600f497280cc80d30544101801280cf054400981dd0362074c006805526ed01660a8801303ba067a01cc00d002605440ee80390406015e0078055142500e6009815103ba080c01c803d00ae0164031c03d03ba287c00681dd00aa06c40f681a50842018c1ed861f1386103c4d840638ae200344db89a70cf6275a02cc00d00aa)))) (q (q (ReplayFast.packedGroup 6 0x9ec14a86a100e2046413940718d8637b409b8345050a16bc34581a503b901be00780010076028c0378070811318cc0ed818903ae0d3c03ac3d104d6098c04c406f81d60014319800f0002016c01d80a3037a46fc06283170c8a12c439e806f02f10016007800100b600ec07580a3055e07dc12383d10e2200140de868b056a0d3c042400583ee001407a8a6e80e30f2c045406f82ca028c8af806f1e76069c3a480970f7901be8df80d107ea161491b80a301ee05ec06e86850e4618dc036404d85b21974026403b8002028c31b800100b601bc0bf80190c96028c01d871f1a2900ee05d80a901a201bc000801901d642d40ee83b50aba006c13983f522be01d43168ef9007601c443c80c1063e010c1668369079101d6000805b02fe192c83180ea80e3457c06a827300e200ee77c80d1216a077408684c9044a030401d804301f2078412680751d3101c605d815f04f6457c00c90b503ba1d240d3807108560932038cf1b03663cda037c01b00b603ac1d487110152031406880710aba076c15481790c96418c03c80ad073618b41fa915f0262022410c811108560a247e7809300dd0226098815710f20854060890703e501c685a805b015203ac3888001014606ac070849500f202b41cd8585062e02240e9806f0bd604143a78070811303ac388805b015a457c09883f500f242d40c481af0c9602a406880c5075215640889063050218b40448879053a0c7c9ae81d6815346fc007406f80b60fd42c2855f017606ac8b8865b0c4e1fa403c80a9020211d4251806f0209024e051800100b6167c1004089817618b4090807901d61c4400d805b0002028c056858508b20c5c3918145105a354c28d810480b711cc00740018002003a023c0d9015e17f2000c3e70b0a11cc8af91bf01a20004118833101ce4414264928b06b61bfc04483b90eca03ac02c86331d923ed40c081fc800303ac000809300b60c1c1f3905b22be11cc85d804700b2433484e8255067e0b5c02a855d00d209e40fe80fd01f200c40cc9278812746fc068915f0b0a0f9c264835b011221443b44047812e011a000c067237e457c2c283e7046602ac0738093077210040008e17065a02ca000c3e7015616148af91bf0466039c04983b90802000423980a3210e42fc8878697025a47b41ce820b008200ec11f931305a5039e86d88430dfd024e07380ab0466186c04940e781ce457c8df85ff00b60162073c0ab04660dc40a38108800311cc0518001267e12c487f4001815608cc8af84730b0a0f9c05180010d6e0b1c25892a12226385c07387cf0469039e8df915f07fe17fc42d86ba800302ac11983e70b0a457c23981ab0772100497e87cf01660c9c0008101101d02ce00d836a8157046c8df80d1018a0f9c2c292370d92028c0d5905900b6016499f80b30e0209a4055862d060e00540b180691cce192c1eb883681570f9c1db858508e6457c8df811b20b208c402d8059080208cc91b81ab015603c48b7812d050e0c1c0738068825b05b4407411b88e600f202dc473007a03ac8df80c500b6058c325873c808f1c040a9804711b9033e14c83348073028c31b87230236033c35c82d90cba00e4827411791fa3fb2037c06f07ea1614186816102d101be9048323088201bc4168e16820b0ca4080c0e1237d03ae0518014815746fc06883f510f202ac18e408f801e028c00d8701012e023c0dd81ff052218dc3b686a107ea028c239933f237e457c15381fb018a04c41eb87270ef61e3c190861703be416c11140978e02028c1b88636811f003c02dc7010eda011c23988d4808f1b0c2c283f50e021bf432286c9014606ac6a98637060e01a4239933f030e06941da803d00b2031404b826b07ae48ac15f82c1073e0edc02a400f8146068402d83e70146006c05680d9001e17f40618749008e01840478719005e101c1279186808f016c1f380ad001e052c06c80a3003601e4072846b0e32011a061c5fd01b20f9c05180af8e3200bc1208406815b028c38c833280b7028c2fd871f00b60cca054c30921c610e40578007022d016e051871f0bf60fc406c80ad21464294054826d05661834836801b00f23be409790fd00b502a605180eb015a006c05480c3014602a485190af0e3e17ec08086331fd903ae06c83f10036003c0e581c505be02e446840ad803601e400e859d070a41b42f1812d01461c7c2fd80a9015a40dc07580c383ba030c53740eb81521c7c2fd81010c6603aa080c1f701eb076c15a40eb9cce413441e8469103240842228668815b02b40758647041e076c0ac40eb8032076c0bc40c3835e42b40ec40a984b20a8c0ed81fe80b73b447e9844d1fcd011e28d87388037028c00d80470092046c054805b0c8a197448282f30bfa4a9c0a1813d032617ec38f81e9239a387411d81df038e20a40f540ad835e191c0ec405b8092011c0518ebb00b60bcc13f804c8093011c00d80a300920bcc0438191032e066c13f865d009a0f9c8d98401039203d43e440498092046202dc04700b609fc1f880d90bfa4b9c07280b50729016e02380a3009b1c7c2fd8ff08093011c00d80a3009202d40568395009a46ca024c0470036028c0728049009b1f245a883e70e32144c0828406809301e402380e501b2197413f8b5107ce052c00d8049084a144a024c3e70146016c0e4882b0092) (q (ReplayFast.packedGroup 6 0x4c130880f1d4a05bc0f9401380523dcc0018ea5019e0182001c0291ee6011c7b580031ebe1d6c07a8f6c800700a47b984971bb2146c0018f4709ba13647b780b31eda1d3c28e40038a3a000c7b684ad1e5e059c0fe40038a3600a47b980471ed602cc7b7833b23063dec18c801300d22174001835b0e41004e7bb8f7b1efa17940094047867e00a47b980471eda02cc7b780f920da03f2023c46908d63dd414980fb1e8e05c415a80a3008e07fa07ec23504be07ca07dc46708c211ac24b8dd909aa053c07840f982e203de21d8f4681eb02cc030d06d1edd00a60148ea500c203ce046861a80c300a47528061086e3dac30080a1014e3df408990bb0146001410181ff0e320b9431983e9213a12aa030c0291d4a10dc0b28f6b00c205c47a3406180523a9428e81130a36018407088af030e0b6a009c6e7002501267b58f2f1ef20c14171824701460122014c0291ede03047b6846b22ce03c60518f111e5e06cc234915d1eea0a4c05382a30c6629ba014c0291b2e3dea014c61b233a3a948be8f470bde08cc078825102c23d7c7b68029106103c6836825c807700ec05187231ef9039e0f392b30399037e0ad81d503fd0376010805703aa07f203cc45100f10366302807881ab114c03c40d1889e01e2067c44d00f1031e22580788187112403c40c1888e01e2059c44500f102c62218078815f115403c409f8a22027a043d0dd010d02b61f780ce81570b5418d40a98b8e4442008c011024d006600c81fe814b0ed436183890fd9027e24384e922ae050404f40a18076029a03ec07d098613047ab40999ea201f42628fd0812f067c32381cc812b12643654093891212ea047c4610c5100ee051803b0c6d021e25791a5056500ee05180150e02001401d800100ce490c1f4805ba18e0b6a015c42b00f100061f490c7000a015c064800126b2016a000c00500ae021c02a83af07d2431c06482cb01460c6c03483d90582073c0fe800100b201c41858409080e00ac0fa8385007a1a0c169808f012609e403187710f06100c0d982e6812708cc1f492ab0a22121c32982050b2e22e47a385cd03160e3a047c00100b2001402b8055046604c409c827925561604288848724c6194c10280a5117217349c8408787d2431c00292b905b500ee051803b0029003e092851d0d3204ac169800f1e85021600280a68107031c0fe40738616019a007c00f0406091407f8288801f0b7400781d680d7001420f402b875e1b0c13581f12545002e000800b21310006000909d00170fa40518719011d00060518367001606540cd861b000247b420584b905d500061b3800b0006186c0c7819b032a021c04180a70002028c1dc925f01763be431f828f045a09bc287885f010a49d4246831501be1a6416980728017002c1b3938b005602ec07292b70c360bba015c00b014e00041b383b901760394015820b0b9e00ac13780db00d64ca48f680b08017023c051871900be0d9c9c583b90126084c1dc862d24ce00dc00580070cb208bc07981c10829024e13685de810b13cc2458084811f04a41dc924d007a0ee475080690772101c1c6840906c60cfc99f933d014649349218ea10192004c0b1805700aa019c00a81b50c9e1ad4108803104f2144427780a702a61cba045c0210192076c0fe408987e609d2042c08305d101be1b3828a803b007405183e50b26032400e80c3003a028c38c935900dd00ee0a980a6803b11cc00e835d00de0c1a00ec03b0c3600ec00e80031f6501d6024824680e30164023c633014d00ee99680a102d50076051833f081200740508718803b00ec0ba83e5067e10041c28409003a05ac35786b10de609e415c91a502c6186c92f800308563f2a01dd05900aa07f41a88066803b028c00a801d060e00ec36783eb008e0d74037c1b105b500ee2398307036200741ae82da803b0fac91380c9014e058c8d68059007616b489383a1077a0fac1c18337070a0074925806f081204c4062801500ae15f438086330fda20d441e87590eea070c1bc88c500cd01be82c805480b7073c0fe4049844618cc633403b87d6489c82c912707060ee419a8337043a0ac4156809b0076019c02484730185012625581fd272609dc0e781d68077163c09f84f301c900e67da8f7504863f8200dc3eb1245006612c82a503aa00140ad400f81f608e2002c00100b6028c00291bf0099001600280010032023c062800100b600140bf864b01d600ec39e81f6800b03ac388801b00920f44037800f0fda076c41a905d000a08648dc820f237e0a840bc40058002001400d805b007101be06487d50009012602d803c8037006c002853703b6032200dc0eb001e18cc002801b0a6e1c441d4800100b6080c154855d07a2044c93f400f80760162002c00100b600ec05180050c6e012400782b5055e07dc12383d1069e076c042809514dd003e00080a3000a18dc02d80eb0d860ecc319806f02fe0894135800f03ba06947338835248e4b9414a400f800201bc112800f0146001431b80eb25ca0a543608095050901be00780eb0c66000405180050c6e016c04492e500de0a5c1928559012a08e2037d2e5058a0d3c03a823d012a0a0a007c0eb0c66012400080a3000a18dc02d82730552091497283d104d6247410a400580b603ac000800f000a18cc03787010e22025c3b6817f044a) (ReplayFast.packedGroup 6 0x28405380a303a2032405e80530c663fb416380bf0bc60b7c8708381070a041c06b82b880a705540fc80a307c2211482f81d1019202f405c92a925b60272028c6eb00d9013e0518fb906ca01b2024c08501b9011e12e826500864b32022c65d00a100fe01381230c25009e30d8003214d009633b80030c35008e04685d6803f05fc0e882aa80271a641698012802f40040228ffa802301f404c400fa3d60bea002d021206e03047854003801e004400185c90b861714071808d10c2005c00f80a70146001417d90bb009e01d4255930905c219f200bc011011a000c20480a102263ee2007c5c50b86171c2e480030022094c2ca843d0142028c046800f0e46044c802400f81c6455477c808d01c2029c00280a321761024027800f0e32216498983e90a3600fc200880d10d2008c01e84ab2612047c3258fe88023000c2e485c70b8616cc119801120da0284051805d0092011c01380170922009476c8fff01823fe2012c0530f6e0092029cf871d5a03047c240178e46147400b82d2804b40347718053004901762e485c31df2028c01ac0a700b218cc00a402583020092013c5c30b8a40cc6e180c11e0900460018010804b009c8fc920680273c3481180c1207100462ca88388007000c12d85c90026171c01285c50b2a438c00880a11fbd004612d80131fb6028c391836706c242ec16980110971000e2e385c50b2a000c34690e31b2e135c01a908700ba028c35e405d8b8a171c001859521c600d48438d970d1a1794028c0a105b23fc201ac68d09ae134c6cb920904a20adc83f80a307e61bec391836706c242ec28e8011071d000e2e4800304a2096c2e385c30b8a16642d982330142029c24a80290146001477c87230e320d9c1b0835b07fa0ffc85d851b0a3a16042438491071e03b4008805108ca089c14d8061006a0172030cfc11e3209f4255405d8006108c3d887b90cbe1cc403f817d0182377475940518abe171c2e1862908ea02d44694025802600947e4404f8602416a025c04b009e030c0678ef4809f3bb4057902680973bf481d80c72059012678390350182407a023c0471dda3bd40588ee2808f011c80a80c72019011e03c80c1204d01160608eda805b022c88282f080533f1c7e980c11da1009676280c11f79008e1c09186803707c40014017a1320edc1c5830105fe04740a8401380261a3400980250006006c2f78613002e17bc871800725ee3b042e0803520da3acc9058e9f1ace35942e28ecd0926008c01680291d9d00b624983190bce092c41287b30845008e76488611d2a09f45e740178bde438c00392f720da482c25f920900f23f047a78e091c0e3ca47c7801702ee08dc0148f19005a1d7c011402988ca11bc2704017804e3f047a78f8f1f8a16ec11b83190bce005c3b3876b21d61fac0f1824b0d4e0b547e1867322d1006e00985ef21c6012c836920b241200940148079008a4d54023846b1e9e3ca47c7801b1f89011e24884bf0526011c02c8003004e09f47cb8feb1eaa08dc0bb8077223a005a023c6671e2a3c84787801702ee01843b540458026465c0224029a0da482c9048d651ace00a4272808f008b121c9c885c5214d00a67598e9f1d2e4d54767801b8632058c02b80690196006c01e40258206004e00980c701623b042348013018e02c4760846b00063b2414980c701623b042358e9504fa171c9798ecb0bc2429c5f086130c363b3c2f8823309823acc016805d0eba197c8848435042d004e76180791f7611a40018fcd00f23eec2358f1b004e186c1198251005a3e443b080510e8a060c03b4003803e3a9400180291ee5000e0018f71003e3a940238f4702ee00947bd82cf1ede004c03c8f6d20da09740404025804a000c7b8801f00923a92012c01f0026097400f8ea500063dc424b8dd9018e01e47b78f6d08ce118427084ae8027007c75280471e8e013c0018f7102ee004c7b780451e5e009407480af00f23dcc7b6846b2412171c7888f27012201948c5823304a215a40f28f5e80cb007c75280031ee202bc7b980451e5e011c7a38f7b236e0194119825105f20c647af40658006007c7528f71015e3dcc024c0791eda004c0408f6e808b007c75280031ee201140578f72808b004c7b780031ee2007c75280471e8e05dc24b8dd900f23db42e39071008a11847bc920d084e3d7c24884a709ca3dec8db86750bce0c6414f859b0d4d004e00f80131d49011e0238f73003e3a9400180491ee101863f0829e8093031c9058f6e808f007c7528029800602bc7b8401f80063dc400f8f6f01863dcc01484371ed500a60018f71003e3dbc0618f7301623db42e390a71ef6183c7af85e900ba0c440149165043608cc070910f0d7e3c9a014c0031ee2007c7b780c31ee602c47b685c7214e3dec26080a909221dac3f08185053d007e03290e71ee6460c7bb80031ee203447b684691eea198c05340138006031c7b8400380263db42348f7508d60a4c00180291ee6007c7b780cf1d4a066c0cb85d10091007e0098f6d08ce118424b8dd92426011c00f879a808f37640098f6d08c2119c24b9213095e00a40238261101e11ac7978f11037206cc0e3404780263db42358003032e03c2009c00300523dcc06a80b31d4a3dbc0c8819b06763d1c7b58f7b0626213c034400380523dcc0018ea5019e3dbc07b80030052))) (q (q (ReplayFast.packedGroup 5 0x12200bc4f108660bea008c08502ba146c0084009800a002430d800d8006096c01f4009800a03cc04280a300121c6417d83ef0c36000c12d8797004e10cc00b4009800a03cc00c800d00120014001825b0c26009c03d400d80320114050802d017201440064019810a0f8c9ac805a80230c3c00882c2802f0cd4007c2d10215003605082fb1e46044c7dc80a70146002400182570076016413e8fed058e184a004c2fb0142028c00c806500e23fb2002c00521760014004800b00c1002606486010146016400a80a10352029a002c009000a0cfc90180a1014e021417d800f002e007c06481bf0aba18cc0068020803f028476880b905be039490480291fa6459c0638fde802f0cfc05080850146077c67482f5009a1bac027400f800a0bec19f920301420214051800f03be33a417a804d26da013a007c00500120cfc901800f0c5a005c00f80a700d60524087401f814201740f040178b860f1405b80170049003e00783c5016e0a4c00bd211036d003e0428ef904ae00ca004c0052406002430d82571df2028c00a80592406002405080a70c663fb405386330c36000c9018005001205ac17d83670c260074042814d0a3604cc041815d1eb9002630080a1014e0214316800903ce003c0e68725012e029a007c5c30012003c8e585a28013170c004800f0442184a007c0a3058e1adc04440098b86028c00491350c86189496180488013028c9a48048800b00242e18047000a005c0078048802f028c1638016801f001400782210269005e05186b701120122002c047002e002431080a30e3e003c12e80a1003e0a34072846924120b640024017808e003c12e80090b86007c146928101ca11a490482fb0142184c01380170bd643e4164401f8012028c00f40478012028c03a801f858e04d2007c0090c5a480c30080a1014e021400f8047001e46b484e81ed07d2039c47581cc808f021402390b50065011e04292a10faa00ca00fc0090b86480c051801f260602140198025814606b413882f6803f01d4007c0650013002412e861a8013172400480bb024247ac0078613004e17ac37c8048801f02ec00740098012007c009861a803f0bec901808500121f5401981ef004e022c06480a1014e021405182f5037e0254319801f200a3eb408b8feb01a60c4414a401381461f7420440098b9202147a58d85041a011c0048007016a039487380db1056009405080a305f618749898012804b0f94012802e80eb028c9c6909c80cb028c9824061810a0b6a02ec0c90aba0214006405181460454028405381920214066404d810a028c06f404981460134051871f01d60084024808500ae) (ReplayFast.packedGroup 4 0x41ae801d243e00f404a81ef25b201ca000c00b014600d40008363254e004c00380668003021402b806907b202840058059014e028c00a87ed106a0ed4361800300aa0b040528751007a09a41f28001001a02341b3800504ce0834021806f033a00bc02080ef09be215c158930a801b015402c8067040e006a000c3e500d20154160808500ae0f64050800b00b2029c05180150fda20d43ac8035006e000c000805f0e32058c0068279010e04e42bc8063018a0c6c03382b32496249c42b808d043e1bd4232802b009611ac1cc846f1eb6144c0c684a50125003600085950b320f940348055058202840058059014e028c00a87ed107a1dd441d8787076a00d4001809b001a02341b3800504ce087c0f7802300620b4c07f82ec801b028c38c858100be01547248067226602ac94f809f05a500061f280a3002a029c92182bd0002019a004c0530041001e00180a3001208ac1148595058e001c10480388013000c05382351d7e3d9406c8fe0800b000c046886a8007001430d8003250d001630d800504b6006400180050c2617ac2cf8027011a096c0048085002e146c0418011001a003c0564011810a04cc0ae8f5900ea044a004c00501e6002430d800304b6184c013859f0bd617bc008401981460062008c0a30022005c00cc7190812)) (q (ReplayFast.packedGroup 1 0x21416d90bb0042021402b81d5000307f400091df0dd6000c05080a305f601b2001d0bb000307f406480850596002400580030142029c051801500b2) (ReplayFast.packedGroup 0 0x102ca))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25194 : (runProg 6 (evenMask 217) (s25194,get4 s25194 0) p25194).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z300 := (m.sepC 6 (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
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
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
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
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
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
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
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
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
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
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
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
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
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
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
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
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4177 := (m.poolC true [13, 59] [16] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6477 := (m.poolC false [23, 54] [12] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6479 := (m.poolC false [23, 54] [60] 0 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 57] [12] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6649 := (m.poolC false [43, 63] [12] 0 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6693 := (m.poolC false [54, 58] [12] 0 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6697 := (m.poolC false [54, 63] [12] 0 0 (by decide))
  have Z6699 := (m.poolC false [54, 63] [60] 0 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6709 := (m.poolC false [58, 63] [12] 0 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h16 h24 h60 h72 h80 h88 h100 h102 h103 h104 h120 h124
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u29 := Z1466
  have u93 := Z1467
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u112 := (R u104 (R u102 (R u72 Z2071 72) 102) 104)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s25194 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3774,Z7704,(R u1 Z3 1)⟩,⟨Z927,(R Z5035 u103 103),Z927,Z927⟩,⟨(R (R Z1653 u80 80) u88 88),(R Z5537 u112 112),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨Z2628,Z6448,Z2628,Z2628⟩⟩,⟨⟨(R Z167 u8 8),Z4134,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R Z1117 u24 24),(R Z5111 u120 120),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R Z2002 u40 40),(R Z5681 u103 103),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u113 Z2939 113),Z6680,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z482,(R (R Z4459 u60 60) u124 124),Z482,Z482⟩,⟨Z1355,(R Z5227 u103 103),Z1355,Z1355⟩,⟨Z2251,(R (R (R Z5787 u60 60) u100 100) u124 124),Z2251,Z2251⟩,⟨Z3264,Z6872,Z3264,Z3264⟩⟩,⟨⟨(R u16 Z582 16),(R Z4917 u120 120),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R u93 Z1484 93),Z5407,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2420 109),(R (R Z6054 u24 24) u88 88),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3543,Z7516,Z3543,Z3543⟩⟩⟩,⟨⟨⟨Z35,Z3843,Z7765,Z35⟩,⟨Z969,(R Z5052 u120 120),Z969,Z969⟩,⟨Z1736,(R Z5568 u120 120),Z1736,Z1736⟩,⟨(R u113 Z2708 113),(R (R Z6480 u24 24) u88 88),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z264,Z4186,Z264,Z264⟩,⟨(R Z1169 u24 24),Z5136,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z2161,(R (R (R Z5702 u60 60) u120 120) u124 124),Z2161,Z2161⟩,⟨Z2999,Z6770,Z2999,Z2999⟩⟩,⟨⟨Z503,(R (R Z4544 u60 60) u124 124),Z503,Z503⟩,⟨Z1384,(R (R Z5265 u60 60) u124 124),Z1384,Z1384⟩,⟨(R u45 Z2298 45),(R (R (R Z5835 u60 60) u103 103) u124 124),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R (R (R Z3315 u112 112) u120 120) u124 124),(R (R Z6980 u24 24) u88 88),(R (R (R Z3315 u112 112) u120 120) u124 124),(R (R (R Z3315 u112 112) u120 120) u124 124)⟩⟩,⟨⟨(R Z616 u80 80),(R Z4942 u100 100),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1500,(R Z5438 u112 112),Z1500,Z1500⟩,⟨(R u113 Z2512 113),Z6148,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3596,Z7582,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3880,Z7822,(R u65 Z67 65)⟩,⟨Z1003,(R (R Z5070 u60 60) u124 124),Z1003,Z1003⟩,⟨(R Z1817 u103 103),Z5592,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u102 Z2780 102),Z6534,(R u102 Z2780 102),(R u102 Z2780 102)⟩⟩,⟨⟨(R u102 Z292 102),(R Z4236 u112 112),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R u29 Z1255 29),(R (R Z5168 u103 103) u120 120),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2197,(R Z5730 u103 103),Z2197,Z2197⟩,⟨Z3105,(R (R Z6819 u24 24) u88 88),Z3105,Z3105⟩⟩,⟨⟨Z542,(R Z4646 u103 103),Z542,Z542⟩,⟨Z1414,(R Z5308 u120 120),Z1414,Z1414⟩,⟨(R u109 Z2320 109),(R Z5859 u120 120),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3352,Z7274,Z3352,Z3352⟩⟩,⟨⟨(R u16 Z729 16),(R Z4974 u112 112),(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R u93 Z1532 93),(R (R (R Z5470 u60 60) u100 100) u124 124),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u49 Z2532 49),Z6244,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3649,(R (R Z7647 u24 24) u88 88),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4083 u100 100),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1038 u88 88),Z5091,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u104 (R u102 Z1951 102) 104),(R (R (R Z5644 u60 60) u112 112) u124 124),(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨(R Z2839 u103 103),Z6592,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R u104 (R u72 Z386 72) 104),(R (R Z4304 u60 60) u124 124),(R u104 (R u72 Z386 72) 104),(R u104 (R u72 Z386 72) 104)⟩,⟨Z1322,(R Z5186 u112 112),Z1322,Z1322⟩,⟨Z2229,(R Z5746 u112 112),Z2229,Z2229⟩,⟨Z3208,Z6842,Z3208,Z3208⟩⟩,⟨⟨Z563,(R (R Z4722 u60 60) u124 124),Z563,Z563⟩,⟨Z1450,(R Z5353 u100 100),Z1450,Z1450⟩,⟨(R u109 Z2361 109),Z5968,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3495,Z7490,Z3495,Z3495⟩⟩,⟨⟨(R u16 Z796 16),(R Z5002 u100 100),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u29 Z1569 29),(R (R (R Z5503 u60 60) u120 120) u124 124),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 Z2587 49),(R (R Z6402 u24 24) u88 88),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3729,(R (R Z7673 u24 24) u88 88),Z3729,Z3729⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3797,Z7734,(R u65 Z20 65)⟩,⟨Z932,(R (R Z5039 u60 60) u124 124),Z932,Z932⟩,⟨(R (R Z1657 u80 80) u88 88),Z5541,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R Z2650 u60 60),(R (R Z6456 u24 24) u88 88),(R Z2650 u60 60),(R Z2650 u60 60)⟩⟩,⟨⟨(R u72 Z179 72),Z4148,(R u72 Z179 72),(R u72 Z179 72)⟩,⟨Z1128,Z5116,Z1128,Z1128⟩,⟨(R u109 Z2116 109),(R Z5685 u103 103),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R Z2970 u60 60),Z6697,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z488,(R Z4498 u120 120),Z488,Z488⟩,⟨Z1359,(R (R Z5232 u60 60) u124 124),Z1359,Z1359⟩,⟨Z2260,(R Z5822 u103 103),Z2260,Z2260⟩,⟨Z3272,Z6878,Z3272,Z3272⟩⟩,⟨⟨Z593,Z4922,Z593,Z593⟩,⟨(R u93 Z1488 93),(R (R (R Z5412 u60 60) u120 120) u124 124),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u16 Z2448 16),Z6068,(R u16 Z2448 16),(R u16 Z2448 16)⟩,⟨Z3569,Z7546,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3855,Z7778,(R u1 Z39 1)⟩,⟨Z983,Z5056,Z983,Z983⟩,⟨Z1765,(R Z5573 u120 120),Z1765,Z1765⟩,⟨(R u113 Z2720 113),(R (R Z6492 u24 24) u88 88),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u72 Z275 72),Z4194,(R u72 Z275 72),(R u72 Z275 72)⟩,⟨(R Z1173 u24 24),Z5142,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z2174,Z5707,Z2174,Z2174⟩,⟨Z3037,Z6799,Z3037,Z3037⟩⟩,⟨⟨Z507,(R (R Z4576 u100 100) u120 120),Z507,Z507⟩,⟨Z1394,(R Z5285 u103 103),Z1394,Z1394⟩,⟨(R u45 Z2305 45),(R (R Z5840 u60 60) u124 124),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3320,(R (R Z7108 u24 24) u88 88),Z3320,Z3320⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4955,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1504 29),Z5447,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u113 Z2516 113),(R (R Z6186 u24 24) u88 88),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3617,Z7612,Z3617,Z3617⟩⟩⟩,⟨⟨⟨Z87,Z3884,Z7832,Z87⟩,⟨Z1017,Z5074,Z1017,Z1017⟩,⟨Z1826,Z5601,Z1826,Z1826⟩,⟨Z2796,Z6546,Z2796,Z2796⟩⟩,⟨⟨Z319,(R (R Z4242 u60 60) u124 124),Z319,Z319⟩,⟨(R u29 Z1267 29),Z5172,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2209,(R Z5734 u120 120),Z2209,Z2209⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R Z6824 u24 24) u88 88),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z546,(R (R Z4663 u60 60) u124 124),Z546,Z546⟩,⟨Z1419,Z5312,Z1419,Z1419⟩,⟨(R u109 Z2324 109),(R (R (R (R Z5863 u60 60) u112 112) u120 120) u124 124),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3376,(R (R Z7320 u24 24) u88 88),Z3376,Z3376⟩⟩,⟨⟨(R Z773 u80 80),Z4980,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u93 Z1536 93),Z5488,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u113 Z2552 113),Z6252,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3684,(R (R Z7653 u24 24) u88 88),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4102 u112 112),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1042,Z5096,Z1042,Z1042⟩,⟨(R u104 (R u102 Z1962 102) 104),(R (R Z5650 u60 60) u124 124),(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,⟨(R Z2861 u40 40),Z6632,(R Z2861 u40 40),(R Z2861 u40 40)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4360 u60 60) u124 124),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1329,(R (R Z5190 u60 60) u124 124),Z1329,Z1329⟩,⟨Z2236,(R (R Z5750 u60 60) u124 124),Z2236,Z2236⟩,⟨Z3232,Z6849,Z3232,Z3232⟩⟩,⟨⟨Z567,(R (R Z4727 u60 60) u124 124),Z567,Z567⟩,⟨Z1460,(R Z5368 u112 112),Z1460,Z1460⟩,⟨(R u109 Z2365 109),Z5988,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3501,Z7500,Z3501,Z3501⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5007 u112 112),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1583 93),(R Z5516 u112 112),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2591 49),Z6410,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3737,(R (R Z7678 u24 24) u88 88),Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3818,Z7740,(R u65 Z25 65)⟩,⟨Z941,(R Z5043 u120 120),Z941,Z941⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5547 u100 100) u120 120),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2654 u60 60),(R (R Z6468 u24 24) u88 88),(R Z2654 u60 60),(R Z2654 u60 60)⟩⟩,⟨⟨(R u1 Z195 1),(R Z4172 u112 112),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1143 u88 88),(R Z5123 u120 120),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2136,(R Z5693 u112 112),Z2136,Z2136⟩,⟨Z2991,Z6709,Z2991,Z2991⟩⟩,⟨⟨Z495,Z4510,Z495,Z495⟩,⟨Z1369,(R Z5242 u112 112),Z1369,Z1369⟩,⟨Z2272,(R Z5826 u103 103),Z2272,Z2272⟩,⟨Z3279,(R (R Z6947 u24 24) u88 88),Z3279,Z3279⟩⟩,⟨⟨Z600,Z4926,Z600,Z600⟩,⟨(R u93 Z1492 93),Z5420,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u49 Z2496 49),Z6120,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3577,(R (R Z7569 u24 24) u88 88),Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3866,Z7784,(R u1 Z43 1)⟩,⟨Z988,Z5060,Z988,Z988⟩,⟨Z1788,(R (R Z5577 u112 112) u120 120),Z1788,Z1788⟩,⟨Z2747,Z6500,Z2747,Z2747⟩⟩,⟨⟨(R u72 Z284 72),Z4210,(R u72 Z284 72),(R u72 Z284 72)⟩,⟨Z1193,Z5146,Z1193,Z1193⟩,⟨Z2182,(R (R (R Z5714 u60 60) u100 100) u124 124),Z2182,Z2182⟩,⟨Z3044,Z6805,Z3044,Z3044⟩⟩,⟨⟨Z512,(R Z4584 u100 100),Z512,Z512⟩,⟨Z1406,(R Z5294 u120 120),Z1406,Z1406⟩,⟨(R u45 Z2312 45),(R Z5848 u120 120),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3328,Z7206,Z3328,Z3328⟩⟩,⟨⟨Z671,(R (R Z4963 u60 60) u124 124),Z671,Z671⟩,⟨(R u29 Z1508 29),(R Z5456 u103 103),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2521 113),Z6196,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3632,Z7629,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4052,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1024,Z5082,Z1024,Z1024⟩,⟨Z1833,Z5606,Z1833,Z1833⟩,⟨Z2810,Z6560,Z2810,Z2810⟩⟩,⟨⟨(R u72 Z328 72),Z4252,(R u72 Z328 72),(R u72 Z328 72)⟩,⟨(R u93 Z1292 93),Z5176,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2215,(R Z5738 u112 112),Z2215,Z2215⟩,⟨Z3169,(R (R Z6828 u24 24) u88 88),Z3169,Z3169⟩⟩,⟨⟨Z551,(R (R (R Z4700 u60 60) u112 112) u124 124),Z551,Z551⟩,⟨Z1427,(R Z5332 u103 103),Z1427,Z1427⟩,⟨Z2329,(R (R (R Z5867 u60 60) u112 112) u124 124),Z2329,Z2329⟩,⟨Z3427,(R (R Z7334 u24 24) u88 88),Z3427,Z3427⟩⟩,⟨⟨(R u16 Z780 16),Z4990,(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R u29 Z1555 29),Z5493,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2556 113),Z6276,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3708,(R (R Z7658 u24 24) u88 88),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4111 u60 60) u124 124),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u93 Z1077 93),Z5100,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u104 (R u102 Z1966 102) 104),Z5657,(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,⟨(R (R Z2866 u24 24) u40 40),Z6648,(R (R Z2866 u24 24) u40 40),(R (R Z2866 u24 24) u40 40)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4411 u60 60) u124 124),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1337,(R Z5203 u112 112),Z1337,Z1337⟩,⟨Z2240,(R (R Z5767 u100 100) u103 103),Z2240,Z2240⟩,⟨Z3237,Z6855,Z3237,Z3237⟩⟩,⟨⟨(R u16 Z571 16),Z4907,(R u16 Z571 16),(R u16 Z571 16)⟩,⟨(R u29 Z1468 29),(R Z5376 u100 100),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2385 45),Z6008,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3527,(R (R Z7505 u24 24) u88 88),Z3527,Z3527⟩⟩,⟨⟨Z894,Z5011,Z894,Z894⟩,⟨(R u93 Z1593 93),Z5526,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2605 113),Z6422,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3758,(R (R Z7684 u24 24) u88 88),Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3829,Z7755,(R u65 Z30 65)⟩,⟨Z960,(R (R (R Z5048 u60 60) u112 112) u124 124),Z960,Z960⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5561 u103 103) u112 112),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R (R Z2678 u100 100) u124 124),(R (R Z6476 u24 24) u88 88),(R (R Z2678 u100 100) u124 124),(R (R Z2678 u100 100) u124 124)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4178 u60 60) u124 124),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1147 u88 88),Z5131,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2156,Z5697,Z2156,Z2156⟩,⟨(R Z2995 u124 124),(R (R Z6752 u24 24) u88 88),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨Z499,(R Z4536 u112 112),Z499,Z499⟩,⟨Z1380,(R (R Z5255 u60 60) u124 124),Z1380,Z1380⟩,⟨(R (R Z2292 u100 100) u124 124),(R (R Z5830 u103 103) u112 112),(R (R Z2292 u100 100) u124 124),(R (R Z2292 u100 100) u124 124)⟩,⟨(R (R (R Z3311 u112 112) u120 120) u124 124),(R (R Z6972 u24 24) u88 88),(R (R (R Z3311 u112 112) u120 120) u124 124),(R (R (R Z3311 u112 112) u120 120) u124 124)⟩⟩,⟨⟨Z607,(R Z4933 u120 120),Z607,Z607⟩,⟨(R u93 Z1496 93),(R (R Z5428 u60 60) u124 124),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2508 113),Z6130,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3585,(R (R Z7574 u24 24) u88 88),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3875,Z7795,(R u65 Z63 65)⟩,⟨Z993,Z5066,Z993,Z993⟩,⟨(R (R Z1812 u100 100) u103 103),(R (R (R Z5581 u60 60) u120 120) u124 124),(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨(R u102 Z2770 102),Z6518,(R u102 Z2770 102),(R u102 Z2770 102)⟩⟩,⟨⟨(R u102 (R u72 Z288 72) 102),Z4227,(R u102 (R u72 Z288 72) 102),(R u102 (R u72 Z288 72) 102)⟩,⟨(R Z1198 u88 88),(R (R (R Z5154 u60 60) u100 100) u124 124),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2186,(R Z5726 u103 103),Z2186,Z2186⟩,⟨(R Z3048 u124 124),Z6811,(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨Z531,(R (R Z4634 u103 103) u120 120),Z531,Z531⟩,⟨Z1410,(R (R Z5300 u60 60) u124 124),Z1410,Z1410⟩,⟨(R u109 Z2316 109),(R (R (R Z5854 u60 60) u112 112) u124 124),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3337,(R (R Z7232 u24 24) u88 88),Z3337,Z3337⟩⟩,⟨⟨(R Z719 u80 80),Z4968,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1528 93),(R Z5460 u120 120),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2525 49),Z6212,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3641,(R (R Z7642 u24 24) u88 88),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4066,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1031,Z5087,Z1031,Z1031⟩,⟨(R u45 Z1885 45),(R (R (R Z5629 u60 60) u103 103) u124 124),(R u45 Z1885 45),(R u45 Z1885 45)⟩,⟨(R Z2835 u120 120),Z6574,(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨(R u72 Z334 72),(R Z4276 u100 100),(R u72 Z334 72),(R u72 Z334 72)⟩,⟨Z1310,Z5181,Z1310,Z1310⟩,⟨Z2222,Z5742,Z2222,Z2222⟩,⟨Z3183,Z6834,Z3183,Z3183⟩⟩,⟨⟨Z559,(R (R (R Z4711 u60 60) u120 120) u124 124),Z559,Z559⟩,⟨Z1442,(R Z5342 u100 100),Z1442,Z1442⟩,⟨(R u45 Z2335 45),(R Z5871 u120 120),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3460,Z7346,Z3460,Z3460⟩⟩,⟨⟨(R u16 Z787 16),(R Z4997 u112 112),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u29 Z1565 29),Z5498,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2576 49),(R (R Z6354 u24 24) u88 88),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3721,(R (R Z7669 u24 24) u88 88),Z3721,Z3721⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z4124,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1095,(R Z5107 u103 103),Z1095,Z1095⟩,⟨Z1990,Z5661,Z1990,Z1990⟩,⟨(R u113 Z2921 113),Z6658,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z471,(R Z4432 u100 100),Z471,Z471⟩,⟨Z1348,Z5215,Z1348,Z1348⟩,⟨Z2244,(R (R Z5782 u100 100) u112 112),Z2244,Z2244⟩,⟨Z3259,Z6866,Z3259,Z3259⟩⟩,⟨⟨Z575,(R Z4913 u103 103),Z575,Z575⟩,⟨(R u29 Z1474 29),(R Z5381 u100 100),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2395 45),Z6024,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3538,(R (R Z7509 u24 24) u88 88),Z3538,Z3538⟩⟩,⟨⟨Z921,(R (R Z5031 u103 103) u112 112),Z921,Z921⟩,⟨(R u16 Z1625 16),(R Z5532 u100 100),(R u16 Z1625 16),(R u16 Z1625 16)⟩,⟨(R u113 Z2615 113),Z6434,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3763,Z7692,Z3763,Z3763⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3793,Z7722,(R u1 Z5 1)⟩,⟨Z929,Z5036,Z929,Z929⟩,⟨(R Z1654 u88 88),(R Z5538 u120 120),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2644,(R (R Z6450 u24 24) u88 88),Z2644,Z2644⟩⟩,⟨⟨(R u72 Z172 72),Z4142,(R u72 Z172 72),(R u72 Z172 72)⟩,⟨(R Z1118 u24 24),(R (R Z5112 u60 60) u124 124),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z2003,(R (R Z5682 u103 103) u112 112),Z2003,Z2003⟩,⟨Z2946,Z6692,Z2946,Z2946⟩⟩,⟨⟨Z483,(R (R Z4460 u60 60) u124 124),Z483,Z483⟩,⟨Z1356,Z5228,Z1356,Z1356⟩,⟨Z2253,(R Z5817 u103 103),Z2253,Z2253⟩,⟨Z3266,Z6873,Z3266,Z3266⟩⟩,⟨⟨(R u16 Z583 16),(R (R Z4918 u60 60) u124 124),(R u16 Z583 16),(R u16 Z583 16)⟩,⟨(R u93 Z1485 93),(R (R (R Z5409 u60 60) u112 112) u124 124),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2421 109),(R (R Z6056 u24 24) u88 88),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3563,Z7521,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3849,Z7767,(R u1 Z36 1)⟩,⟨Z971,(R Z5053 u120 120),Z971,Z971⟩,⟨(R Z1737 u38 38),(R (R Z5569 u60 60) u124 124),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u113 Z2713 113),(R (R Z6484 u24 24) u88 88),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z4188,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨(R Z1170 u24 24),Z5137,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z2164,(R Z5703 u120 120),Z2164,Z2164⟩,⟨Z3011,Z6793,Z3011,Z3011⟩⟩,⟨⟨Z504,Z4547,Z504,Z504⟩,⟨Z1385,Z5266,Z1385,Z1385⟩,⟨(R u45 Z2299 45),(R (R (R Z5836 u60 60) u103 103) u124 124),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R (R (R Z3316 u112 112) u120 120) u124 124),(R (R Z6981 u24 24) u88 88),(R (R (R Z3316 u112 112) u120 120) u124 124),(R (R (R Z3316 u112 112) u120 120) u124 124)⟩⟩,⟨⟨(R Z617 u80 80),(R Z4947 u112 112),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u29 Z1501 29),(R (R Z5440 u60 60) u124 124),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2513 113),Z6172,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3613,Z7587,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3881,Z7828,(R u65 Z69 65)⟩,⟨Z1004,Z5071,Z1004,Z1004⟩,⟨Z1820,(R Z5593 u112 112),Z1820,Z1820⟩,⟨(R Z2782 u120 120),Z6536,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R u102 Z293 102),(R Z4238 u120 120),(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R u29 Z1260 29),(R (R (R Z5169 u60 60) u103 103) u124 124),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z2198,(R Z5731 u103 103),Z2198,Z2198⟩,⟨(R u45 (R u29 Z3115 29) 45),(R (R Z6820 u24 24) u88 88),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z543,(R Z4648 u103 103),Z543,Z543⟩,⟨Z1415,(R Z5309 u120 120),Z1415,Z1415⟩,⟨(R u109 Z2321 109),(R (R Z5860 u60 60) u124 124),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3355,Z7275,Z3355,Z3355⟩⟩,⟨⟨Z750,(R (R Z4976 u60 60) u124 124),Z750,Z750⟩,⟨(R u93 Z1533 93),(R Z5481 u103 103),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2549 113),(R (R Z6246 u24 24) u88 88),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3651,(R (R Z7649 u24 24) u88 88),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4084 u100 100),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1039,(R Z5092 u100 100),Z1039,Z1039⟩,⟨(R u104 (R u102 Z1953 102) 104),(R Z5645 u112 112),(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,⟨Z2841,Z6596,Z2841,Z2841⟩⟩,⟨⟨(R u104 (R u72 Z392 72) 104),(R Z4332 u100 100),(R u104 (R u72 Z392 72) 104),(R u104 (R u72 Z392 72) 104)⟩,⟨Z1323,(R (R (R Z5187 u60 60) u120 120) u124 124),Z1323,Z1323⟩,⟨Z2231,(R (R (R Z5747 u60 60) u120 120) u124 124),Z2231,Z2231⟩,⟨Z3209,Z6843,Z3209,Z3209⟩⟩,⟨⟨Z564,(R (R Z4723 u60 60) u124 124),Z564,Z564⟩,⟨Z1451,(R Z5355 u103 103),Z1451,Z1451⟩,⟨(R u109 Z2362 109),Z5980,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3496,Z7494,Z3496,Z3496⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5004 u103 103),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1580 93),(R (R Z5506 u60 60) u124 124),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2588 49),(R (R Z6404 u24 24) u88 88),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3730,(R (R Z7675 u24 24) u88 88),Z3730,Z3730⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3799,Z7735,(R u65 Z21 65)⟩,⟨Z933,Z5040,Z933,Z933⟩,⟨(R (R Z1658 u80 80) u88 88),(R (R Z5543 u100 100) u103 103),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨Z2651,(R (R Z6458 u24 24) u88 88),Z2651,Z2651⟩⟩,⟨⟨Z181,(R Z4160 u103 103),Z181,Z181⟩,⟨Z1139,(R Z5119 u103 103),Z1139,Z1139⟩,⟨(R u109 Z2122 109),(R Z5689 u120 120),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2978,Z6699,Z2978,Z2978⟩⟩,⟨⟨Z489,(R (R Z4502 u60 60) u124 124),Z489,Z489⟩,⟨Z1360,Z5234,Z1360,Z1360⟩,⟨(R Z2265 u60 60),(R (R Z5823 u103 103) u112 112),(R Z2265 u60 60),(R Z2265 u60 60)⟩,⟨Z3273,Z6880,Z3273,Z3273⟩⟩,⟨⟨Z594,Z4923,Z594,Z594⟩,⟨(R u93 Z1489 93),(R (R Z5415 u60 60) u124 124),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u16 Z2454 16),Z6078,(R u16 Z2454 16),(R u16 Z2454 16)⟩,⟨Z3572,Z7562,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3856,Z7781,(R u1 Z40 1)⟩,⟨Z984,Z5057,Z984,Z984⟩,⟨Z1770,(R (R Z5574 u60 60) u124 124),Z1770,Z1770⟩,⟨Z2731,Z6494,Z2731,Z2731⟩⟩,⟨⟨(R u72 Z276 72),Z4196,(R u72 Z276 72),(R u72 Z276 72)⟩,⟨Z1174,(R Z5143 u112 112),Z1174,Z1174⟩,⟨Z2176,(R Z5710 u100 100),Z2176,Z2176⟩,⟨Z3038,Z6800,Z3038,Z3038⟩⟩,⟨⟨Z508,(R (R (R Z4577 u60 60) u100 100) u124 124),Z508,Z508⟩,⟨Z1395,(R Z5286 u103 103),Z1395,Z1395⟩,⟨(R u45 Z2306 45),Z5841,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3323,(R (R Z7114 u24 24) u88 88),Z3323,Z3323⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4959,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1505 29),Z5448,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2517 113),(R (R Z6188 u24 24) u88 88),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3618,Z7622,Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z88,Z3885,Z7842,Z88⟩,⟨Z1018,Z5076,Z1018,Z1018⟩,⟨Z1827,(R Z5603 u112 112),Z1827,Z1827⟩,⟨Z2797,Z6548,Z2797,Z2797⟩⟩,⟨⟨Z320,(R (R Z4243 u60 60) u124 124),Z320,Z320⟩,⟨(R u93 Z1281 93),(R Z5173 u112 112),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2210,(R (R Z5735 u60 60) u124 124),Z2210,Z2210⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z6825 u24 24) u88 88),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z547,(R (R Z4683 u60 60) u124 124),Z547,Z547⟩,⟨Z1421,(R Z5317 u100 100),Z1421,Z1421⟩,⟨(R u109 Z2325 109),(R (R Z5864 u112 112) u120 120),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3384,Z7323,Z3384,Z3384⟩⟩,⟨⟨(R Z774 u80 80),Z4985,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1552,(R Z5489 u112 112),Z1552,Z1552⟩,⟨(R u113 Z2553 113),Z6256,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3686,(R (R Z7654 u24 24) u88 88),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4104 u112 112),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u29 Z1044 29),(R Z5097 u112 112),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u104 (R u102 Z1963 102) 104),(R (R Z5651 u60 60) u124 124),(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨(R Z2862 u24 24),Z6636,(R Z2862 u24 24),(R Z2862 u24 24)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4402 u112 112),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1330,(R (R Z5191 u60 60) u124 124),Z1330,Z1330⟩,⟨Z2237,(R (R Z5751 u60 60) u124 124),Z2237,Z2237⟩,⟨Z3233,Z6850,Z3233,Z3233⟩⟩,⟨⟨Z568,(R (R Z4728 u60 60) u124 124),Z568,Z568⟩,⟨(R Z1463 u124 124),(R (R Z5370 u60 60) u124 124),(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨Z2382,Z5992,Z2382,Z2382⟩,⟨Z3503,(R (R Z7501 u24 24) u88 88),Z3503,Z3503⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5008 u120 120),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1590 93),(R (R Z5518 u60 60) u124 124),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2602 113),Z6412,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3738,(R (R Z7680 u24 24) u88 88),Z3738,Z3738⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3823,Z7748,(R u65 Z26 65)⟩,⟨Z943,(R (R Z5044 u60 60) u124 124),Z943,Z943⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R (R Z5548 u60 60) u100 100) u124 124),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R (R (R Z2675 u100 100) u120 120) u124 124),(R (R Z6470 u24 24) u88 88),(R (R (R Z2675 u100 100) u120 120) u124 124),(R (R (R Z2675 u100 100) u120 120) u124 124)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4174 u120 120),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1144 u88 88),(R (R Z5124 u60 60) u124 124),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2150,(R Z5694 u120 120),Z2150,Z2150⟩,⟨Z2992,Z6712,Z2992,Z2992⟩⟩,⟨⟨Z496,(R Z4514 u100 100),Z496,Z496⟩,⟨Z1370,(R Z5243 u120 120),Z1370,Z1370⟩,⟨(R (R (R Z2289 u100 100) u112 112) u124 124),(R Z5827 u103 103),(R (R (R Z2289 u100 100) u112 112) u124 124),(R (R (R Z2289 u100 100) u112 112) u124 124)⟩,⟨Z3280,Z6950,Z3280,Z3280⟩⟩,⟨⟨Z601,(R Z4929 u103 103),Z601,Z601⟩,⟨(R u93 Z1493 93),(R Z5421 u100 100),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u49 Z2505 49),(R (R Z6122 u24 24) u88 88),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3578,(R (R Z7571 u24 24) u88 88),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3868,Z7788,(R u1 Z44 1)⟩,⟨Z989,Z5061,Z989,Z989⟩,⟨Z1789,(R (R (R Z5578 u60 60) u112 112) u124 124),Z1789,Z1789⟩,⟨Z2749,Z6508,Z2749,Z2749⟩⟩,⟨⟨(R u72 Z285 72),Z4211,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨(R Z1195 u88 88),Z5147,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2183,(R Z5715 u100 100),Z2183,Z2183⟩,⟨Z3045,(R (R Z6806 u24 24) u88 88),Z3045,Z3045⟩⟩,⟨⟨Z518,(R Z4588 u100 100),Z518,Z518⟩,⟨Z1407,(R (R Z5295 u60 60) u124 124),Z1407,Z1407⟩,⟨(R u109 Z2313 109),(R Z5849 u120 120),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3331,(R (R Z7215 u24 24) u88 88),Z3331,Z3331⟩⟩,⟨⟨(R u16 Z682 16),Z4964,(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u29 Z1509 29),Z5457,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨Z2522,Z6198,Z2522,Z2522⟩,⟨Z3633,(R (R Z7637 u24 24) u88 88),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4054,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1025,(R Z5083 u112 112),Z1025,Z1025⟩,⟨Z1834,(R (R (R Z5614 u60 60) u100 100) u124 124),Z1834,Z1834⟩,⟨Z2828,Z6564,Z2828,Z2828⟩⟩,⟨⟨(R u72 Z329 72),Z4254,(R u72 Z329 72),(R u72 Z329 72)⟩,⟨Z1304,Z5177,Z1304,Z1304⟩,⟨Z2217,(R Z5739 u120 120),Z2217,Z2217⟩,⟨Z3180,Z6829,Z3180,Z3180⟩⟩,⟨⟨Z555,(R Z4703 u112 112),Z555,Z555⟩,⟨(R Z1437 u60 60),(R Z5335 u112 112),(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨(R u45 Z2330 45),(R Z5868 u112 112),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3430,(R (R Z7336 u24 24) u88 88),Z3430,Z3430⟩⟩,⟨⟨(R u16 Z781 16),Z4991,(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R u29 Z1556 29),(R Z5495 u120 120),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2557 113),Z6280,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3710,(R (R Z7659 u24 24) u88 88),Z3710,Z3710⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4112 u60 60) u124 124),Z141,Z141⟩,⟨(R u93 Z1082 93),Z5101,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u102 Z1969 102),(R Z5658 u112 112),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨Z2893,Z6649,Z2893,Z2893⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4412 u60 60) u124 124),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1342,(R (R Z5205 u60 60) u124 124),Z1342,Z1342⟩,⟨Z2241,(R (R (R Z5771 u60 60) u100 100) u124 124),Z2241,Z2241⟩,⟨Z3242,Z6863,Z3242,Z3242⟩⟩,⟨⟨(R u16 Z572 16),Z4908,(R u16 Z572 16),(R u16 Z572 16)⟩,⟨(R u29 Z1469 29),(R (R Z5377 u100 100) u112 112),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2386 45),Z6012,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3528,(R (R Z7506 u24 24) u88 88),Z3528,Z3528⟩⟩,⟨⟨Z906,(R (R (R Z5018 u60 60) u100 100) u124 124),Z906,Z906⟩,⟨(R u93 Z1594 93),(R Z5527 u112 112),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2612 113),Z6424,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3759,(R (R Z7686 u24 24) u88 88),Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3830,Z7756,(R u65 Z31 65)⟩,⟨Z962,(R Z5049 u112 112),Z962,Z962⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R (R Z5563 u60 60) u103 103) u124 124),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R (R (R Z2679 u100 100) u120 120) u124 124),(R (R Z6477 u24 24) u88 88),(R (R (R Z2679 u100 100) u120 120) u124 124),(R (R (R Z2679 u100 100) u120 120) u124 124)⟩⟩,⟨⟨Z244,(R (R Z4179 u60 60) u124 124),Z244,Z244⟩,⟨Z1148,Z5132,Z1148,Z1148⟩,⟨Z2157,(R (R (R Z5699 u60 60) u112 112) u124 124),Z2157,Z2157⟩,⟨(R Z2996 u124 124),Z6760,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z500,(R Z4538 u120 120),Z500,Z500⟩,⟨Z1381,(R Z5260 u103 103),Z1381,Z1381⟩,⟨(R (R (R Z2293 u100 100) u112 112) u124 124),(R (R Z5831 u103 103) u112 112),(R (R (R Z2293 u100 100) u112 112) u124 124),(R (R (R Z2293 u100 100) u112 112) u124 124)⟩,⟨(R (R Z3312 u120 120) u124 124),(R (R Z6973 u24 24) u88 88),(R (R Z3312 u120 120) u124 124),(R (R Z3312 u120 120) u124 124)⟩⟩,⟨⟨Z611,(R (R Z4934 u60 60) u124 124),Z611,Z611⟩,⟨(R u93 Z1497 93),Z5432,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2509 113),Z6134,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3589,(R (R Z7575 u24 24) u88 88),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3876,Z7818,(R u65 Z64 65)⟩,⟨Z997,Z5067,Z997,Z997⟩,⟨(R (R Z1813 u100 100) u103 103),(R (R Z5584 u60 60) u124 124),(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R u102 Z2777 102),Z6524,(R u102 Z2777 102),(R u102 Z2777 102)⟩⟩,⟨⟨(R u102 (R u72 Z289 72) 102),Z4231,(R u102 (R u72 Z289 72) 102),(R u102 (R u72 Z289 72) 102)⟩,⟨(R Z1199 u88 88),(R Z5165 u103 103),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2187,(R (R Z5727 u103 103) u112 112),Z2187,Z2187⟩,⟨(R Z3049 u124 124),Z6812,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z536,(R (R (R Z4638 u60 60) u103 103) u124 124),Z536,Z536⟩,⟨Z1411,(R (R (R Z5304 u60 60) u112 112) u124 124),Z1411,Z1411⟩,⟨(R u109 Z2317 109),(R Z5856 u112 112),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3339,(R (R Z7233 u24 24) u88 88),Z3339,Z3339⟩⟩,⟨⟨(R Z720 u80 80),(R Z4971 u103 103),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1529 93),(R (R Z5461 u60 60) u124 124),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u49 Z2529 49),Z6224,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3642,(R (R Z7643 u24 24) u88 88),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4067,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1035,Z5088,Z1035,Z1035⟩,⟨(R u45 Z1886 45),(R Z5630 u103 103),(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨(R (R Z2836 u103 103) u120 120),Z6576,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨(R Z352 u103 103),(R Z4294 u112 112),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1311,Z5182,Z1311,Z1311⟩,⟨Z2223,(R (R Z5743 u112 112) u120 120),Z2223,Z2223⟩,⟨Z3195,Z6838,Z3195,Z3195⟩⟩,⟨⟨Z560,(R (R (R Z4712 u60 60) u120 120) u124 124),Z560,Z560⟩,⟨Z1444,(R Z5344 u103 103),Z1444,Z1444⟩,⟨(R u45 Z2336 45),(R (R Z5872 u60 60) u124 124),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3465,Z7365,Z3465,Z3465⟩⟩,⟨⟨(R u16 Z789 16),(R (R Z4999 u60 60) u124 124),(R u16 Z789 16),(R u16 Z789 16)⟩,⟨(R u29 Z1566 29),(R (R (R Z5500 u60 60) u112 112) u124 124),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2577 49),(R (R Z6356 u24 24) u88 88),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3722,(R (R Z7670 u24 24) u88 88),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z4126,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1105,Z5108,Z1105,Z1105⟩,⟨Z1996,Z5662,Z1996,Z1996⟩,⟨(R u113 Z2928 113),Z6660,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z472,Z4447,Z472,Z472⟩,⟨Z1351,(R Z5217 u112 112),Z1351,Z1351⟩,⟨Z2246,(R (R (R (R Z5783 u60 60) u100 100) u120 120) u124 124),Z2246,Z2246⟩,⟨Z3260,Z6868,Z3260,Z3260⟩⟩,⟨⟨(R u16 Z576 16),Z4914,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u29 Z1475 29),(R (R Z5392 u103 103) u112 112),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2396 45),Z6028,(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨Z3539,(R (R Z7510 u24 24) u88 88),Z3539,Z3539⟩⟩,⟨⟨Z923,(R (R Z5032 u103 103) u120 120),Z923,Z923⟩,⟨(R Z1628 u24 24),(R Z5534 u103 103),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2616 113),Z6436,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3765,Z7696,Z3765,Z3765⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3794,Z7726,(R u1 Z18 1)⟩,⟨Z930,(R Z5037 u112 112),Z930,Z930⟩,⟨(R Z1655 u80 80),(R (R Z5539 u60 60) u124 124),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2647,(R (R Z6452 u24 24) u88 88),Z2647,Z2647⟩⟩,⟨⟨Z175,Z4144,Z175,Z175⟩,⟨(R Z1121 u24 24),Z5113,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R u45 Z2084 45),(R (R Z5683 u103 103) u120 120),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2953,Z6693,Z2953,Z2953⟩⟩,⟨⟨Z485,Z4467,Z485,Z485⟩,⟨Z1357,Z5229,Z1357,Z1357⟩,⟨Z2255,(R (R Z5819 u103 103) u120 120),Z2255,Z2255⟩,⟨Z3267,Z6875,Z3267,Z3267⟩⟩,⟨⟨(R u16 Z584 16),Z4919,(R u16 Z584 16),(R u16 Z584 16)⟩,⟨(R u93 Z1486 93),(R Z5410 u112 112),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2424 109),Z6062,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3564,Z7526,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3852,Z7776,(R u1 Z37 1)⟩,⟨Z972,(R (R Z5054 u60 60) u124 124),Z972,Z972⟩,⟨(R u102 Z1756 102),Z5570,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u113 Z2714 113),(R (R Z6486 u24 24) u88 88),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z4190,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨(R Z1171 u24 24),(R Z5140 u103 103),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z2165,(R (R Z5705 u60 60) u124 124),Z2165,Z2165⟩,⟨Z3018,(R (R Z6794 u24 24) u88 88),Z3018,Z3018⟩⟩,⟨⟨Z505,(R (R Z4560 u100 100) u103 103),Z505,Z505⟩,⟨Z1388,Z5267,Z1388,Z1388⟩,⟨(R u45 Z2301 45),(R Z5837 u103 103),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3318,Z7021,Z3318,Z3318⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z4949 u60 60) u124 124),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1502 29),Z5443,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2514 113),Z6182,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3614,Z7598,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3882,Z7829,(R u65 Z70 65)⟩,⟨Z1005,Z5072,Z1005,Z1005⟩,⟨Z1821,Z5597,Z1821,Z1821⟩,⟨Z2787,Z6542,Z2787,Z2787⟩⟩,⟨⟨Z300,(R Z4240 u120 120),Z300,Z300⟩,⟨(R u29 Z1261 29),(R Z5170 u103 103),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2199,Z5732,Z2199,Z2199⟩,⟨(R u45 (R u29 Z3121 29) 45),(R (R Z6822 u24 24) u88 88),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z544,(R Z4655 u112 112),Z544,Z544⟩,⟨Z1416,(R (R Z5310 u60 60) u124 124),Z1416,Z1416⟩,⟨(R u109 Z2322 109),(R (R Z5861 u60 60) u124 124),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3357,Z7277,Z3357,Z3357⟩⟩,⟨⟨(R Z771 u80 80),Z4977,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1534 93),(R (R Z5483 u103 103) u112 112),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2550 113),(R (R Z6248 u24 24) u88 88),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3680,(R (R Z7650 u24 24) u88 88),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4091 u103 103),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1040 u88 88),(R Z5094 u103 103),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R u104 (R u102 Z1954 102) 104),(R Z5646 u112 112),(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨Z2845,Z6600,Z2845,Z2845⟩⟩,⟨⟨(R (R (R u72 Z400 72) u80 80) u88 88),(R Z4338 u103 103),(R (R (R u72 Z400 72) u80 80) u88 88),(R (R (R u72 Z400 72) u80 80) u88 88)⟩,⟨Z1327,(R Z5188 u120 120),Z1327,Z1327⟩,⟨Z2232,(R Z5748 u120 120),Z2232,Z2232⟩,⟨Z3211,Z6844,Z3211,Z3211⟩⟩,⟨⟨Z565,(R (R Z4724 u60 60) u124 124),Z565,Z565⟩,⟨Z1453,(R Z5358 u112 112),Z1453,Z1453⟩,⟨(R u109 (R u102 Z2363 102) 109),(R (R Z5982 u24 24) u88 88),(R u109 (R u102 Z2363 102) 109),(R u109 (R u102 Z2363 102) 109)⟩,⟨Z3498,Z7495,Z3498,Z3498⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5005,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1581 93),(R (R Z5507 u60 60) u124 124),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2589 49),Z6406,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3733,(R (R Z7676 u24 24) u88 88),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3811,Z7736,(R u65 Z22 65)⟩,⟨Z934,Z5041,Z934,Z934⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5544 u100 100),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2652 u60 60),(R (R Z6460 u24 24) u88 88),(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨(R u72 Z184 72),Z4164,(R u72 Z184 72),(R u72 Z184 72)⟩,⟨Z1140,Z5121,Z1140,Z1140⟩,⟨(R u109 Z2128 109),(R (R Z5690 u60 60) u124 124),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2989,Z6704,Z2989,Z2989⟩⟩,⟨⟨Z491,(R (R Z4503 u60 60) u124 124),Z491,Z491⟩,⟨Z1362,Z5236,Z1362,Z1362⟩,⟨(R Z2266 u60 60),(R (R Z5824 u103 103) u120 120),(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨Z3274,Z6882,Z3274,Z3274⟩⟩,⟨⟨Z595,Z4924,Z595,Z595⟩,⟨(R u93 Z1490 93),(R (R Z5416 u60 60) u124 124),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R Z2456 u40 40),Z6080,(R Z2456 u40 40),(R Z2456 u40 40)⟩,⟨Z3574,(R (R Z7567 u24 24) u88 88),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3857,Z7782,(R u1 Z41 1)⟩,⟨Z985,Z5058,Z985,Z985⟩,⟨Z1782,Z5575,Z1782,Z1782⟩,⟨Z2734,Z6496,Z2734,Z2734⟩⟩,⟨⟨(R u102 (R u72 Z277 72) 102),Z4203,(R u102 (R u72 Z277 72) 102),(R u102 (R u72 Z277 72) 102)⟩,⟨Z1187,(R Z5144 u120 120),Z1187,Z1187⟩,⟨Z2177,(R Z5711 u100 100),Z2177,Z2177⟩,⟨Z3042,Z6801,Z3042,Z3042⟩⟩,⟨⟨Z509,(R (R (R Z4579 u60 60) u100 100) u124 124),Z509,Z509⟩,⟨Z1396,(R (R (R Z5289 u60 60) u103 103) u124 124),Z1396,Z1396⟩,⟨(R u45 Z2309 45),(R (R (R Z5844 u60 60) u112 112) u124 124),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3325,Z7157,Z3325,Z3325⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4960,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1506 29),(R (R Z5451 u60 60) u124 124),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u113 Z2518 113),Z6192,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3619,Z7626,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3886,Z7845,(R u1 Z89 1)⟩,⟨Z1019,Z5077,Z1019,Z1019⟩,⟨Z1828,(R Z5604 u120 120),Z1828,Z1828⟩,⟨Z2801,Z6556,Z2801,Z2801⟩⟩,⟨⟨(R Z321 u8 8),(R (R Z4244 u60 60) u124 124),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u93 Z1286 93),(R Z5174 u120 120),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2211,Z5736,Z2211,Z2211⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z6826 u24 24) u88 88),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z548,(R (R (R Z4698 u60 60) u112 112) u124 124),Z548,Z548⟩,⟨Z1424,(R Z5322 u112 112),Z1424,Z1424⟩,⟨(R u109 Z2326 109),(R (R Z5865 u112 112) u120 120),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3385,(R (R Z7332 u24 24) u88 88),Z3385,Z3385⟩⟩,⟨⟨Z776,(R Z4986 u112 112),Z776,Z776⟩,⟨Z1553,(R Z5490 u120 120),Z1553,Z1553⟩,⟨(R u113 Z2554 113),Z6260,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3688,(R (R Z7655 u24 24) u88 88),Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4106 u120 120),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u93 Z1070 93),(R Z5098 u120 120),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u104 (R u102 Z1964 102) 104),(R Z5653 u100 100),(R u104 (R u102 Z1964 102) 104),(R u104 (R u102 Z1964 102) 104)⟩,⟨(R (R Z2864 u24 24) u40 40),Z6640,(R (R Z2864 u24 24) u40 40),(R (R Z2864 u24 24) u40 40)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4406 u120 120),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1332,Z5192,Z1332,Z1332⟩,⟨Z2238,Z5752,Z2238,Z2238⟩,⟨Z3234,Z6851,Z3234,Z3234⟩⟩,⟨⟨Z569,Z4904,Z569,Z569⟩,⟨(R Z1464 u124 124),Z5371,(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R u45 Z2383 45),Z5996,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3505,(R (R Z7502 u24 24) u88 88),Z3505,Z3505⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5009 u60 60) u124 124),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1591 93),Z5521,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2603 113),Z6414,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3739,(R (R Z7681 u24 24) u88 88),Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3826,Z7749,(R u65 Z27 65)⟩,⟨Z953,Z5045,Z953,Z953⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5550 u100 100),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R (R Z2676 u120 120) u124 124),(R (R Z6472 u24 24) u88 88),(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4176 u120 120),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1145 u88 88),Z5127,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2151,(R (R Z5695 u60 60) u124 124),Z2151,Z2151⟩,⟨(R Z2993 u124 124),(R (R Z6719 u24 24) u88 88),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨Z497,Z4527,Z497,Z497⟩,⟨Z1374,(R (R Z5244 u60 60) u124 124),Z1374,Z1374⟩,⟨(R (R Z2290 u100 100) u112 112),(R (R (R Z5828 u103 103) u112 112) u120 120),(R (R Z2290 u100 100) u112 112),(R (R Z2290 u100 100) u112 112)⟩,⟨Z3284,(R (R Z6959 u24 24) u88 88),Z3284,Z3284⟩⟩,⟨⟨Z605,Z4931,Z605,Z605⟩,⟨(R u93 Z1494 93),Z5424,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2506 113),(R (R Z6124 u24 24) u88 88),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3579,(R (R Z7572 u24 24) u88 88),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3873,Z7790,(R u1 Z45 1)⟩,⟨Z991,Z5062,Z991,Z991⟩,⟨Z1791,(R Z5579 u112 112),Z1791,Z1791⟩,⟨(R Z2757 u38 38),Z6510,(R Z2757 u38 38),(R Z2757 u38 38)⟩⟩,⟨⟨(R u102 (R u72 Z286 72) 102),Z4212,(R u102 (R u72 Z286 72) 102),(R u102 (R u72 Z286 72) 102)⟩,⟨(R Z1196 u88 88),(R Z5151 u100 100),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2184,(R Z5716 u100 100),Z2184,Z2184⟩,⟨(R Z3046 u124 124),Z6807,(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨Z519,(R (R Z4630 u103 103) u112 112),Z519,Z519⟩,⟨Z1408,Z5296,Z1408,Z1408⟩,⟨(R u109 Z2314 109),(R (R Z5851 u60 60) u124 124),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3333,(R (R Z7227 u24 24) u88 88),Z3333,Z3333⟩⟩,⟨⟨Z696,Z4965,Z696,Z696⟩,⟨(R u29 Z1510 29),Z5458,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u49 Z2523 49),Z6200,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3637,(R (R Z7638 u24 24) u88 88),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4055,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1029,(R Z5084 u120 120),Z1029,Z1029⟩,⟨Z1838,(R (R Z5627 u103 103) u112 112),Z1838,Z1838⟩,⟨Z2831,Z6565,Z2831,Z2831⟩⟩,⟨⟨(R u72 Z331 72),Z4258,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨Z1307,(R Z5178 u112 112),Z1307,Z1307⟩,⟨Z2219,(R (R Z5740 u60 60) u124 124),Z2219,Z2219⟩,⟨Z3181,Z6830,Z3181,Z3181⟩⟩,⟨⟨Z556,(R Z4706 u112 112),Z556,Z556⟩,⟨Z1440,(R (R Z5337 u60 60) u124 124),Z1440,Z1440⟩,⟨(R u45 Z2332 45),(R (R (R Z5869 u60 60) u120 120) u124 124),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3452,(R (R Z7338 u24 24) u88 88),Z3452,Z3452⟩⟩,⟨⟨(R u16 Z783 16),(R Z4994 u103 103),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u29 Z1557 29),(R (R Z5496 u60 60) u124 124),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2558 113),Z6284,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3716,(R (R Z7667 u24 24) u88 88),Z3716,Z3716⟩⟩⟩,⟨⟨⟨Z161,Z4118,Z161,Z161⟩,⟨(R u93 Z1083 93),Z5103,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u102 Z1975 102),(R Z5659 u120 120),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u49 Z2895 49),Z6651,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z455,Z4418,Z455,Z455⟩,⟨Z1344,Z5207,Z1344,Z1344⟩,⟨Z2242,(R (R (R Z5776 u60 60) u100 100) u124 124),Z2242,Z2242⟩,⟨Z3245,Z6864,Z3245,Z3245⟩⟩,⟨⟨Z573,Z4909,Z573,Z573⟩,⟨(R u29 Z1470 29),(R (R (R Z5379 u60 60) u100 100) u124 124),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2393 45),Z6016,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3531,(R (R Z7507 u24 24) u88 88),Z3531,Z3531⟩⟩,⟨⟨Z907,(R Z5029 u103 103),Z907,Z907⟩,⟨(R u93 Z1595 93),(R (R Z5529 u60 60) u124 124),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2613 113),Z6428,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3761,Z7688,Z3761,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3831,Z7760,(R u65 Z32 65)⟩,⟨Z967,(R Z5050 u112 112),Z967,Z967⟩,⟨Z1712,Z5566,Z1712,Z1712⟩,⟨(R (R (R Z2680 u100 100) u120 120) u124 124),(R (R Z6478 u24 24) u88 88),(R (R (R Z2680 u100 100) u120 120) u124 124),(R (R (R Z2680 u100 100) u120 120) u124 124)⟩⟩,⟨⟨Z247,(R (R Z4180 u60 60) u124 124),Z247,Z247⟩,⟨Z1160,(R Z5133 u112 112),Z1160,Z1160⟩,⟨Z2158,(R Z5700 u112 112),Z2158,Z2158⟩,⟨Z2997,Z6766,Z2997,Z2997⟩⟩,⟨⟨Z501,(R (R Z4542 u60 60) u124 124),Z501,Z501⟩,⟨Z1382,Z5261,Z1382,Z1382⟩,⟨(R (R (R Z2294 u100 100) u112 112) u124 124),(R (R (R (R Z5832 u60 60) u103 103) u120 120) u124 124),(R (R (R Z2294 u100 100) u112 112) u124 124),(R (R (R Z2294 u100 100) u112 112) u124 124)⟩,⟨(R (R Z3313 u112 112) u124 124),(R (R Z6976 u24 24) u88 88),(R (R Z3313 u112 112) u124 124),(R (R Z3313 u112 112) u124 124)⟩⟩,⟨⟨(R Z612 u80 80),Z4935,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 Z1498 93),(R Z5435 u103 103),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u113 Z2510 113),Z6136,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3591,(R (R Z7576 u24 24) u88 88),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3877,Z7819,(R u65 Z65 65)⟩,⟨Z998,(R Z5068 u112 112),Z998,Z998⟩,⟨(R (R Z1814 u100 100) u103 103),(R (R Z5585 u60 60) u124 124),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨Z2778,Z6528,Z2778,Z2778⟩⟩,⟨⟨Z290,(R Z4234 u112 112),Z290,Z290⟩,⟨Z1200,(R Z5166 u103 103),Z1200,Z1200⟩,⟨Z2188,(R (R Z5728 u103 103) u120 120),Z2188,Z2188⟩,⟨(R Z3050 u124 124),Z6817,(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨Z539,(R (R (R Z4639 u60 60) u103 103) u124 124),Z539,Z539⟩,⟨Z1412,(R Z5305 u112 112),Z1412,Z1412⟩,⟨(R u109 Z2318 109),(R (R (R Z5857 u60 60) u120 120) u124 124),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3341,(R (R Z7237 u24 24) u88 88),Z3341,Z3341⟩⟩,⟨⟨(R Z721 u80 80),Z4972,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 Z1530 93),Z5462,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u49 Z2530 49),Z6228,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3644,(R (R Z7645 u24 24) u88 88),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4078,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1036 u88 88),Z5089,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u109 (R u102 Z1905 102) 109),(R Z5633 u112 112),(R u109 (R u102 Z1905 102) 109),(R u109 (R u102 Z1905 102) 109)⟩,⟨(R (R Z2837 u103 103) u120 120),Z6578,(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩⟩,⟨⟨(R u72 Z380 72),(R Z4298 u120 120),(R u72 Z380 72),(R u72 Z380 72)⟩,⟨Z1316,(R (R (R Z5184 u60 60) u112 112) u124 124),Z1316,Z1316⟩,⟨Z2224,(R (R (R Z5744 u60 60) u112 112) u124 124),Z2224,Z2224⟩,⟨Z3206,Z6839,Z3206,Z3206⟩⟩,⟨⟨Z561,(R Z4716 u120 120),Z561,Z561⟩,⟨Z1445,Z5345,Z1445,Z1445⟩,⟨(R u45 Z2339 45),Z5960,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3488,Z7378,Z3488,Z3488⟩⟩,⟨⟨(R u16 Z790 16),Z5000,(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R u29 Z1567 29),(R Z5501 u112 112),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2578 49),Z6362,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3725,(R (R Z7671 u24 24) u88 88),Z3725,Z3725⟩⟩⟩,⟨⟨⟨Z165,Z4128,Z165,Z165⟩,⟨Z1114,Z5109,Z1114,Z1114⟩,⟨(R Z1998 u40 40),(R (R (R Z5669 u60 60) u100 100) u124 124),(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u113 Z2933 113),Z6664,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z475,(R Z4451 u112 112),Z475,Z475⟩,⟨Z1353,(R (R Z5219 u60 60) u124 124),Z1353,Z1353⟩,⟨Z2247,(R (R Z5785 u100 100) u120 120),Z2247,Z2247⟩,⟨Z3261,Z6869,Z3261,Z3261⟩⟩,⟨⟨(R u16 Z578 16),Z4915,(R u16 Z578 16),(R u16 Z578 16)⟩,⟨(R u29 Z1477 29),(R (R Z5400 u60 60) u124 124),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2397 45),Z6036,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3540,(R (R Z7511 u24 24) u88 88),Z3540,Z3540⟩⟩,⟨⟨Z924,(R (R (R Z5033 u60 60) u103 103) u124 124),Z924,Z924⟩,⟨Z1639,Z5535,Z1639,Z1639⟩,⟨(R u113 Z2617 113),Z6440,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3767,Z7699,Z3767,Z3767⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3795,Z7729,(R u65 Z19 65)⟩,⟨Z931,(R Z5038 u120 120),Z931,Z931⟩,⟨(R (R Z1656 u80 80) u88 88),Z5540,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R Z2649 u60 60),(R (R Z6454 u24 24) u88 88),(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨(R u72 Z178 72),Z4146,(R u72 Z178 72),(R u72 Z178 72)⟩,⟨Z1127,Z5114,Z1127,Z1127⟩,⟨(R u109 Z2110 109),(R (R (R Z5684 u60 60) u103 103) u124 124),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2965,Z6696,Z2965,Z2965⟩⟩,⟨⟨Z486,(R Z4476 u100 100),Z486,Z486⟩,⟨Z1358,(R Z5230 u112 112),Z1358,Z1358⟩,⟨Z2257,(R Z5821 u103 103),Z2257,Z2257⟩,⟨Z3268,Z6877,Z3268,Z3268⟩⟩,⟨⟨Z585,Z4920,Z585,Z585⟩,⟨(R u93 Z1487 93),(R Z5411 u112 112),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u16 Z2442 16),Z6066,(R u16 Z2442 16),(R u16 Z2442 16)⟩,⟨Z3566,Z7534,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3854,Z7777,(R u1 Z38 1)⟩,⟨Z979,(R (R Z5055 u60 60) u124 124),Z979,Z979⟩,⟨(R Z1762 u100 100),(R Z5572 u112 112),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u113 Z2719 113),(R (R Z6488 u24 24) u88 88),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R (R Z273 u8 8) u38 38),Z4192,(R (R Z273 u8 8) u38 38),(R (R Z273 u8 8) u38 38)⟩,⟨(R Z1172 u24 24),Z5141,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z2171,(R (R Z5706 u60 60) u124 124),Z2171,Z2171⟩,⟨(R Z3023 u60 60),Z6795,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z506,(R Z4568 u100 100),Z506,Z506⟩,⟨Z1389,(R (R (R Z5274 u60 60) u100 100) u124 124),Z1389,Z1389⟩,⟨(R u45 Z2302 45),(R Z5839 u120 120),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3319,(R (R Z7083 u24 24) u88 88),Z3319,Z3319⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4954,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1503 29),(R Z5446 u103 103),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u113 Z2515 113),Z6184,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3615,Z7599,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3883,Z7831,(R u65 Z71 65)⟩,⟨Z1009,Z5073,Z1009,Z1009⟩,⟨Z1822,(R Z5600 u103 103),Z1822,Z1822⟩,⟨Z2795,Z6544,Z2795,Z2795⟩⟩,⟨⟨Z316,(R (R Z4241 u60 60) u124 124),Z316,Z316⟩,⟨(R u29 Z1266 29),(R Z5171 u103 103),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z2203,(R Z5733 u112 112),Z2203,Z2203⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R Z6823 u24 24) u88 88),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z545,(R (R Z4662 u60 60) u124 124),Z545,Z545⟩,⟨Z1418,(R (R Z5311 u60 60) u124 124),Z1418,Z1418⟩,⟨(R u109 Z2323 109),Z5862,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3373,(R (R Z7308 u24 24) u88 88),Z3373,Z3373⟩⟩,⟨⟨(R Z772 u80 80),Z4978,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u93 Z1535 93),(R (R (R Z5485 u60 60) u103 103) u124 124),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2551 113),Z6250,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3682,(R (R Z7651 u24 24) u88 88),Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4095,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1041 u88 88),Z5095,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R u104 (R u102 Z1961 102) 104),(R (R (R Z5647 u60 60) u120 120) u124 124),(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨Z2851,Z6630,Z2851,Z2851⟩⟩,⟨⟨Z406,(R (R Z4358 u60 60) u124 124),Z406,Z406⟩,⟨Z1328,(R Z5189 u120 120),Z1328,Z1328⟩,⟨Z2235,(R Z5749 u120 120),Z2235,Z2235⟩,⟨Z3216,Z6847,Z3216,Z3216⟩⟩,⟨⟨(R u16 Z566 16),(R (R Z4726 u60 60) u124 124),(R u16 Z566 16),(R u16 Z566 16)⟩,⟨Z1456,(R (R Z5360 u60 60) u124 124),Z1456,Z1456⟩,⟨(R u109 (R u102 Z2364 102) 109),(R (R Z5984 u24 24) u88 88),(R u109 (R u102 Z2364 102) 109),(R u109 (R u102 Z2364 102) 109)⟩,⟨Z3500,Z7497,Z3500,Z3500⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5006,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1582 93),Z5508,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2590 49),Z6408,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3735,(R (R Z7677 u24 24) u88 88),Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3813,Z7737,(R u65 Z23 65)⟩,⟨Z936,(R Z5042 u112 112),Z936,Z936⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5545 u100 100),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2653 u60 60),(R (R Z6466 u24 24) u88 88),(R Z2653 u60 60),(R Z2653 u60 60)⟩⟩,⟨⟨(R Z191 u100 100),(R Z4170 u112 112),(R Z191 u100 100),(R Z191 u100 100)⟩,⟨(R Z1142 u88 88),(R Z5122 u112 112),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2133,Z5691,Z2133,Z2133⟩,⟨Z2990,Z6708,Z2990,Z2990⟩⟩,⟨⟨Z492,(R (R Z4504 u60 60) u124 124),Z492,Z492⟩,⟨Z1368,(R Z5239 u103 103),Z1368,Z1368⟩,⟨(R Z2267 u60 60),(R (R (R Z5825 u60 60) u103 103) u124 124),(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨Z3278,(R (R Z6920 u24 24) u88 88),Z3278,Z3278⟩⟩,⟨⟨Z599,Z4925,Z599,Z599⟩,⟨(R u93 Z1491 93),Z5419,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u49 Z2490 49),Z6096,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3575,(R (R Z7568 u24 24) u88 88),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3861,Z7783,(R u1 Z42 1)⟩,⟨Z986,Z5059,Z986,Z986⟩,⟨Z1783,Z5576,Z1783,Z1783⟩,⟨Z2738,Z6498,Z2738,Z2738⟩⟩,⟨⟨(R u102 Z283 102),Z4208,(R u102 Z283 102),(R u102 Z283 102)⟩,⟨Z1190,(R (R Z5145 u60 60) u124 124),Z1190,Z1190⟩,⟨Z2180,(R (R Z5712 u100 100) u112 112),Z2180,Z2180⟩,⟨Z3043,Z6802,Z3043,Z3043⟩⟩,⟨⟨Z511,(R (R (R Z4580 u60 60) u100 100) u124 124),Z511,Z511⟩,⟨Z1402,(R Z5291 u103 103),Z1402,Z1402⟩,⟨(R u45 Z2310 45),(R (R (R Z5847 u60 60) u120 120) u124 124),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3327,(R (R Z7203 u24 24) u88 88),Z3327,Z3327⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4961 u112 112),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1507 29),(R Z5454 u100 100),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2519 113),Z6194,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3620,Z7628,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4050,Z7851,(R u1 Z90 1)⟩,⟨Z1023,(R Z5078 u100 100),Z1023,Z1023⟩,⟨Z1832,(R (R Z5605 u60 60) u124 124),Z1832,Z1832⟩,⟨Z2807,Z6557,Z2807,Z2807⟩⟩,⟨⟨(R Z323 u8 8),Z4248,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u93 Z1287 93),(R (R Z5175 u60 60) u124 124),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2212,Z5737,Z2212,Z2212⟩,⟨Z3158,(R (R Z6827 u24 24) u88 88),Z3158,Z3158⟩⟩,⟨⟨Z550,(R (R (R Z4699 u60 60) u112 112) u124 124),Z550,Z550⟩,⟨Z1425,(R (R Z5324 u60 60) u124 124),Z1425,Z1425⟩,⟨(R u109 Z2328 109),(R (R (R Z5866 u60 60) u112 112) u124 124),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3417,(R (R Z7333 u24 24) u88 88),Z3417,Z3417⟩⟩,⟨⟨(R u16 Z778 16),(R (R Z4988 u60 60) u124 124),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R u29 Z1554 29),(R (R Z5491 u60 60) u124 124),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2555 113),Z6272,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3707,(R (R Z7656 u24 24) u88 88),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4110 u60 60) u124 124),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u93 Z1076 93),(R (R Z5099 u60 60) u124 124),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u104 (R u102 Z1965 102) 104),Z5656,(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨(R (R Z2865 u24 24) u40 40),Z6644,(R (R Z2865 u24 24) u40 40),(R (R Z2865 u24 24) u40 40)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4410 u60 60) u124 124),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1335,Z5197,Z1335,Z1335⟩,⟨Z2239,(R (R (R Z5764 u100 100) u103 103) u120 120),Z2239,Z2239⟩,⟨Z3235,Z6852,Z3235,Z3235⟩⟩,⟨⟨(R u16 Z570 16),Z4906,(R u16 Z570 16),(R u16 Z570 16)⟩,⟨(R Z1465 u124 124),(R Z5375 u100 100),(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R u45 Z2384 45),Z6004,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3506,(R (R Z7503 u24 24) u88 88),Z3506,Z3506⟩⟩,⟨⟨Z883,Z5010,Z883,Z883⟩,⟨(R u93 Z1592 93),(R Z5524 u103 103),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2604 113),Z6416,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3756,(R (R Z7683 u24 24) u88 88),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3827,Z7753,(R u65 Z29 65)⟩,⟨Z959,Z5046,Z959,Z959⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5560 u103 103),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R (R Z2677 u100 100) u120 120),(R (R Z6474 u24 24) u88 88),(R (R Z2677 u100 100) u120 120),(R (R Z2677 u100 100) u120 120)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4177 u60 60) u124 124),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1146,(R Z5130 u103 103),Z1146,Z1146⟩,⟨Z2152,Z5696,Z2152,Z2152⟩,⟨(R Z2994 u124 124),(R (R Z6736 u24 24) u88 88),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z498,(R Z4534 u112 112),Z498,Z498⟩,⟨Z1375,(R Z5253 u112 112),Z1375,Z1375⟩,⟨(R (R Z2291 u112 112) u124 124),(R (R (R (R Z5829 u60 60) u103 103) u112 112) u124 124),(R (R Z2291 u112 112) u124 124),(R (R Z2291 u112 112) u124 124)⟩,⟨Z3294,(R (R Z6971 u24 24) u88 88),Z3294,Z3294⟩⟩,⟨⟨Z606,(R Z4932 u112 112),Z606,Z606⟩,⟨(R u93 Z1495 93),(R Z5426 u112 112),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2507 113),Z6126,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3581,(R (R Z7573 u24 24) u88 88),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3874,Z7793,(R u65 Z62 65)⟩,⟨Z992,(R Z5065 u103 103),Z992,Z992⟩,⟨Z1811,(R Z5580 u112 112),Z1811,Z1811⟩,⟨(R u102 Z2768 102),Z6512,(R u102 Z2768 102),(R u102 Z2768 102)⟩⟩,⟨⟨(R u72 Z287 72),(R Z4224 u103 103),(R u72 Z287 72),(R u72 Z287 72)⟩,⟨(R Z1197 u88 88),(R (R Z5153 u100 100) u120 120),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2185,(R Z5725 u103 103),Z2185,Z2185⟩,⟨(R Z3047 u124 124),Z6809,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨Z522,(R (R Z4631 u103 103) u112 112),Z522,Z522⟩,⟨Z1409,(R Z5298 u112 112),Z1409,Z1409⟩,⟨(R u109 Z2315 109),Z5852,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3335,(R (R Z7229 u24 24) u88 88),Z3335,Z3335⟩⟩,⟨⟨(R Z718 u80 80),Z4967,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1527 93),(R Z5459 u112 112),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2524 49),Z6208,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3639,(R (R Z7641 u24 24) u88 88),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4056,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1030,(R (R Z5085 u60 60) u124 124),Z1030,Z1030⟩,⟨Z1871,(R (R Z5628 u103 103) u120 120),Z1871,Z1871⟩,⟨(R (R Z2834 u103 103) u120 120),Z6568,(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨(R u72 Z332 72),(R Z4273 u100 100),(R u72 Z332 72),(R u72 Z332 72)⟩,⟨Z1309,(R (R Z5180 u60 60) u124 124),Z1309,Z1309⟩,⟨Z2220,Z5741,Z2220,Z2220⟩,⟨Z3182,Z6833,Z3182,Z3182⟩⟩,⟨⟨Z557,(R (R (R Z4710 u60 60) u120 120) u124 124),Z557,Z557⟩,⟨Z1441,Z5340,Z1441,Z1441⟩,⟨(R u45 Z2333 45),(R (R (R Z5870 u60 60) u120 120) u124 124),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3456,(R (R Z7341 u24 24) u88 88),Z3456,Z3456⟩⟩,⟨⟨(R u16 Z784 16),Z4996,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u29 Z1564 29),Z5497,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2575,Z6288,Z2575,Z2575⟩,⟨Z3719,(R (R Z7668 u24 24) u88 88),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z4122,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1091,Z5104,Z1091,Z1091⟩,⟨Z1989,(R (R Z5660 u60 60) u124 124),Z1989,Z1989⟩,⟨(R u49 Z2901 49),Z6652,(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨Z459,Z4427,Z459,Z459⟩,⟨Z1347,Z5211,Z1347,Z1347⟩,⟨Z2243,(R (R (R (R Z5780 u60 60) u100 100) u112 112) u124 124),Z2243,Z2243⟩,⟨Z3258,Z6865,Z3258,Z3258⟩⟩,⟨⟨Z574,Z4910,Z574,Z574⟩,⟨(R u29 Z1473 29),(R Z5380 u100 100),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2394 45),Z6020,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3536,(R (R Z7508 u24 24) u88 88),Z3536,Z3536⟩⟩,⟨⟨Z920,(R Z5030 u103 103),Z920,Z920⟩,⟨Z1606,Z5531,Z1606,Z1606⟩,⟨(R u113 Z2614 113),Z6432,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3762,Z7691,Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z3842,Z7762,(R u65 Z34 65)⟩,⟨Z968,(R (R (R Z5051 u60 60) u120 120) u124 124),Z968,Z968⟩,⟨(R Z1735 u38 38),(R Z5567 u112 112),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u49 Z2682 49),(R (R Z6479 u24 24) u88 88),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z255,Z4184,Z255,Z255⟩,⟨Z1167,(R (R Z5135 u60 60) u124 124),Z1167,Z1167⟩,⟨Z2159,(R Z5701 u112 112),Z2159,Z2159⟩,⟨(R Z2998 u124 124),(R (R Z6767 u24 24) u88 88),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨Z502,(R (R Z4543 u60 60) u124 124),Z502,Z502⟩,⟨Z1383,(R Z5264 u120 120),Z1383,Z1383⟩,⟨(R u45 Z2297 45),(R (R Z5833 u103 103) u120 120),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R (R Z3314 u112 112) u120 120),(R (R Z6979 u24 24) u88 88),(R (R Z3314 u112 112) u120 120),(R (R Z3314 u112 112) u120 120)⟩⟩,⟨⟨(R Z613 u80 80),Z4936,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u93 Z1499 93),Z5437,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2511 113),Z6146,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3594,(R (R Z7577 u24 24) u88 88),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3878,Z7820,(R u65 Z66 65)⟩,⟨Z999,(R Z5069 u120 120),Z999,Z999⟩,⟨(R Z1815 u100 100),(R Z5590 u103 103),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u102 Z2779 102),Z6532,(R u102 Z2779 102),(R u102 Z2779 102)⟩⟩,⟨⟨(R u102 Z291 102),(R Z4235 u112 112),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1254,(R (R Z5167 u103 103) u112 112),Z1254,Z1254⟩,⟨Z2189,(R (R (R Z5729 u60 60) u103 103) u124 124),Z2189,Z2189⟩,⟨Z3051,(R (R Z6818 u24 24) u88 88),Z3051,Z3051⟩⟩,⟨⟨Z541,(R (R (R Z4640 u60 60) u103 103) u124 124),Z541,Z541⟩,⟨Z1413,(R (R (R Z5307 u60 60) u120 120) u124 124),Z1413,Z1413⟩,⟨(R u109 Z2319 109),(R Z5858 u120 120),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3351,Z7272,Z3351,Z3351⟩⟩,⟨⟨Z724,Z4973,Z724,Z724⟩,⟨(R u93 Z1531 93),Z5463,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2531 49),Z6232,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3647,(R (R Z7646 u24 24) u88 88),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4079,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1037 u88 88),Z5090,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u109 (R u102 Z1906 102) 109),(R (R Z5640 u60 60) u124 124),(R u109 (R u102 Z1906 102) 109),(R u109 (R u102 Z1906 102) 109)⟩,⟨(R (R Z2838 u103 103) u120 120),Z6580,(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩⟩,⟨⟨(R u104 (R u72 Z383 72) 104),(R (R Z4302 u60 60) u124 124),(R u104 (R u72 Z383 72) 104),(R u104 (R u72 Z383 72) 104)⟩,⟨Z1321,(R Z5185 u112 112),Z1321,Z1321⟩,⟨Z2225,(R Z5745 u112 112),Z2225,Z2225⟩,⟨Z3207,Z6841,Z3207,Z3207⟩⟩,⟨⟨Z562,(R Z4718 u120 120),Z562,Z562⟩,⟨Z1447,(R Z5347 u112 112),Z1447,Z1447⟩,⟨(R u109 (R u102 Z2360 102) 109),Z5964,(R u109 (R u102 Z2360 102) 109),(R u109 (R u102 Z2360 102) 109)⟩,⟨Z3489,(R (R Z7489 u24 24) u88 88),Z3489,Z3489⟩⟩,⟨⟨(R u16 Z793 16),Z5001,(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R u29 Z1568 29),(R Z5502 u112 112),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2579 49),Z6366,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3726,(R (R Z7672 u24 24) u88 88),Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),Z4132,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R Z1116 u24 24),(R Z5110 u112 112),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R Z2001 u40 40),(R Z5670 u100 100),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u113 Z2934 113),Z6668,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z478,(R (R Z4458 u60 60) u124 124),Z478,Z478⟩,⟨Z1354,Z5223,Z1354,Z1354⟩,⟨Z2249,(R (R (R Z5786 u60 60) u100 100) u124 124),Z2249,Z2249⟩,⟨Z3263,Z6870,Z3263,Z3263⟩⟩,⟨⟨Z580,(R Z4916 u112 112),Z580,Z580⟩,⟨(R u29 Z1483 29),(R (R Z5405 u60 60) u124 124),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2398 45),Z6040,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3542,Z7513,Z3542,Z3542⟩⟩,⟨⟨Z926,(R Z5034 u103 103),Z926,Z926⟩,⟨Z1645,Z5536,Z1645,Z1645⟩,⟨Z2626,Z6444,Z2626,Z2626⟩,⟨Z3773,Z7700,Z3773,Z3773⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25194 ok25194)

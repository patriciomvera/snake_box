import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1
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
private def s36687 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 2023543) (lf 6125057697579801018376) (lf 57349)) (node (lf 990878240020267148) (lf 10200834072) (lf 7674674293757002055728) (lf 990878240020267148)) (node (lf 35737953558581) (lf 8264916049926136627228) (lf 35737953558581) (lf 35737953558581)) (node (lf 6510272597) (lf 698140415009931276) (lf 6510272597) (lf 6510272597))) (node (node (lf 79791760533807327459983364) (lf 1157564758318907584) (lf 7231790286609372577804) (lf 79791760533807327459983364)) (node (lf 1035923583015338118) (lf 1144019866924638272) (lf 9445831958406169002064) (lf 1035923583015338118)) (node (lf 8523341855) (lf 7896161313535881281566) (lf 8523341855) (lf 8523341855)) (node (lf 1826975) (lf 738675561106538518) (lf 1826975) (lf 1826975))) (node (node (lf 3288473615) (lf 3408175) (lf 7674521155976508391444) (lf 3288473615)) (node (lf 8707709976289488437388) (lf 864785690750451728) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 7047028805) (lf 139649654702126) (lf 7047028805) (lf 7047028805)) (node (lf 1908967) (lf 1062940781927301158) (lf 1908967) (lf 1908967))) (node (node (lf 118207768879251) (lf 3309933) (lf 7674593222366639472676) (lf 118207768879251)) (node (lf 16308953267) (lf 5829873772398985314328) (lf 16308953267) (lf 16308953267)) (node (lf 1712209) (lf 8265105225299742343240) (lf 1712209) (lf 1712209)) (node (lf 62129856946257) (lf 1107999867945271376) (lf 62129856946257) (lf 62129856946257)))) (node (node (node (lf 1335435) (lf 16577650871) (lf 8781397851398063046664) (lf 1335435)) (node (lf 6509813789) (lf 774708756708950046) (lf 8781587024572645507120) (lf 6509813789)) (node (lf 12953526453) (lf 100066027552796) (lf 12953526453) (lf 12953526453)) (node (lf 761931) (lf 1062934733606715404) (lf 761931) (lf 761931))) (node (node (lf 11476787339) (lf 3227913) (lf 8707610877302113878028) (lf 11476787339)) (node (lf 3825508361) (lf 15033172035) (lf 3825508361) (lf 3825508361)) (node (lf 8657575985) (lf 8264952087519248678956) (lf 8657575985) (lf 8657575985)) (node (lf 942181) (lf 1153006726825377814) (lf 942181) (lf 942181))) (node (node (lf 10134659219) (lf 3350935) (lf 7674638249566820237332) (lf 10134659219)) (node (lf 131403519221903) (lf 11677319184) (lf 131403519221903) (lf 131403519221903)) (node (lf 128107132035209) (lf 8855392017465150701620) (lf 128107132035209) (lf 128107132035209)) (node (lf 1080992019110461640) (lf 1062946276330831899) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 7896026202252887867526) (lf 3309941) (lf 8560118002699601379364) (lf 7896026202252887867526)) (node (lf 101716973625493) (lf 94568200896536) (lf 101716973625493) (lf 101716973625493)) (node (lf 15101206733) (lf 8855401042256591503444) (lf 15101206733) (lf 15101206733)) (node (lf 111225344864161882050265136) (lf 1130537662727225452) (lf 111225344864161882050265136) (lf 111225344864161882050265136)))) (node (node (node (lf 13221568645) (lf 140753999036600) (lf 8781478916191355863048) (lf 13221568645)) (node (lf 6510092305) (lf 963864889196724268) (lf 8560172056890246201400) (lf 6510092305)) (node (lf 1564827) (lf 116558702215196) (lf 1564827) (lf 1564827)) (node (lf 2056403) (lf 828747553117241358) (lf 2056403) (lf 2056403))) (node (node (lf 112710479093893) (lf 3326229) (lf 8781587004781436207116) (lf 112710479093893)) (node (lf 15772016811) (lf 963853888912556048) (lf 15772016811) (lf 15772016811)) (node (lf 614467) (lf 117659287601196) (lf 614467) (lf 614467)) (node (lf 1089999768121016482) (lf 936838892849070116) (lf 1089999768121016482) (lf 1089999768121016482))) (node (node (lf 99516071190675) (lf 3211601) (lf 9076861015148939018260) (lf 99516071190675)) (node (lf 26941189365777) (lf 1144014369366392848) (lf 26941189365777) (lf 26941189365777)) (node (lf 100344827939109294114947140) (lf 8265042165009354391606) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 132507057873069) (lf 1044936279022436408) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 31337759285257) (lf 3473791) (lf 8707908128071660404772) (lf 31337759285257)) (node (lf 30239992635415) (lf 7379562404179991855128) (lf 30239992635415) (lf 30239992635415)) (node (lf 1089988771796639890) (lf 698136016694919176) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 132507057660081) (lf 5534653800828964536328) (lf 132507057660081) (lf 132507057660081)))) (node (node (node (lf 10134560903) (lf 9408965512754617893054) (lf 8781695088973470040072) (lf 10134560903)) (node (lf 88255274414894044026257412) (lf 1008905283517022260) (lf 8707800059272789360708) (lf 88255274414894044026257412)) (node (lf 12953559221) (lf 8264952079822667284510) (lf 12953559221) (lf 12953559221)) (node (lf 14832738461) (lf 792718756500865044) (lf 14832738461) (lf 14832738461))) (node (node (lf 9961448981879698046982) (lf 3260709) (lf 6789149494732342476814) (lf 9961448981879698046982)) (node (lf 95119232770189) (lf 10469212176) (lf 95119232770189) (lf 95119232770189)) (node (lf 954875284611965060) (lf 8265006131814288850990) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 16443613413) (lf 1130538757407031332) (lf 16443613413) (lf 16443613413))) (node (node (lf 7822230218758660702340) (lf 3490139) (lf 9076590800270807924758) (lf 7822230218758660702340)) (node (lf 7583703057) (lf 1008918473160097808) (lf 7583703057) (lf 7583703057)) (node (lf 8117504253868195217548) (lf 8855392024062220468288) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 13503584176538450182190) (lf 1062957274601717828) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 1269787) (lf 109955994902544) (lf 7674674288259443916838) (lf 1269787)) (node (lf 101717107859607) (lf 131951596797976) (lf 101717107859607) (lf 101717107859607)) (node (lf 1098999269653364884) (lf 1130517864806744072) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16577880275) (lf 6493920521460625080328) (lf 16577880275) (lf 16577880275))))) (node (node (node (node (lf 155659) (lf 13798732086116386390070) (lf 7674584199774221926408) (lf 155659)) (node (lf 1302559) (lf 734173611149213724) (lf 9002839867066505691184) (lf 1302559)) (node (lf 35737953558553) (lf 7084333436405832597532) (lf 35737953558553) (lf 35737953558553)) (node (lf 6510272537) (lf 1130493675819008012) (lf 6510272537) (lf 6510272537))) (node (node (lf 900803497552822404) (lf 3219847) (lf 6051207673089068548108) (lf 900803497552822404)) (node (lf 3825524773) (lf 1144024264971190339) (lf 9445831971600308535400) (lf 3825524773)) (node (lf 17114341567) (lf 8855446048566051340318) (lf 17114341567) (lf 17114341567)) (node (lf 794705) (lf 882790749182656534) (lf 794705) (lf 794705))) (node (node (lf 26939175837705) (lf 3391797) (lf 6493992585651732906004) (lf 26939175837705)) (node (lf 61026184060943) (lf 963864884028997648) (lf 61026184060943) (lf 61026184060943)) (node (lf 5436416009) (lf 100067638165556) (lf 5436416009) (lf 5436416009)) (node (lf 16040911015) (lf 1098969578946330662) (lf 16040911015) (lf 16040911015))) (node (node (lf 100615582834823) (lf 3244399) (lf 9445480653445977653284) (lf 100615582834823)) (node (lf 31339638579221) (lf 8264843990133075312664) (lf 31339638579221) (lf 31339638579221)) (node (lf 62128917192781) (lf 131954818023496) (lf 62128917192781) (lf 62128917192781)) (node (lf 62129856913457) (lf 1130533264412213352) (lf 62129856913457) (lf 62129856913457)))) (node (node (node (lf 872488965) (lf 16577896681) (lf 7231916385199915925512) (lf 872488965)) (node (lf 4362330129) (lf 900806791725080606) (lf 8707908134668730171440) (lf 4362330129)) (node (lf 499755) (lf 7822284264148849655836) (lf 499755) (lf 499755)) (node (lf 680011) (lf 1098963530625744908) (lf 680011) (lf 680011))) (node (node (lf 24740957921293) (lf 3195149) (lf 8560081960708442816524) (lf 24740957921293)) (node (lf 7046897713) (lf 17046683683) (lf 7046897713) (lf 7046897713)) (node (lf 141300197744817) (lf 8855301941074556616748) (lf 141300197744817) (lf 141300197744817)) (node (lf 942147) (lf 747687706351681572) (lf 942147) (lf 942147))) (node (node (lf 14161207443) (lf 3547567) (lf 7231952420594004721684) (lf 14161207443)) (node (lf 105015105872015) (lf 918833285130780688) (lf 105015105872015) (lf 105015105872015)) (node (lf 15772262603) (lf 8855446060660679245876) (lf 15772262603) (lf 15772262603)) (node (lf 15906726091) (lf 1071953478740197424) (lf 15906726091) (lf 15906726091))) (node (node (lf 1677910037) (lf 3252619) (lf 7674728330355460833316) (lf 1677910037)) (node (lf 134702322458773) (lf 95667712540696) (lf 134702322458773) (lf 134702322458773)) (node (lf 16175079633) (lf 131955623329876) (lf 16175079633) (lf 16175079633)) (node (lf 132507192107241) (lf 1130538762238869612) (lf 132507192107241) (lf 132507192107241)))) (node (node (node (lf 11074183301) (lf 2056435) (lf 7674728314962298044424) (lf 11074183301)) (node (lf 303139) (lf 11543273516) (lf 8560226100085774745656) (lf 303139)) (node (lf 2056371) (lf 9371954881531346681884) (lf 2056371) (lf 2056371)) (node (lf 9224371956932425629850) (lf 1130531059349127182) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 918820095354028164) (lf 3326231) (lf 9076861010750892507148) (lf 918820095354028164)) (node (lf 26941055082509) (lf 1143997876691730448) (lf 26941055082509) (lf 26941055082509)) (node (lf 97926681115943860034904130) (lf 131952938975276) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 7047258181) (lf 1044925283906158628) (lf 7047258181) (lf 7047258181))) (node (node (lf 86321931657349) (lf 3342673) (lf 7231862349700968775702) (lf 86321931657349)) (node (lf 7583703087) (lf 963875879145439248) (lf 7583703087) (lf 7583703087)) (node (lf 100344827939109294114897932) (lf 8265096208204882935862) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1080994218402152652) (lf 1071957876786708536) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 204809) (lf 83565232717840) (lf 9076861023945032040484) (lf 204809)) (node (lf 93694038668630720082395158) (lf 9371810764144247308312) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 7852433477) (lf 698140414741495816) (lf 7852433477) (lf 7852433477)) (node (lf 141303419117745) (lf 7231754255613330292744) (lf 141303419117745) (lf 141303419117745)))) (node (node (node (lf 11208351879) (lf 70927023611969) (lf 9076861008551869251592) (lf 11208351879)) (node (lf 810742502000967812) (lf 963870386754863158) (lf 9076843027138708570180) (lf 810742502000967812)) (node (lf 12685058205) (lf 100066161770526) (lf 12685058205) (lf 12685058205)) (node (lf 6510338079) (lf 1130511268542185492) (lf 6510338079) (lf 6510338079))) (node (node (lf 96217938911367) (lf 3227943) (lf 7674638246268285353998) (lf 96217938911367)) (node (lf 130304007577765) (lf 810734797835190288) (lf 130304007577765) (lf 130304007577765)) (node (lf 1761481) (lf 7822320302841473335342) (lf 1761481) (lf 1761481)) (node (lf 16443547813) (lf 792724797103849499) (lf 16443547813) (lf 16443547813))) (node (node (lf 17044108140563) (lf 3195235) (lf 9002839852772854530070) (lf 17044108140563)) (node (lf 132504104607919) (lf 1080980466318344208) (lf 132504104607919) (lf 132504104607919)) (node (lf 8707854109071898083468) (lf 123158187999296) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 132507192058031) (lf 1098986071620747332) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1302683) (lf 548880) (lf 9002839861568947552294) (lf 1302683)) (node (lf 135801968418983) (lf 7526983236581629083676) (lf 135801968418983) (lf 135801968418983)) (node (lf 1761367) (lf 1130533257969762312) (lf 1761367) (lf 1761367)) (node (lf 2007157) (lf 8707529810309797806088) (lf 2007157) (lf 2007157))))) (node (node (node (node (lf 1106053) (lf 17114783987) (lf 9002749773083725561864) (lf 1106053)) (node (lf 855771350710796430) (lf 864780749122306076) (lf 8560172052492199690288) (lf 855771350710796430)) (node (lf 4362543129) (lf 7084360458003596869660) (lf 4362543129) (lf 4362543129)) (node (lf 5704851481) (lf 1130500272888872972) (lf 5704851481) (lf 5704851481))) (node (node (lf 109961364447364) (lf 3318163) (lf 7231862344203410636812) (lf 109961364447364)) (node (lf 3288653833) (lf 1008922871206674467) (lf 9445840980998586548332) (lf 3288653833)) (node (lf 12819226783) (lf 139648580960286) (lf 12819226783) (lf 12819226783)) (node (lf 1153045214564942032) (lf 1044920335768289302) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 44533509398541) (lf 3424567) (lf 8560027921910960783380) (lf 44533509398541)) (node (lf 91277957880799342247591950) (lf 1144008871808172048) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 15638012101) (lf 8855301945472603127860) (lf 15638012101) (lf 15638012101)) (node (lf 1908841) (lf 828759098861748272) (lf 1908841) (lf 1908841))) (node (node (lf 118208171532435) (lf 3342703) (lf 8560081973902582349860) (lf 118208171532435)) (node (lf 64325255864341) (lf 7379409281792660979736) (lf 64325255864341) (lf 64325255864341)) (node (lf 53331750363153) (lf 116561923440716) (lf 53331750363153) (lf 53331750363153)) (node (lf 62129722695761) (lf 1130537662458789992) (lf 62129722695761) (lf 62129722695761)))) (node (node (node (lf 1409392645) (lf 16577798329) (lf 8781442887394336833544) (lf 1409392645)) (node (lf 4362313753) (lf 10603749406) (lf 9445777897618454413360) (lf 4362313753)) (node (lf 94905178124558540946620442) (lf 9371810766343270563868) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1810635) (lf 1153059502712422412) (lf 1810635) (lf 1810635))) (node (node (lf 80999653353768227677749252) (lf 3244303) (lf 7674674273965792755724) (lf 80999653353768227677749252)) (node (lf 10920940896786848202760) (lf 711652306021711888) (lf 10920940896786848202760) (lf 10920940896786848202760)) (node (lf 141300197695665) (lf 109962706092076) (lf 141300197695665) (lf 141300197695665)) (node (lf 1990885) (lf 792723702625468452) (lf 1990885) (lf 1990885))) (node (node (lf 29139004497941) (lf 3260741) (lf 9002839851673342902292) (lf 29139004497941)) (node (lf 8781505959783715651750) (lf 12080021520) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1679437) (lf 139650057355316) (lf 1679437) (lf 1679437)) (node (lf 62129722712141) (lf 1107982275759226928) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 1677910025) (lf 3449251) (lf 9076680879959936892964) (lf 1677910025)) (node (lf 9002839869819446395028) (lf 7822230218754297856024) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 132506252353737) (lf 9371954913417183887446) (lf 132506252353737) (lf 132506252353737)) (node (lf 132507192074449) (lf 1130537662861443182) (lf 132507192074449) (lf 132507192074449)))) (node (node (node (lf 1105927) (lf 115457138711704186634747966) (lf 9076680864566774104072) (lf 1105927)) (node (lf 1351843) (lf 864786790463569966) (lf 8707908139066776682552) (lf 1351843)) (node (lf 9224227824150015983770) (lf 7084324430306089467934) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 6241820749) (lf 1130534357884059662) (lf 6241820749) (lf 6241820749))) (node (node (lf 918828892453707908) (lf 3522845) (lf 6493992582353198022670) (lf 918828892453707908)) (node (lf 59926403915789) (lf 810733698323546128) (lf 59926403915789) (lf 59926403915789)) (node (lf 97926681115943859833552900) (lf 98967723868206) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7315693605) (lf 1130533259848810532) (lf 7315693605) (lf 7315693605))) (node (node (lf 117108257235077) (lf 3211609) (lf 9076536757075279380502) (lf 117108257235077)) (node (lf 4362477613) (lf 1144019866924613648) (lf 4362477613) (lf 4362477613)) (node (lf 112713566560397) (lf 9371909859828724056118) (lf 112713566560397) (lf 112713566560397)) (node (lf 1080994217999302828) (lf 1153022668266995739) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 101715094462613) (lf 86863767650320) (lf 7231916401692590342182) (lf 101715094462613)) (node (lf 93696104730989123407757334) (lf 112160387203096) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 134704470319301) (lf 1130494775062216712) (lf 134704470319301) (lf 134704470319301)) (node (lf 9445818464106941382832) (lf 6051171642093026263048) (lf 9445818464106941382832) (lf 9445818464106941382832)))) (node (node (node (lf 1368199) (lf 17249067233) (lf 6051171644292049518604) (lf 1368199)) (node (lf 8412526040113556504708) (lf 900825483422752832) (lf 9445795923012080205892) (lf 8412526040113556504708)) (node (lf 4362592311) (lf 8265006123018195828766) (lf 4362592311) (lf 4362592311)) (node (lf 15101321431) (lf 1130531059751780372) (lf 15101321431) (lf 15101321431))) (node (node (lf 783713206178758790) (lf 3424553) (lf 7674674275065304383502) (lf 783713206178758790)) (node (lf 103915460010125) (lf 954849988058529808) (lf 103915460010125) (lf 103915460010125)) (node (lf 15503794311) (lf 8855355985369596788782) (lf 15503794311) (lf 15503794311)) (node (lf 7449944167) (lf 828753599156125734) (lf 7449944167) (lf 7449944167))) (node (node (lf 30238650327059) (lf 3211625) (lf 9445615753738217619478) (lf 30238650327059)) (node (lf 1080969475564880044) (lf 14362001424) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 1958097) (lf 7822338331533634011208) (lf 1958097) (lf 1958097)) (node (lf 16040943791) (lf 1153029267149291588) (lf 16040943791) (lf 16040943791))) (node (node (lf 1946329101) (lf 783715955561054232) (lf 8560226090190170095654) (lf 1946329101)) (node (lf 135801968320663) (lf 86871887822876) (lf 135801968320663) (lf 135801968320663)) (node (lf 7986667543) (lf 1130537656016338952) (lf 7986667543) (lf 7986667543)) (node (lf 13724904574675183108148) (lf 6493929528659879837704) (lf 13724904574675183108148) (lf 13724904574675183108148))))) (node (node (node (node (lf 1138823) (lf 17114783959) (lf 7231871349203642138632) (lf 1138823)) (node (lf 8191210140077751713934) (lf 1008895937198424092) (lf 9076680886557006659632) (lf 8191210140077751713934)) (node (lf 106115288719513) (lf 98966515908636) (lf 106115288719513) (lf 106115288719513)) (node (lf 1549285556453179416) (lf 936833944040112140) (lf 1549285556453179416) (lf 1549285556453179416))) (node (node (lf 5033287691) (lf 3482023) (lf 8781388846397831544844) (lf 5033287691)) (node (lf 7046750217) (lf 14362632278) (lf 7046750217) (lf 7046750217)) (node (lf 1581121) (lf 8855220876281263800364) (lf 1581121) (lf 1581121)) (node (lf 140752589668560) (lf 1071941933532561430) (lf 140752589668560) (lf 140752589668560))) (node (node (lf 5436219409) (lf 3440955) (lf 7674593213570546450452) (lf 5436219409)) (node (lf 105015240155303) (lf 918829986595848208) (lf 105015240155303) (lf 105015240155303)) (node (lf 15638012041) (lf 109963242962996) (lf 15638012041) (lf 15638012041)) (node (lf 15638257865) (lf 936845489918836784) (lf 15638257865) (lf 15638257865))) (node (node (lf 118209782145159) (lf 3482023) (lf 9076590807967389319204) (lf 118209782145159)) (node (lf 101716973740197) (lf 8855148807692109463576) (lf 101716973740197) (lf 101716973740197)) (node (lf 12396644407632368042000) (lf 9371954907919625748556) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 70926084153425) (lf 1153059508886437992) (lf 70926084153425) (lf 70926084153425)))) (node (node (node (lf 4630814725) (lf 17248886969) (lf 7231952413996934955016) (lf 4630814725)) (node (lf 6510092317) (lf 819749701120606252) (lf 9445804919216218685488) (lf 6510092317)) (node (lf 1548443) (lf 8265060165114212745244) (lf 1548443) (lf 1548443)) (node (lf 1827019) (lf 747682759824424974) (lf 1827019) (lf 1827019))) (node (node (lf 95118293049483) (lf 3522833) (lf 8560172032700990390284) (lf 95118293049483)) (node (lf 11745468587) (lf 819738698689216528) (lf 11745468587) (lf 11745468587)) (node (lf 1153027620231151792) (lf 8855355984270085161004) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 1892515) (lf 1130504672546062372) (lf 1892515) (lf 1892515))) (node (node (lf 83418980840616371656237074) (lf 3375437) (lf 8781532965983954173972) (lf 83418980840616371656237074)) (node (lf 8781505959233624260750) (lf 918834384642424848) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 59928820162629) (lf 8265006136212335362102) (lf 59928820162629) (lf 59928820162629)) (node (lf 13429734148749317144620) (lf 882806692436803640) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 3825410071) (lf 3359103) (lf 8781587017975575740452) (lf 3825410071)) (node (lf 31339772796951) (lf 7822239225953552613400) (lf 31339772796951) (lf 31339772796951)) (node (lf 16309199059) (lf 139653010145376) (lf 16309199059) (lf 16309199059)) (node (lf 132507057856721) (lf 1153059509691744372) (lf 132507057856721) (lf 132507057856721)))) (node (node (node (lf 1543626759) (lf 9445881521099734106334) (lf 8781587002582412951560) (lf 1543626759)) (node (lf 1351717) (lf 11677491246) (lf 9445795916415010439224) (lf 1351717)) (node (lf 4362575901) (lf 8264925058224903012382) (lf 4362575901) (lf 4362575901)) (node (lf 15101305037) (lf 738675560972320788) (lf 15101305037) (lf 15101305037))) (node (node (lf 9961376916589078724614) (lf 3178785) (lf 8560027918612425900046) (lf 9961376916589078724614)) (node (lf 90673421238059478307651596) (lf 918820090991050768) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 125908377247941) (lf 9371765740242601426990) (lf 125908377247941) (lf 125908377247941)) (node (lf 15906709733) (lf 1130537657895387172) (lf 15906709733) (lf 15906709733))) (node (node (lf 117110136348821) (lf 3342681) (lf 6789194535126662774806) (lf 117110136348821)) (node (lf 62126769446957) (lf 13422362640) (lf 62126769446957) (lf 62126769446957)) (node (lf 130306960629957) (lf 139650191573046) (lf 130306960629957) (lf 130306960629957)) (node (lf 13503584177088541573222) (lf 936856485035114564) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 101165338640532) (lf 94562496643088) (lf 9002803832771928522790) (lf 101165338640532)) (node (lf 135802102669491) (lf 117657945423896) (lf 135802102669491) (lf 135802102669491)) (node (lf 121510330671253) (lf 1130504670667014152) (lf 121510330671253) (lf 121510330671253)) (node (lf 7852679251) (lf 8707502788712033533960) (lf 7852679251) (lf 7852679251)))) (node (node (node (lf 1677860873) (lf 17248952545) (lf 5534689831825006821388) (lf 1677860873)) (node (lf 100617059360903) (lf 1008911880586788928) (lf 9445777915210640457808) (lf 100617059360903)) (node (lf 4228309039) (lf 8265042151815214858270) (lf 4228309039) (lf 4228309039)) (node (lf 1827031) (lf 1098963531162615828) (lf 1827031) (lf 1827031))) (node (node (lf 44531361898509) (lf 3440941) (lf 8707908115977032499214) (lf 44531361898509)) (node (lf 8707709976289488486564) (lf 10603446288) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1646665) (lf 8855446057362144362542) (lf 1646665) (lf 1646665)) (node (lf 7449927719) (lf 936839992360697894) (lf 7449927719) (lf 7449927719))) (node (node (lf 84023517546404981246148614) (lf 3178861) (lf 9076861016248450646038) (lf 84023517546404981246148614)) (node (lf 12282405043) (lf 1144037459110920208) (lf 12282405043) (lf 12282405043)) (node (lf 1958111) (lf 7896161336625625464904) (lf 1958111) (lf 1958111)) (node (lf 9372026984762366017710) (lf 1062963871671484496) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 103914386137229) (lf 900803493190197272) (lf 9076861025044543668262) (lf 103914386137229)) (node (lf 9076626847213796245654) (lf 6715389547731715719196) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 16577716439) (lf 1153059502443986952) (lf 16577716439) (lf 16577716439)) (node (lf 16443547861) (lf 8559964864919107715080) (lf 16443547861) (lf 16443547861)))))) (node (node (node (node (node (lf 155653) (lf 69826975260759) (lf 6493992579054663139336) (lf 155653)) (node (lf 990895282651873428) (lf 10939990040) (lf 8560118009296671146032) (lf 990895282651873428)) (node (lf 3825655861) (lf 8855211860285916020764) (lf 3825655861) (lf 3825655861)) (node (lf 5839167561) (lf 738667307118845964) (lf 5839167561) (lf 5839167561))) (node (node (lf 110511187370119) (lf 3162371) (lf 7674512144379207122956) (lf 110511187370119)) (node (lf 1035927981061849222) (lf 918844286085726280) (lf 8781713156148537688168) (lf 1035927981061849222)) (node (lf 12953575607) (lf 8265096195010743402526) (lf 12953575607) (lf 12953575607)) (node (lf 17114587295) (lf 747682760361295894) (lf 17114587295) (lf 17114587295))) (node (node (lf 5435957263) (lf 3440943) (lf 8707538824106122330132) (lf 5435957263)) (node (lf 1433647) (lf 900814488306286608) (lf 1433647) (lf 1433647)) (node (lf 4899512329) (lf 7084369478396991160372) (lf 4899512329) (lf 4899512329)) (node (lf 15638257831) (lf 1130533259983028262) (lf 15638257831) (lf 15638257831))) (node (node (lf 87421443301511) (lf 3342701) (lf 8560036937906308562980) (lf 87421443301511)) (node (lf 8929043885775664726162) (lf 6641530511643681980440) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 53331750395977) (lf 117661166649416) (lf 53331750395977) (lf 53331750395977)) (node (lf 62129856946225) (lf 1130538760359821392) (lf 62129856946225) (lf 62129856946225)))) (node (node (node (lf 1335443) (lf 140204310192311) (lf 9002758780282980319240) (lf 1335443)) (node (lf 2080579601) (lf 783715955963707422) (lf 9002947953457562779696) (lf 2080579601)) (node (lf 12416622745) (lf 9371765730346996776988) (lf 12416622745) (lf 12416622745)) (node (lf 1007709) (lf 1130533258238197772) (lf 1007709) (lf 1007709))) (node (node (lf 13624270987) (lf 3260681) (lf 6789194529629104635916) (lf 13624270987)) (node (lf 7046897701) (lf 1144037461594194016) (lf 7046897701) (lf 7046897701)) (node (lf 96718788228421268288241712) (lf 98967589650476) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 876647) (lf 1153059503383511062) (lf 876647) (lf 876647))) (node (node (lf 12013707411) (lf 3375425) (lf 8560081965106489327636) (lf 12013707411)) (node (lf 96218744414351) (lf 1144009971319816208) (lf 96218744414351) (lf 96218744414351)) (node (lf 1044949476249731208) (lf 116560312827956) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 1925227) (lf 1062946279485440048) (lf 1925227) (lf 1925227))) (node (node (lf 7896026205551489900678) (lf 3342709) (lf 8707691955289546227748) (lf 7896026205551489900678)) (node (lf 134702591025317) (lf 7084333434206809341976) (lf 134702591025317) (lf 134702591025317)) (node (lf 16174948557) (lf 117661971955796) (lf 16174948557) (lf 16174948557)) (node (lf 111225898279995991998988336) (lf 1108015258624950299) (lf 111225898279995991998988336) (lf 111225898279995991998988336)))) (node (node (node (lf 10000375941) (lf 140753864818872) (lf 9002839845076273135624) (lf 10000375941)) (node (lf 10625756948515482959888) (lf 1008900885470511148) (lf 8707746009480191049784) (lf 10625756948515482959888)) (node (lf 2056383) (lf 117658213859356) (lf 2056383) (lf 2056383)) (node (lf 1728667) (lf 882790748645785614) (lf 1728667) (lf 1728667))) (node (node (lf 112711552835717) (lf 3162391) (lf 8707908114877520871436) (lf 112711552835717)) (node (lf 8633859947400709554314) (lf 1008889885857349648) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 680003) (lf 8855446056262632734764) (lf 680003) (lf 680003)) (node (lf 1876069) (lf 936838890701586468) (lf 1876069) (lf 1876069))) (node (node (lf 117108257235091) (lf 3244369) (lf 6125057705276382412822) (lf 117108257235091)) (node (lf 62125695688749) (lf 900825483422728208) (lf 62125695688749) (lf 62125695688749)) (node (lf 100344237589254090412032012) (lf 109963377180726) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 132507057823949) (lf 1130531062167699512) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 1677893641) (lf 3506559) (lf 8781695104366632828964) (lf 1677893641)) (node (lf 65424633258023) (lf 8265006119719660945432) (lf 65424633258023) (lf 65424633258023)) (node (lf 1744981) (lf 1130481580922486792) (lf 1744981) (lf 1744981)) (node (lf 141303419314385) (lf 6051162634893771505672) (lf 141303419314385) (lf 141303419314385)))) (node (node (node (lf 11208302727) (lf 2105473) (lf 9076842994153359736840) (lf 11208302727)) (node (lf 99517413499013) (lf 12080930868) (lf 9002947964452679057476) (lf 99517413499013)) (node (lf 12953559213) (lf 98966650126366) (lf 12953559213) (lf 12953559213)) (node (lf 1008927826794610844) (lf 828747553519894548) (lf 1008927826794610844) (lf 1008927826794610844))) (node (node (lf 96217938911371) (lf 3326245) (lf 8560036925811680657422) (lf 96217938911371)) (node (lf 130303739125901) (lf 1144000075715018768) (lf 130303739125901) (lf 130303739125901)) (node (lf 1026932878649892996) (lf 8855301942174068244526) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 15906676933) (lf 1153011673150554139) (lf 15906676933) (lf 15906676933))) (node (node (lf 7822230220957683957892) (lf 3318163) (lf 9445525681745670045718) (lf 7822230220957683957892)) (node (lf 62126769446929) (lf 1080976068271767568) (lf 62126769446929) (lf 62126769446929)) (node (lf 8707800064226900869260) (lf 116561118134336) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16175194347) (lf 1130533261996294212) (lf 16175194347) (lf 16175194347))) (node (node (lf 237595) (lf 112155286593552) (lf 8560118003799113007142) (lf 237595)) (node (lf 135802102669479) (lf 139648178307096) (lf 135802102669479) (lf 135802102669479)) (node (lf 1098995421161226388) (lf 1044920334828765192) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16577880243) (lf 6789068426640514777096) (lf 16577880243) (lf 16577880243))))) (node (node (node (node (lf 286739) (lf 13798732086116386258998) (lf 8560027915313891016712) (lf 286739)) (node (lf 2080563215) (lf 774708756574732316) (lf 9076626843361478115376) (lf 2080563215)) (node (lf 3825655833) (lf 7527055294175667142684) (lf 3825655833) (lf 3825655833)) (node (lf 5839069209) (lf 747682759690207244) (lf 5839069209) (lf 5839069209))) (node (node (lf 109960357789828) (lf 3227907) (lf 6125057699778824273932) (lf 109960357789828)) (node (lf 2617548809) (lf 954875276826345507) (lf 9445840978799563292776) (lf 2617548809)) (node (lf 12819292335) (lf 123155906297886) (lf 12819292335) (lf 12819292335)) (node (lf 1056865) (lf 1130511268676403222) (lf 1056865) (lf 1056865))) (node (node (lf 44531361882121) (lf 3424565) (lf 6789140490831622602772) (lf 44531361882121)) (node (lf 61026049777679) (lf 1008900880973791248) (lf 61026049777679) (lf 61026049777679)) (node (lf 57729796874249) (lf 7822284277342989189172) (lf 57729796874249) (lf 57729796874249)) (node (lf 2023655) (lf 1130537658029604902) (lf 2023655) (lf 2023655))) (node (node (lf 118207768879239) (lf 3260783) (lf 6789194542823244169252) (lf 118207768879239)) (node (lf 29140480991253) (lf 85772107743256) (lf 29140480991253) (lf 29140480991253)) (node (lf 53331750395921) (lf 139651399532616) (lf 53331750395921) (lf 53331750395921)) (node (lf 70926084202577) (lf 1071984265065775208) (lf 70926084202577) (lf 70926084202577)))) (node (node (node (lf 1409359877) (lf 16577896633) (lf 7674638242969750470664) (lf 1409359877)) (node (lf 6509813777) (lf 963857187447529502) (lf 8781695110963702595632) (lf 6509813777)) (node (lf 516147) (lf 8265006121918684200988) (lf 516147) (lf 516147)) (node (lf 104576584825608356753915930) (lf 1130537656284774412) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 42333143965709) (lf 3244301) (lf 8707655913298387664908) (lf 42333143965709)) (node (lf 7046832137) (lf 17046986878) (lf 7046832137) (lf 7046832137)) (node (lf 106115557171377) (lf 105564659515436) (lf 106115557171377) (lf 106115557171377)) (node (lf 106994141370981130044981282) (lf 1130494776941264932) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 7748434236364146507923) (lf 3178821) (lf 7674674278363839266836) (lf 7748434236364146507923)) (node (lf 131404458746023) (lf 954862082686615568) (lf 131404458746023) (lf 131404458746023)) (node (lf 13758980235) (lf 123157382692916) (lf 13758980235) (lf 13758980235)) (node (lf 16040943787) (lf 1130534360165761072) (lf 16040943787) (lf 16040943787))) (node (node (lf 13745439023113) (lf 3277175) (lf 8560172045895129923620) (lf 13745439023113)) (node (lf 6936804533563976614036) (lf 6715425574329711493144) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 123709085556937) (lf 139652204838996) (lf 123709085556937) (lf 123709085556937)) (node (lf 141303419363565) (lf 1153051257381847148) (lf 141303419363565) (lf 141303419363565)))) (node (node (node (lf 13221666949) (lf 2056427) (lf 8560172030501967134728) (lf 13221666949)) (node (lf 319523) (lf 1144008874291871788) (lf 8707800052675719594040) (lf 319523)) (node (lf 1400987) (lf 131951865233436) (lf 1400987) (lf 1400987)) (node (lf 1810525) (lf 1062934733740933134) (lf 1810525) (lf 1810525))) (node (node (lf 918828891447050372) (lf 3375389) (lf 6051198666989325418510) (lf 918828891447050372)) (node (lf 59926672416805) (lf 711654505045000208) (lf 59926672416805) (lf 59926672416805)) (node (lf 97926090784102505085681668) (lf 139649520484396) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7047258149) (lf 1044925281758674980) (lf 7047258149) (lf 7047258149))) (node (node (lf 99516339658901) (lf 3408215) (lf 7674584207470803320854) (lf 99516339658901)) (node (lf 35737416622097) (lf 1008911876090232848) (lf 35737416622097) (lf 35737416622097)) (node (lf 114912724082885) (lf 116560447045686) (lf 114912724082885) (lf 114912724082885)) (node (lf 1080994218402152620) (lf 1130534360702631992) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 466969) (lf 89620398407696) (lf 9445795905419894161444) (lf 466969)) (node (lf 93696104730989123407855654) (lf 7822320290746845429784) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 5704818709) (lf 738675560167014408) (lf 5704818709) (lf 5704818709)) (node (lf 9445818464107210014896) (lf 7674476113383164837896) (lf 9445818464107210014896) (lf 9445818464107210014896)))) (node (node (node (lf 1171591) (lf 70926084087873) (lf 9445795890026731372552) (lf 1171591)) (node (lf 1026919682631049378) (lf 1008906383028650038) (lf 9445777908613570691140) (lf 1026919682631049378)) (node (lf 12684992669) (lf 9371765731446508404766) (lf 12684992669) (lf 12684992669)) (node (lf 8523604055) (lf 936833944576983060) (lf 8523604055) (lf 8523604055))) (node (node (lf 10671480967) (lf 3260711) (lf 8560081961807954444302) (lf 10671480967)) (node (lf 103915728511117) (lf 819741997224149008) (lf 103915728511117) (lf 103915728511117)) (node (lf 1892553) (lf 8265042160611307880494) (lf 1892553) (lf 1892553)) (node (lf 15369543845) (lf 792724804284579878) (lf 15369543845) (lf 15369543845))) (node (node (lf 30238650343447) (lf 3228003) (lf 9445561710542689075222) (lf 30238650343447)) (node (lf 132504104607917) (lf 14227767312) (lf 132504104607917) (lf 132504104607917)) (node (lf 1712331) (lf 9371954901322555981888) (lf 1712331) (lf 1712331)) (node (lf 17114734831) (lf 1130537660042870852) (lf 17114734831) (lf 17114734831))) (node (node (lf 1269907) (lf 734172511369134104) (lf 9445561719338782097446) (lf 1269907)) (node (lf 135801968418967) (lf 7822131141761518780444) (lf 135801968418967) (lf 135801968418967)) (node (lf 7986667603) (lf 1071941932593037320) (lf 7986667603) (lf 7986667603)) (node (lf 1675403390463279188) (lf 9076464691784659927048) (lf 1675403390463279188) (lf 1675403390463279188))))) (node (node (node (node (lf 1138821) (lf 16577880279) (lf 9445471630853560107016) (lf 1138821)) (node (lf 999886538786652302) (lf 864776894858919964) (lf 8707746005082144538672) (lf 999886538786652302)) (node (lf 106115288719541) (lf 7527082315773431414812) (lf 106115288719541) (lf 106115288719541)) (node (lf 6510157849) (lf 828747552983023628) (lf 6510157849) (lf 6510157849))) (node (node (lf 1138699) (lf 3326211) (lf 7674584201973245181964) (lf 1138699)) (node (lf 7046832167) (lf 14228414548) (lf 7046832167) (lf 7046832167)) (node (lf 17114325167) (lf 7084333445201925619756) (lf 17114325167) (lf 17114325167)) (node (lf 123709958095056) (lf 1130531059885998102) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 3288473609) (lf 3473719) (lf 8781388850795878055956) (lf 3288473609)) (node (lf 91277957943850287122169870) (lf 810743593928343568) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 13490495625) (lf 105565196386356) (lf 13490495625) (lf 13490495625)) (node (lf 7584161865) (lf 1130504673351368752) (lf 7584161865) (lf 7584161865))) (node (node (lf 100615985488007) (lf 3375473) (lf 8707655926492527198244) (lf 100615985488007)) (node (lf 64324987297813) (lf 7526983234382605828120) (lf 64324987297813) (lf 64324987297813)) (node (lf 62127843385361) (lf 117661435084876) (lf 62127843385361) (lf 62127843385361)) (node (lf 62129722695729) (lf 1108013062084804712) (lf 62129722695729) (lf 62129722695729)))) (node (node (node (lf 4630618117) (lf 17248985321) (lf 9002803816279254106120) (lf 4630618117)) (node (lf 6509797401) (lf 1144001175226966046) (lf 8781713125362212110384) (lf 6509797401)) (node (lf 1564861) (lf 8265042150715703230492) (lf 1564861) (lf 1564861)) (node (lf 2056413) (lf 698139315632504846) (lf 2056413) (lf 2056413))) (node (node (lf 81000833945388945089052676) (lf 3260687) (lf 8707691942095406694412) (lf 81000833945388945089052676)) (node (lf 10920940896786848186376) (lf 774702701744422928) (lf 10920940896786848186376) (lf 10920940896786848186376)) (node (lf 869299194305118384) (lf 7822338316140471222316) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1876131) (lf 1130500274499485732) (lf 1876131) (lf 1876131))) (node (node (lf 46732801187861) (lf 3293509) (lf 9445561709443177447444) (lf 46732801187861)) (node (lf 8781442908838841073806) (lf 1144013269854748688) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 44535388921925) (lf 7379562420672666271798) (lf 44535388921925) (lf 44535388921925)) (node (lf 62129722662989) (lf 1130538758212337712) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 204823) (lf 3187075) (lf 9445615761434799013924) (lf 204823)) (node (lf 9002857884217955877012) (lf 8264952076524132401176) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1080987069898653896) (lf 131955757547606) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 132507192074417) (lf 1108016360619688046) (lf 132507192074417) (lf 132507192074417)))) (node (node (node (lf 1006706695) (lf 115457138711704186634616894) (lf 9445615746041636225032) (lf 1006706695)) (node (lf 1368227) (lf 1008901984982138926) (lf 9445777902016500924472) (lf 1368227)) (node (lf 1548349) (lf 8264916051025648255006) (lf 1548349) (lf 1548349)) (node (lf 6241820701) (lf 1098963530759962638) (lf 6241820701) (lf 6241820701))) (node (node (lf 1171471) (lf 3408159) (lf 6789140487533087719438) (lf 1171471)) (node (lf 90671650296583557193433100) (lf 819740897712504848) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 117111747322053) (lf 7084369475098456277038) (lf 117111747322053) (lf 117111747322053)) (node (lf 7852564549) (lf 1071946881670430756) (lf 7852564549) (lf 7852564549))) (node (node (lf 117110136316053) (lf 3227993) (lf 9445471638550141501462) (lf 117110136316053)) (node (lf 3288702993) (lf 918844280247222288) (lf 3288702993) (lf 3288702993)) (node (lf 130306155323589) (lf 123157516910646) (lf 130306155323589) (lf 130306155323589)) (node (lf 1957999) (lf 1153022670079524920) (lf 1957999) (lf 1957999))) (node (node (lf 101715094462601) (lf 89620801110032) (lf 7674638259462424887334) (lf 101715094462601)) (node (lf 93696104730988573316399126) (lf 8265096191712208519192) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 117112149942421) (lf 792718755695558664) (lf 117112149942421) (lf 117112149942421)) (node (lf 9445818463007429755056) (lf 6124958618387998687240) (lf 9445818463007429755056) (lf 9445818463007429755056)))) (node (node (node (lf 1122313) (lf 17249067201) (lf 6493893502061884063756) (lf 1122313)) (node (lf 1368103) (lf 918839888039215168) (lf 9445840959008353992772) (lf 1368103)) (node (lf 4362592303) (lf 8855301933377975222302) (lf 4362592303) (lf 4362592303)) (node (lf 1843423) (lf 1062934734143586324) (lf 1843423) (lf 1843423))) (node (node (lf 9346855575561) (lf 3457321) (lf 8560117990604973473806) (lf 9346855575561)) (node (lf 130303739076749) (lf 963857187447488528) (lf 130303739076749) (lf 130303739076749)) (node (lf 1892567) (lf 8265096203806836424750) (lf 1892567) (lf 1892567)) (node (lf 7986815079) (lf 1130504672680280102) (lf 7986815079) (lf 7986815079))) (node (node (lf 47832447049751) (lf 3228009) (lf 9445669796933746163734) (lf 47832447049751)) (node (lf 131954281685166) (lf 1144031961552699408) (lf 131954281685166) (lf 131954281685166)) (node (lf 1712271) (lf 8265060189303468556360) (lf 1712271) (lf 1712271)) (node (lf 17114718439) (lf 1153059506470518852) (lf 17114718439) (lf 17114718439))) (node (node (lf 4093878293) (lf 819744752580083736) (lf 8707908129171172032550) (lf 4093878293)) (node (lf 7010591510958326464662) (lf 9371657643955939688476) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 12618104422856248672278) (lf 1107970729612066824) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 1675403389523623988) (lf 6789077433839769534472) (lf 1675403389523623988) (lf 1675403389523623988))))) (node (node (node (node (lf 1204359) (lf 17114783927) (lf 7674593206973476683784) (lf 1204359)) (node (lf 2080612377) (lf 10940022812) (lf 9445615768031868780592) (lf 2080612377)) (node (lf 12953526455) (lf 7527091322972686172188) (lf 12953526455) (lf 12953526455)) (node (lf 1549291054145536024) (lf 1130517865075179532) (lf 1549291054145536024) (lf 1549291054145536024))) (node (node (lf 9597722763) (lf 3547567) (lf 6494001588452941152268) (lf 9597722763)) (node (lf 3825606693) (lf 14362001475) (lf 3825606693) (lf 3825606693)) (node (lf 4362543153) (lf 7527082324569524437036) (lf 4362543153) (lf 4362543153)) (node (lf 140752589652176) (lf 1098963531296833558) (lf 140752589652176) (lf 140752589652176))) (node (node (lf 82209907429028706310520840) (lf 3473723) (lf 8560036929110215540756) (lf 82209907429028706310520840)) (node (lf 97318524477583) (lf 954858784151683088) (lf 97318524477583) (lf 97318524477583)) (node (lf 128107132035269) (lf 7822338320538517733428) (lf 128107132035269) (lf 128107132035269)) (node (lf 16175145189) (lf 1130517867491098672) (lf 16175145189) (lf 16175145189))) (node (node (lf 6715326495144419672198) (lf 3178869) (lf 9445525689442251440164) (lf 6715326495144419672198)) (node (lf 99517816152213) (lf 86871619387416) (lf 99517816152213) (lf 99517816152213)) (node (lf 12396716465226405969936) (lf 131955086458956) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 62129454063665) (lf 1071986464089030764) (lf 62129454063665) (lf 62129454063665)))) (node (node (node (lf 9463472261) (lf 140753999134952) (lf 7674674271766769500168) (lf 9463472261)) (node (lf 4362280977) (lf 864785697394393132) (lf 9445831940813982957616) (lf 4362280977)) (node (lf 2056381) (lf 112160655638556) (lf 2056381) (lf 2056381)) (node (lf 2056415) (lf 1130494775464869902) (lf 2056415) (lf 2056415))) (node (node (lf 112710479093899) (lf 3178773) (lf 8707745985290935238668) (lf 112710479093899)) (node (lf 11611234443) (lf 864774695634010128) (lf 11611234443) (lf 11611234443)) (node (lf 1153027620231119024) (lf 112161729380396) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1990891) (lf 882795697320525860) (lf 1990891) (lf 1990891))) (node (node (lf 83418980840614172431630340) (lf 3391821) (lf 9076734914359372414996) (lf 83418980840614172431630340)) (node (lf 1450033) (lf 1008906378532012048) (lf 1450033) (lf 1450033)) (node (lf 44535388872717) (lf 105565330604086) (lf 44535388872717) (lf 44535388872717)) (node (lf 110016382146554406048989228) (lf 1130511270958104632) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 1677893641) (lf 3383707) (lf 9002947946860493013028) (lf 1677893641)) (node (lf 31339772698647) (lf 7896026202248525037592) (lf 31339772698647) (lf 31339772698647)) (node (lf 14295916691) (lf 139654083887216) (lf 14295916691) (lf 14295916691)) (node (lf 132507057856689) (lf 1153059509825962102) (lf 132507057856689) (lf 132507057856689)))) (node (node (node (lf 2617368583) (lf 9445881521099734106302) (lf 9076734907762302648328) (lf 2617368583)) (node (lf 3557138469) (lf 819754099167117364) (lf 9445804923614265196600) (lf 3557138469)) (node (lf 4094074925) (lf 95668115193886) (lf 4094074925) (lf 4094074925)) (node (lf 15101304989) (lf 1130493676355878932) (lf 15101304989) (lf 15101304989))) (node (node (lf 9961448974183116652550) (lf 3277089) (lf 8707601871202370748430) (lf 9961448974183116652550)) (node (lf 90673421238059478307602444) (lf 954848888546885648) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 117111747289221) (lf 7379562416274619760686) (lf 117111747289221) (lf 117111747289221)) (node (lf 16443580645) (lf 1107975676205760539) (lf 16443580645) (lf 16443580645))) (node (node (lf 6641530511650192507012) (lf 3359067) (lf 7231916392896497319958) (lf 6641530511650192507012)) (node (lf 62125695672337) (lf 1144024264971190288) (lf 62125695672337) (lf 62125695672337)) (node (lf 130305886822541) (lf 109964048269376) (lf 130305886822541) (lf 130305886822541)) (node (lf 110621361578709332567834670) (lf 1130517868833275972) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 828746454143238280) (lf 95668450738192) (lf 9076590809066900946982) (lf 828746454143238280)) (node (lf 105015777091751) (lf 8855446045267516456984) (lf 105015777091751) (lf 105015777091751)) (node (lf 134704470204565) (lf 882790748243132424) (lf 134704470204565) (lf 134704470204565)) (node (lf 16577896691) (lf 5534689829625983565832) (lf 16577896691) (lf 16577896691)))) (node (node (node (lf 40133852274697) (lf 17248952513) (lf 6051198665889813790732) (lf 40133852274697)) (node (lf 127005875364007) (lf 1080969471201927232) (lf 8781713142954398154832) (lf 127005875364007)) (node (lf 4228309023) (lf 109961766567966) (lf 4228309023) (lf 4228309023)) (node (lf 17114587351) (lf 1130537656821645332) (lf 17114587351) (lf 17114587351))) (node (node (lf 1140973577) (lf 3457325) (lf 9076861011850404134926) (lf 1140973577)) (node (lf 8707655931444491223180) (lf 1144001175226662928) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 5436416069) (lf 123156980039726) (lf 5436416069) (lf 5436416069)) (node (lf 7986798631) (lf 1130517866820010022) (lf 7986798631) (lf 7986798631))) (node (node (lf 84023517546408279848181766) (lf 3195245) (lf 6494001601647080685604) (lf 84023517546408279848181766)) (node (lf 12148170899) (lf 16107044880) (lf 12148170899) (lf 12148170899)) (node (lf 1826959) (lf 8265096218100487585864) (lf 1826959) (lf 1826959)) (node (lf 1974385) (lf 1130533262801600592) (lf 1974385) (lf 1974385))) (node (node (lf 121506572181645) (lf 954852741401444376) (lf 9445804913718660546598) (lf 121506572181645)) (node (lf 9076653869361651826838) (lf 7084324429206577840156) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14967038103) (lf 698136016963354636) (lf 14967038103) (lf 14967038103)) (node (lf 16443547829) (lf 8707538817509052563464) (lf 16443547829) (lf 16443547829)))))) (node (node (node (node (node (lf 155655) (lf 69826975031351) (lf 6789140484234552836104) (lf 155655)) (node (lf 990895282651873420) (lf 10201096216) (lf 8707691961886615994416) (lf 990895282651873420)) (node (lf 31339772813337) (lf 94568469331996) (lf 31339772813337) (lf 31339772813337)) (node (lf 5839167513) (lf 738675560435449868) (lf 5839167513) (lf 5839167513))) (node (node (lf 110511187370117) (lf 3187075) (lf 8559955859918876213260) (lf 110511187370117)) (node (lf 8486322024707295297670) (lf 13423108168) (lf 9003074085033454960744) (lf 8486322024707295297670)) (node (lf 12953575599) (lf 116558836432926) (lf 12953575599) (lf 12953575599)) (node (lf 1843297) (lf 792718756635082774) (lf 1843297) (lf 1843297))) (node (node (lf 44533509398543) (lf 3457327) (lf 9445408587055846572052) (lf 44533509398543)) (node (lf 26941189316623) (lf 918828887084204048) (lf 26941189316623) (lf 26941189316623)) (node (lf 57729259970569) (lf 7822239241346715402292) (lf 57729259970569) (lf 57729259970569)) (node (lf 16577847527) (lf 1071947981182058534) (lf 16577847527) (lf 16577847527))) (node (node (lf 100615985504407) (lf 3162479) (lf 8707610890496253411364) (lf 100615985504407)) (node (lf 1482805) (lf 7084252369413516525592) (lf 1482805) (lf 1482805)) (node (lf 62127843418185) (lf 123158724870216) (lf 62127843418185) (lf 62127843418185)) (node (lf 70926084202601) (lf 1153059507275825232) (lf 70926084202601) (lf 70926084202601)))) (node (node (node (lf 729663413244969092) (lf 9372058511608756486326) (lf 9445480638052814864392) (lf 729663413244969092)) (node (lf 4362330137) (lf 864780749256523806) (lf 9076734929752535203888) (lf 4362330137)) (node (lf 12953526425) (lf 7379562406379015110684) (lf 12953526425) (lf 12953526425)) (node (lf 778315) (lf 1071941932861472780) (lf 778315) (lf 778315))) (node (node (lf 7453250302387237781643) (lf 3326217) (lf 7231916387398939181068) (lf 7453250302387237781643)) (node (lf 7046733833) (lf 16107462768) (lf 7046733833) (lf 7046733833)) (node (lf 106115691389105) (lf 100067101294636) (lf 106115691389105) (lf 106115691389105)) (node (lf 942183) (lf 747687700647411739) (lf 942183) (lf 942183))) (node (node (lf 14161191059) (lf 3473729) (lf 8707655917696434176020) (lf 14161191059)) (node (lf 131403384971431) (lf 819754091852234768) (lf 131403384971431) (lf 131403384971431)) (node (lf 12175328511995280900106) (lf 9371900851529957670964) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 7449976939) (lf 1062946277337956400) (lf 7449976939) (lf 7449976939))) (node (node (lf 7896026205551422750854) (lf 3162487) (lf 9002839860469435924516) (lf 7896026205551422750854)) (node (lf 134702591025301) (lf 8264925054926368129048) (lf 134702591025301) (lf 134702591025301)) (node (lf 15101206729) (lf 123159530176596) (lf 15101206729) (lf 15101206729)) (node (lf 111225898279995991730552880) (lf 1108015261108060268) (lf 111225898279995991730552880) (lf 111225898279995991730552880)))) (node (node (node (lf 11074117765) (lf 1040507) (lf 9076626821371245559816) (lf 11074117765)) (node (lf 10625756967207314882584) (lf 1080958479508570156) (lf 9002893914660080746552) (lf 10625756967207314882584)) (node (lf 1466539) (lf 8855446047466539712540) (lf 1466539) (lf 1466539)) (node (lf 2056395) (lf 1130511268139532302) (lf 2056395) (lf 2056395))) (node (node (lf 112711552966797) (lf 3211543) (lf 9445777877827245113356) (lf 112711552966797)) (node (lf 1417261) (lf 1080947480969019408) (lf 1417261) (lf 1417261)) (node (lf 1613893) (lf 123156845821996) (lf 1613893) (lf 1613893)) (node (lf 7315726437) (lf 1130517866685792292) (lf 7315726437) (lf 7315726437))) (node (node (lf 99516339626131) (lf 3260753) (lf 6493992586751244533782) (lf 99516339626131)) (node (lf 4362477615) (lf 918839882200645648) (lf 4362477615) (lf 4362477615)) (node (lf 100344827885064449117683724) (lf 8265060179407863906358) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 132507057823917) (lf 1062950677531951160) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 3825410069) (lf 3539327) (lf 9076843009546522525732) (lf 3825410069)) (node (lf 34638307581975) (lf 8855301930079440338968) (lf 34638307581975) (lf 34638307581975)) (node (lf 5704933445) (lf 698139315229851656) (lf 5704933445) (lf 5704933445)) (node (lf 141303419314353) (lf 6493884492663606050824) (lf 141303419314353) (lf 141303419314353)))) (node (node (node (lf 1122439) (lf 70927023743073) (lf 9445777875628221857800) (lf 1122439)) (node (lf 125906229502117) (lf 864791194952532022) (lf 9445669822222513602628) (lf 125906229502117)) (node (lf 12953559197) (lf 7084369466302363254814) (lf 12953559197) (lf 12953559197)) (node (lf 6510338135) (lf 1130504671472320532) (lf 6510338135) (lf 6510338135))) (node (node (lf 10671480971) (lf 3162407) (lf 8781397854696597929998) (lf 10671480971)) (node (lf 103915728511141) (lf 774706000279355408) (lf 103915728511141) (lf 103915728511141)) (node (lf 1026937276696404100) (lf 105564793733166) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 15906676901) (lf 1153011674963247140) (lf 15906676901) (lf 15906676901))) (node (node (lf 7822230220957885309060) (lf 3514795) (lf 7231952421693516349462) (lf 7822230220957885309060)) (node (lf 106114751783085) (lf 13690830864) (lf 106114751783085) (lf 106114751783085)) (node (lf 8707854109071898132620) (lf 117660629778496) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 132507192090799) (lf 1071964473856475204) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 253979) (lf 123156241842192) (lf 8707691956389057855526) (lf 253979)) (node (lf 135802102669463) (lf 6346391615862070296604) (lf 135802102669463) (lf 135802102669463)) (node (lf 9003002017000365523092) (lf 1130531058946473992) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16309182643) (lf 7674512142180183867400) (lf 16309182643) (lf 16309182643))))) (node (node (node (node (lf 548883) (lf 13798700558169410289718) (lf 8707601867903835865096) (lf 548883)) (node (lf 34636696838159) (lf 783715955829489692) (lf 9445561724836340236336) (lf 34636696838159)) (node (lf 4362543157) (lf 8264925057125391384604) (lf 4362543157) (lf 4362543157)) (node (lf 6510256201) (lf 1130494775330652172) (lf 6510256201) (lf 6510256201))) (node (node (lf 900803497552822404) (lf 3260675) (lf 6493992581253686394892) (lf 900803497552822404)) (node (lf 7046750245) (lf 13690830915) (lf 9076870070726705397868) (lf 7046750245)) (node (lf 12819292319) (lf 9371954882630858309662) (lf 12819292319) (lf 12819292319)) (node (lf 141302345490641) (lf 936833944711200790) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 3288473613) (lf 3359031) (lf 7231862348601457147924) (lf 3288473613)) (node (lf 91276186993368266130636814) (lf 1080958476085461008) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 7047028745) (lf 7896071253637961613364) (lf 7047028745) (lf 7047028745)) (node (lf 16577781927) (lf 1153012774474874918) (lf 16577781927) (lf 16577781927))) (node (node (lf 118209782161559) (lf 3285391) (lf 7231916400593078714404) (lf 118209782161559)) (node (lf 31339638464533) (lf 6346391613663047041048) (lf 31339638464533) (lf 31339638464533)) (node (lf 62127843418129) (lf 8265096220299510841420) (lf 62127843418129) (lf 62127843418129)) (node (lf 62129856716849) (lf 1130534363923857512) (lf 62129856716849) (lf 62129856716849)))) (node (node (node (lf 2483101701) (lf 17249001705) (lf 8560081958509419560968) (lf 2483101701)) (node (lf 6510092319) (lf 1008895937332641822) (lf 9003056039848619868208) (lf 6510092319)) (node (lf 516139) (lf 8855301932278463594524) (lf 516139) (lf 516139)) (node (lf 1827037) (lf 1107970729880502284) (lf 1827037) (lf 1827037))) (node (node (lf 42334217707533) (lf 3326221) (lf 9002803818478277361676) (lf 42334217707533)) (node (lf 7046897673) (lf 17046683715) (lf 7046897673) (lf 7046897673)) (node (lf 141300197728441) (lf 7527172396562072010796) (lf 141300197728441) (lf 141300197728441)) (node (lf 1892581) (lf 792723697592205339) (lf 1892581) (lf 1892581))) (node (node (lf 1220629) (lf 3195205) (lf 8560117993903508357140) (lf 1220629)) (node (lf 131403384938639) (lf 1008905279020367888) (lf 131403384938639) (lf 131403384938639)) (node (lf 1925323) (lf 9371954894725486215220) (lf 1925323) (lf 1925323)) (node (lf 9224444023324234301610) (lf 1098975076504469552) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 31337759301653) (lf 3309943) (lf 8707745998485074772004) (lf 31337759301653)) (node (lf 9002857885867424759972) (lf 7084360455804573614104) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 132505178579145) (lf 8855446079352376918102) (lf 132505178579145) (lf 132505178579145)) (node (lf 132507192107217) (lf 1153059509154873452) (lf 132507192107217) (lf 132507192107217)))) (node (node (node (lf 13221798021) (lf 2089087) (lf 8707745983091911983112) (lf 13221798021)) (node (lf 352291) (lf 819750800632234030) (lf 9002947957855609290808) (lf 352291)) (node (lf 2056363) (lf 139648446742556) (lf 2056363) (lf 2056363)) (node (lf 6510321741) (lf 1130533258372415502) (lf 6510321741) (lf 6510321741))) (node (node (lf 918828892453707914) (lf 3391773) (lf 6051207674188580175886) (lf 918828892453707914)) (node (lf 33538393350157) (lf 774704900767711248) (lf 33538393350157) (lf 33538393350157)) (node (lf 97926681079912863791333380) (lf 7822230230848925761582) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7852630117) (lf 1130531060825522212) (lf 7852630117) (lf 7852630117))) (node (node (lf 117108525703317) (lf 3424599) (lf 8560027923010472411158) (lf 117108525703317)) (node (lf 62126769446959) (lf 1080969471201902608) (lf 62126769446959) (lf 62126769446959)) (node (lf 114912724082829) (lf 8855401025763917086774) (lf 114912724082829) (lf 114912724082829)) (node (lf 1080994218401956012) (lf 1098979474550980664) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 3825410057) (lf 83567380201488) (lf 9445831934216913190948) (lf 3825410057)) (node (lf 93696104730989123407855638) (lf 8265042148516679974936) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 7852433429) (lf 1130493675550572552) (lf 7852433429) (lf 7852433429)) (node (lf 8892402629997261095088) (lf 8707493781512778776584) (lf 8892402629997261095088) (lf 8892402629997261095088)))) (node (node (node (lf 11208417415) (lf 1729453182927241280) (lf 9445831918823750402056) (lf 11208417415)) (node (lf 1026915284114751620) (lf 12215148598) (lf 8781713136357328388164) (lf 1026915284114751620)) (node (lf 864795044384964764) (lf 7527136360068471586846) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 6376054815) (lf 1130517865612050452) (lf 6376054815) (lf 6376054815))) (node (node (lf 11745222791) (lf 3309863) (lf 8707655914397899292686) (lf 11745222791)) (node (lf 130304812916909) (lf 864777994168942608) (lf 130304812916909) (lf 130304812916909)) (node (lf 1646727) (lf 9371846805035894243374) (lf 1646727) (lf 1646727)) (node (lf 9003074085041038983332) (lf 1130500274633703462) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 47830836387863) (lf 3260771) (lf 8560172038198548529174) (lf 47830836387863)) (node (lf 105564995961004) (lf 1008923970718318608) (lf 105564995961004) (lf 105564995961004)) (node (lf 16040730827) (lf 131954281152576) (lf 16040730827) (lf 16040730827)) (node (lf 16175194287) (lf 1107993270875504708) (lf 16175194287) (lf 16175194287))) (node (node (lf 1269899) (lf 702645109250031640) (lf 7674728331454972461094) (lf 1269899)) (node (lf 105015642742935) (lf 8264852999531353325596) (lf 105015642742935) (lf 105015642742935)) (node (lf 5839151127) (lf 1130534357481406472) (lf 5839151127) (lf 5839151127)) (node (lf 1675403390463279156) (lf 9445399573259522048008) (lf 1675403390463279156) (lf 1675403390463279156))))) (node (node (node (node (lf 1204357) (lf 16577880247) (lf 6494001586253917896712) (lf 1204357)) (node (lf 999903581552459926) (lf 954852741669879836) (lf 8781532981377116962864) (lf 999903581552459926)) (node (lf 101717107974297) (lf 7822230220953321111580) (lf 101717107974297) (lf 101717107974297)) (node (lf 1549291054145634376) (lf 882790748511567884) (lf 1549291054145634376) (lf 1549291054145634376))) (node (node (lf 1006739467) (lf 3350935) (lf 8560027917512914272268) (lf 1006739467)) (node (lf 3825524745) (lf 14227767363) (lf 3825524745) (lf 3825524745)) (node (lf 17114325151) (lf 7527055302971760164908) (lf 17114325151) (lf 17114325151)) (node (lf 140752589668572) (lf 1062934734277804054) (lf 140752589668572) (lf 140752589668572))) (node (node (lf 5435957257) (lf 3359035) (lf 6494001592850987663380) (lf 5435957257)) (node (lf 91277957943850287122137102) (lf 819750793317302288) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 15638077641) (lf 9371810779537410097204) (lf 15638077641) (lf 15638077641)) (node (lf 13282160193960349040712) (lf 882802294390292528) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 118208171532423) (lf 3408241) (lf 8781442902787499622436) (lf 118208171532423)) (node (lf 93089501971846011145191444) (lf 7895918115857467949080) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 62128917192721) (lf 8855446073854818779212) (lf 62128917192721) (lf 62128917192721)) (node (lf 70926084186193) (lf 1130538761970434152) (lf 70926084186193) (lf 70926084186193)))) (node (node (node (lf 2483200005) (lf 17248985273) (lf 9076590792574226530312) (lf 2483200005)) (node (lf 4362313745) (lf 783720904101576748) (lf 9003074054247129382960) (lf 4362313745)) (node (lf 1548467) (lf 109961632350236) (lf 1548467) (lf 1548467)) (node (lf 1810587) (lf 738675560569667598) (lf 1810587) (lf 1810587))) (node (node (lf 81000834017446539126980612) (lf 3326223) (lf 9002839847275296391180) (lf 81000834017446539126980612)) (node (lf 1400875) (lf 783709901133381648) (lf 1400875) (lf 1400875)) (node (lf 9445602264933595545776) (lf 7896125292435443646508) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1925351) (lf 828752501791981604) (lf 1925351) (lf 1925351))) (node (node (lf 83417800140907063963435012) (lf 3342661) (lf 7674728321559367811092) (lf 83417800140907063963435012)) (node (lf 8781505959783715651726) (lf 864791188308672528) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 59928551710733) (lf 7527136373262611120182) (lf 59928551710733) (lf 59928551710733)) (node (lf 62129722466349) (lf 1153018272033013808) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 31337759301641) (lf 3219847) (lf 8560226089090658467876) (lf 31337759301641)) (node (lf 9002857885867424645268) (lf 98966247473176) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 5839167571) (lf 139652339056726) (lf 5839167571) (lf 5839167571)) (node (lf 141303419363505) (lf 1130538762373087342) (lf 141303419363505) (lf 141303419363505)))) (node (node (node (lf 1543577607) (lf 115457138711704186097745982) (lf 8560226073697495678984) (lf 1543577607)) (node (lf 1400995) (lf 1080959579020197934) (lf 9003074058645175894072) (lf 1400995)) (node (lf 4362575925) (lf 8855211861385427648542) (lf 4362575925) (lf 4362575925)) (node (lf 6241755165) (lf 1130537656418992142) (lf 6241755165) (lf 6241755165))) (node (node (lf 25840603766799) (lf 3473695) (lf 7231862345302922264590) (lf 25840603766799)) (node (lf 90673421238059478307651620) (lf 864776894657298448) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 125908377215173) (lf 7896026214343152943150) (lf 125908377215173) (lf 125908377215173)) (node (lf 7852564517) (lf 1071946879522947108) (lf 7852564517) (lf 7852564517))) (node (node (lf 99516339626117) (lf 3277145) (lf 6494001593950499291158) (lf 99516339626117)) (node (lf 7583703085) (lf 1008916274136809488) (lf 7583703085) (lf 7583703085)) (node (lf 114912724033677) (lf 9371954895824997842998) (lf 114912724033677) (lf 114912724033677)) (node (lf 69826572574827) (lf 1153022668267544632) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 101715094446217) (lf 86865915133968) (lf 8560081975002093977638) (lf 101715094446217)) (node (lf 101717107957927) (lf 116558433779736) (lf 101717107957927) (lf 101717107957927)) (node (lf 134704470319253) (lf 1130500272620437512) (lf 134704470319253) (lf 134704470319253)) (node (lf 1990771) (lf 6493893499862860808200) (lf 1990771) (lf 1990771)))) (node (node (node (lf 4899020807) (lf 141304358904001) (lf 7674485122781442850828) (lf 4899020807)) (node (lf 3691372583) (lf 918839882200670272) (lf 8707908152260916215888) (lf 3691372583)) (node (lf 4362592287) (lf 105563719991326) (lf 4362592287) (lf 4362592287)) (node (lf 17114603743) (lf 1130533258775068692) (lf 17114603743) (lf 17114603743))) (node (node (lf 1140973581) (lf 3375405) (lf 9445561706144642564110) (lf 1140973581)) (node (lf 130304812884109) (lf 1008893184392282128) (lf 130304812884109) (lf 130304812884109)) (node (lf 1761415) (lf 116559910174766) (lf 1761415) (lf 1761415)) (node (lf 7047274535) (lf 882796796832153638) (lf 7047274535) (lf 7047274535))) (node (node (lf 84022336846697872777953286) (lf 3260777) (lf 8707908120375079010326) (lf 84022336846697872777953286)) (node (lf 131954281685164) (lf 1080987063388209168) (lf 131954281685164) (lf 131954281685164)) (node (lf 16040730767) (lf 8855355999663247949896) (lf 16040730767) (lf 16040730767)) (node (lf 16040911023) (lf 1044949473161969744) (lf 16040911023) (lf 16040911023))) (node (node (lf 6241361941) (lf 864780748853870616) (lf 9076843010646034153510) (lf 6241361941)) (node (lf 9076653869361651925158) (lf 6420241642551826022428) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16577650899) (lf 1130538755527983112) (lf 16577650899) (lf 16577650899)) (node (lf 16443662549) (lf 7231799291609604079624) (lf 16443662549) (lf 16443662549))))) (node (node (node (node (lf 1335431) (lf 16577781975) (lf 8560036922513145774088) (lf 1335431)) (node (lf 2080612369) (lf 10469531676) (lf 8560226095687728234544) (lf 2080612369)) (node (lf 12416639129) (lf 7822239228152575868956) (lf 12416639129) (lf 12416639129)) (node (lf 1549291054011318296) (lf 1044920335097200652) (lf 1549291054011318296) (lf 1549291054011318296))) (node (node (lf 11476770955) (lf 3178761) (lf 6789149493632830849036) (lf 11476770955)) (node (lf 3288637449) (lf 1144031961552699427) (lf 3288637449) (lf 3288637449)) (node (lf 70922862534705) (lf 7822230229749414133804) (lf 70922862534705) (lf 70922862534705)) (node (lf 843877) (lf 1130537656955863062) (lf 843877) (lf 843877))) (node (node (lf 1204243) (lf 3506491) (lf 6789194534027151147028) (lf 1204243)) (node (lf 131403519221927) (lf 1008901980485435408) (lf 131403519221927) (lf 131403519221927)) (node (lf 114912455598217) (lf 8265060178308352278580) (lf 114912455598217) (lf 114912455598217)) (node (lf 15638241481) (lf 1044931880975925296) (lf 15638241481) (lf 15638241481))) (node (node (lf 7895918115861830975622) (lf 3195253) (lf 7231952429390097743908) (lf 7895918115861830975622)) (node (lf 134702322573477) (lf 7895981166252251250712) (lf 134702322573477) (lf 134702322573477)) (node (lf 12396716473473078722576) (lf 139651667968076) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 70926083956785) (lf 1130534364192292972) (lf 70926083956785) (lf 70926083956785)))) (node (node (node (lf 10000343173) (lf 140753999134904) (lf 8560117987306438590472) (lf 10000343173)) (node (lf 6509764625) (lf 918828892922937388) (lf 9445840948013237714992) (lf 6509764625)) (node (lf 1564851) (lf 8265096193911231774748) (lf 1564851) (lf 1564851)) (node (lf 1826971) (lf 792718756098211854) (lf 1826971) (lf 1826971))) (node (node (lf 112711552835723) (lf 3195157) (lf 8560226075896518934540) (lf 112711552835723)) (node (lf 15772000427) (lf 900803493189845008) (lf 15772000427) (lf 15772000427)) (node (lf 1153027620096901296) (lf 7896161321232462676012) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 1925283) (lf 1130511269615927332) (lf 1925283) (lf 1925283))) (node (node (lf 83418980840616371656237060) (lf 3539277) (lf 8707908119275567382548) (lf 83418980840616371656237060)) (node (lf 3288719405) (lf 1080963973643681808) (lf 3288719405) (lf 3288719405)) (node (lf 59928820162573) (lf 9371810780636921724982) (lf 59928820162573) (lf 59928820162573)) (node (lf 13429720636300764741676) (lf 936849887965347896) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 3825410069) (lf 3408255) (lf 9076734923155465437220) (lf 3825410069)) (node (lf 65424767508519) (lf 8264961083723387158552) (lf 65424767508519) (lf 65424767508519)) (node (lf 16309215443) (lf 698134917183275016) (lf 16309215443) (lf 16309215443)) (node (lf 141303419347153) (lf 5239505895649074839560) (lf 141303419347153) (lf 141303419347153)))) (node (node (node (lf 2617434119) (lf 9445881521099733975230) (lf 9445669789237164769288) (lf 2617434119)) (node (lf 3020201989) (lf 864790095440904244) (lf 9445831945212029468728) (lf 3020201989)) (node (lf 4094074909) (lf 7084360459103108497438) (lf 4094074909) (lf 4094074909)) (node (lf 14832804045) (lf 747682760227078164) (lf 14832804045) (lf 14832804045))) (node (node (lf 9961448981879765196810) (lf 3326241) (lf 8781388847497343172622) (lf 9961448981879765196810)) (node (lf 97318390292645) (lf 1008892084880637968) (lf 97318390292645) (lf 97318390292645)) (node (lf 125907840311429) (lf 7527136368864564609070) (lf 125907840311429) (lf 125907840311429)) (node (lf 15638241477) (lf 1107975678689460260) (lf 15638241477) (lf 15638241477))) (node (node (lf 7822122132367603810436) (lf 3391835) (lf 7674638250666331865110) (lf 7822122132367603810436)) (node (lf 4362477585) (lf 954875276826345488) (lf 4362477585) (lf 4362477585)) (node (lf 130306960629901) (lf 7822338327135587500096) (lf 130306960629901) (lf 130306960629901)) (node (lf 13503521126143666995246) (lf 1044942876092203076) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 101165338640520) (lf 98966985670672) (lf 9445525690541763067942) (lf 101165338640520)) (node (lf 105015777091735) (lf 123155503644696) (lf 105015777091735) (lf 105015777091735)) (node (lf 1098999269653364932) (lf 1130511267736879112) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 16443662547) (lf 6051198663690790535176) (lf 16443662547) (lf 16443662547)))) (node (node (node (lf 4899086345) (lf 17248821441) (lf 6493920523659648335884) (lf 4899086345)) (node (lf 819750800901554310) (lf 12886237248) (lf 9076861048134287851600) (lf 819750800901554310)) (node (lf 8523341879) (lf 8265060166213724373022) (lf 8523341879) (lf 8523341879)) (node (lf 14967038111) (lf 1107970730417373204) (lf 14967038111) (lf 14967038111))) (node (node (lf 26939175854089) (lf 3522861) (lf 9445804900524521013262) (lf 26939175854089)) (node (lf 8707709976289488486540) (lf 783720896249823248) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 57729796874309) (lf 9371954891426951331886) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040927463) (lf 1044926383417786406) (lf 16040927463) (lf 16040927463))) (node (node (lf 87421443301523) (lf 3244397) (lf 6789149506826970382372) (lf 87421443301523)) (node (lf 16308936883) (lf 1144046255204073488) (lf 16308936883) (lf 16308936883)) (node (lf 1958031) (lf 8855392028460266979400) (lf 1958031) (lf 1958031)) (node (lf 62129856946281) (lf 1130534362313244752) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 121508719730837) (lf 1008895936929988632) (lf 9445831935316424818726) (lf 121508719730837)) (node (lf 9076653868811560468630) (lf 7527046286976412385308) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16577650839) (lf 698139315498287116) (lf 16577650839) (lf 16577650839)) (node (lf 16443416757) (lf 9076473698983914684424) (lf 16443416757) (lf 16443416757)))))) (node (node (node (node (node (lf 548871) (lf 13798732086116386390102) (lf 7231862342004387381256) (lf 548871)) (node (lf 8117414155484147122316) (lf 1143997876692082712) (lf 8781478938181588418608) (lf 8117414155484147122316)) (node (lf 4362543159) (lf 6715398554930970476572) (lf 4362543159) (lf 4362543159)) (node (lf 6510272585) (lf 738667312957390860) (lf 6510272585) (lf 6510272585))) (node (node (lf 83572078723204) (lf 3195139) (lf 8781316788803793485836) (lf 83572078723204)) (node (lf 3288653861) (lf 13422362691) (lf 9076861061328427384936) (lf 3288653861)) (node (lf 12953575583) (lf 117658348077086) (lf 12953575583) (lf 12953575583)) (node (lf 8657838161) (lf 828747553654112278) (lf 8657838161) (lf 8657838161))) (node (node (lf 1140957193) (lf 3506479) (lf 6125057704176870785044) (lf 1140957193)) (node (lf 61026184060967) (lf 954857684640038928) (lf 61026184060967) (lf 61026184060967)) (node (lf 7047094345) (lf 8264961099116549947444) (lf 7047094345) (lf 7047094345)) (node (lf 1958119) (lf 1130534359494672422) (lf 1958119) (lf 1958119))) (node (node (lf 118208171548823) (lf 3211631) (lf 9002758795676143108132) (lf 118208171548823)) (node (lf 31339638579237) (lf 7379400274593406222360) (lf 31339638579237) (lf 31339638579237)) (node (lf 44535388905489) (lf 9371954905720602493000) (lf 44535388905489) (lf 44535388905489)) (node (lf 62129856913489) (lf 1062977065811017832) (lf 62129856913489) (lf 62129856913489)))) (node (node (node (lf 1089541) (lf 17249001717) (lf 6789194527430081380360) (lf 1089541)) (node (lf 6509813785) (lf 864777994370547742) (lf 9445669811227397324848) (lf 6509813785)) (node (lf 864792845495992472) (lf 7527136358968959959068) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 778267) (lf 1130534357749841932) (lf 778267) (lf 778267))) (node (node (lf 1155085) (lf 3178765) (lf 7674638245168773726220) (lf 1155085)) (node (lf 3825606665) (lf 16107044931) (lf 3825606665) (lf 3825606665)) (node (lf 141300197744825) (lf 8265006130714777223212) (lf 141300197744825) (lf 141300197744825)) (node (lf 942187) (lf 747687708499165220) (lf 942187) (lf 942187))) (node (node (lf 12013723795) (lf 3522881) (lf 9445525680646158417940) (lf 12013723795)) (node (lf 131403384971407) (lf 864790088797028368) (lf 131403384971407) (lf 131403384971407)) (node (lf 1679563) (lf 117659824472116) (lf 1679563) (lf 1679563)) (node (lf 16040960235) (lf 1130533260654116912) (lf 16040960235) (lf 16040960235))) (node (node (lf 1253401) (lf 3211639) (lf 9445561718239270469668) (lf 1253401)) (node (lf 103915996881045) (lf 8855220865286147522584) (lf 103915996881045) (lf 103915996881045)) (node (lf 16174948553) (lf 9371954912317672259668) (lf 16174948553) (lf 16174948553)) (node (lf 111225898279994892218925104) (lf 1108015258960576620) (lf 111225898279994892218925104) (lf 111225898279994892218925104)))) (node (node (node (lf 13221601413) (lf 2089211) (lf 9445561702846107680776) (lf 13221601413)) (node (lf 10625756967207314849808) (lf 11544059948) (lf 9445615772429915291704) (lf 10625756967207314849808)) (node (lf 1466523) (lf 123155772080156) (lf 1466523) (lf 1466523)) (node (lf 1663131) (lf 1044920335231418382) (lf 1663131) (lf 1663131))) (node (node (lf 774704907278172292) (lf 3277079) (lf 8781713105571002810380) (lf 774704907278172292)) (node (lf 26941055131661) (lf 10200743952) (lf 26941055131661) (lf 26941055131661)) (node (lf 46734412161093) (lf 9371954890327439704108) (lf 46734412161093) (lf 46734412161093)) (node (lf 7852597349) (lf 1044925280483049499) (lf 7852597349) (lf 7852597349))) (node (node (lf 117108525670547) (lf 3293521) (lf 6789140491931134230550) (lf 117108525670547)) (node (lf 3288719377) (lf 954868679756480528) (lf 3288719377) (lf 3288719377)) (node (lf 100344827939109294114947084) (lf 112162400469046) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 132507057627309) (lf 1130533261190987832) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 3825410057) (lf 3342721) (lf 9445777891021384646692) (lf 3825410057)) (node (lf 65424633159703) (lf 105563317338136) (lf 65424633159703) (lf 65424633159703)) (node (lf 6241820741) (lf 1130484879457419272) (lf 6241820741) (lf 6241820741)) (node (lf 132506789224625) (lf 6789032397843495747592) (lf 132506789224625) (lf 132506789224625)))) (node (node (node (lf 10134610055) (lf 70927023743041) (lf 9003074032256896827400) (lf 10134610055)) (node (lf 125905692565637) (lf 900819985864613942) (lf 8707908145663846449220) (lf 125905692565637)) (node (lf 12685058221) (lf 8264961087021922041886) (lf 12685058221) (lf 12685058221)) (node (lf 8523620447) (lf 882790749048438804) (lf 8523620447) (lf 8523620447))) (node (node (lf 11745222795) (lf 3211559) (lf 9445480641351349747726) (lf 11745222795)) (node (lf 97318390243469) (lf 783713199668314128) (lf 97318390243469) (lf 97318390243469)) (node (lf 1026937276964839556) (lf 9371810776238875213870) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 16443547845) (lf 1153059504323035172) (lf 16443547845) (lf 16443547845))) (node (node (lf 1237015) (lf 3162467) (lf 8707691947592964833302) (lf 1237015)) (node (lf 132503030849709) (lf 1144026463994478608) (lf 132503030849709) (lf 132503030849709)) (node (lf 8707854107422429315212) (lf 8855446067257749012544) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16175194343) (lf 1130534361507938372) (lf 16175194343) (lf 16175194343))) (node (node (lf 1286299) (lf 1335312) (lf 8781478932684030279718) (lf 1286299)) (node (lf 100617327796375) (lf 7084261378811794538524) (lf 100617327796375) (lf 100617327796375)) (node (lf 1098999269653250196) (lf 1062934733338279944) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 9224480056519836713138) (lf 8559955857719852957704) (lf 9224480056519836713138) (lf 9224480056519836713138))))) (node (node (node (node (lf 77978150488493595035746308) (lf 13798732086115580952630) (lf 8781388844198808289288) (lf 77978150488493595035746308)) (node (lf 86441664369572064459407374) (lf 819744752848519196) (lf 7674728336952530599984) (lf 86441664369572064459407374)) (node (lf 3825639449) (lf 95667980976156) (lf 3825639449) (lf 3825639449)) (node (lf 6510256153) (lf 792718755963994124) (lf 6510256153) (lf 6510256153))) (node (node (lf 109961364447366) (lf 3285391) (lf 6789140486433576091660) (lf 109961364447366)) (node (lf 3825606695) (lf 963886874261880867) (lf 9076897092324469669996) (lf 3825606695)) (node (lf 17114325175) (lf 131951999451166) (lf 17114325175) (lf 17114325175)) (node (lf 141302345474257) (lf 1130517865746268182) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 5435957261) (lf 3408183) (lf 7674584206371291693076) (lf 5435957261)) (node (lf 91277957943850287122169894) (lf 11543085072) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 14027399365) (lf 8265006135112823734324) (lf 14027399365) (lf 14027399365)) (node (lf 1892519) (lf 1153059504457252902) (lf 1892519) (lf 1892519))) (node (node (lf 100615985488019) (lf 3309935) (lf 7674638258362913259556) (lf 100615985488019)) (node (lf 64325255864357) (lf 7084261376612771282968) (lf 64325255864357) (lf 64325255864357)) (node (lf 62128917192777) (lf 8855392030659290234956) (lf 62128917192777) (lf 62128917192777)) (node (lf 70926084186217) (lf 1099005862830047336) (lf 70926084186217) (lf 70926084186217)))) (node (node (node (lf 4630585349) (lf 17249001657) (lf 8707655911099364409352) (lf 4630585349)) (node (lf 1946361873) (lf 10940039198) (lf 9076843016143592292400) (lf 1946361873)) (node (lf 417835) (lf 105563585773596) (lf 417835) (lf 417835)) (node (lf 1810643) (lf 1153006726154289164) (lf 1810643) (lf 1810643))) (node (node (lf 42334217805837) (lf 3162383) (lf 7231952416195958210572) (lf 42334217805837)) (node (lf 10920940892388130586632) (lf 702645106632753168) (lf 10920940892388130586632) (lf 10920940892388130586632)) (node (lf 141300197728433) (lf 7822320301741961707564) (lf 141300197728433) (lf 141300197728433)) (node (lf 1925349) (lf 792723704772952100) (lf 1925349) (lf 1925349))) (node (node (lf 46731190509587) (lf 3227973) (lf 8707691946493453205524) (lf 46731190509587)) (node (lf 7010555477762724118670) (lf 1080962874132037648) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1663115) (lf 131953475846196) (lf 1663115) (lf 1663115)) (node (lf 1941613) (lf 1130537658700693552) (lf 1941613) (lf 1941613))) (node (node (lf 1677910037) (lf 3342711) (lf 8781532974780047196196) (lf 1677910037)) (node (lf 9002857885867424759956) (lf 7379508360984463310872) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 132506252353741) (lf 123159664394326) (lf 132506252353741) (lf 132506252353741)) (node (lf 141303419363561) (lf 1099009161364930670) (lf 141303419363561) (lf 141303419363561)))) (node (node (node (lf 7231862348606289805445) (lf 70927023792239) (lf 9002893888271801679880) (lf 7231862348606289805445)) (node (lf 417827) (lf 864786796906020910) (lf 9445669815625443835960) (lf 417827)) (node (lf 2056347) (lf 6420241643651337650206) (lf 2056347) (lf 2056347)) (node (lf 6510321693) (lf 1071941932995690510) (lf 6510321693) (lf 6510321693))) (node (node (lf 7527046286980775231620) (lf 3473693) (lf 6125057700878335901710) (lf 7527046286980775231620)) (node (lf 59926672416781) (lf 783712100156669968) (lf 59926672416781) (lf 59926672416781)) (node (lf 97926681115941660810297348) (lf 8264952088618760306734) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7315693637) (lf 1062939682415673380) (lf 7315693637) (lf 7315693637))) (node (node (lf 99516071190661) (lf 3178841) (lf 8781388851895389683734) (lf 99516071190661)) (node (lf 62125695688721) (lf 12885426192) (lf 62125695688721) (lf 62125695688721)) (node (lf 130305886871749) (lf 117659958689846) (lf 130305886871749) (lf 130305886871749)) (node (lf 1067481769849749676) (lf 1130537659237564472) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 84122774184073) (lf 89620666875920) (lf 6789194543922755797030) (lf 84122774184073)) (node (lf 93696104703966975552176150) (lf 109961363914776) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 64327135043605) (lf 747682759421771784) (lf 64327135043605) (lf 64327135043605)) (node (lf 9445818464107209818288) (lf 9445363544462503018504) (lf 9445818464107209818288) (lf 9445818464107209818288)))) (node (node (node (lf 1237127) (lf 17249067249) (lf 9445840926023005159432) (lf 1237127)) (node (lf 1026919682161262724) (lf 900825489529700416) (lf 9076861041537218084932) (lf 1026919682161262724)) (node (lf 1564735) (lf 7822284265248361283614) (lf 1564735) (lf 1564735)) (node (lf 8523603999) (lf 1044920335634071572) (lf 8523603999) (lf 8523603999))) (node (node (lf 11745353871) (lf 3375401) (lf 9445525677347623534606) (lf 11745353871)) (node (lf 130304007577741) (lf 918821190502694928) (lf 130304007577741) (lf 130304007577741)) (node (lf 14430052487) (lf 7822338317239982850094) (lf 14430052487) (lf 14430052487)) (node (lf 1892455) (lf 828753601303609382) (lf 1892455) (lf 1892455))) (node (node (lf 47832447000599) (lf 3178857) (lf 8707745990788493377558) (lf 47832447000599)) (node (lf 131953275027628) (lf 1080981565829988368) (lf 131953275027628) (lf 131953275027628)) (node (lf 1827025) (lf 139650862661696) (lf 1827025) (lf 1827025)) (node (lf 17114718443) (lf 1130538759554515012) (lf 17114718443) (lf 17114718443))) (node (node (lf 1286173) (lf 734173610880778264) (lf 8560172046994641551398) (lf 1286173)) (node (lf 135802505322663) (lf 8855148809891132719132) (lf 135802505322663) (lf 135802505322663)) (node (lf 6376054807) (lf 1098963530357309448) (lf 6376054807) (lf 6376054807)) (node (lf 1675403390463148084) (lf 6124994647185017716744) (lf 1675403390463148084) (lf 1675403390463148084))))) (node (node (node (node (lf 1335429) (lf 17114783975) (lf 6789149491433807593480) (lf 1335429)) (node (lf 999903581552459918) (lf 963856087935901724) (lf 9002893910262034235440) (lf 999903581552459918)) (node (lf 12416639157) (lf 8264952078723155656732) (lf 12416639157) (lf 12416639157)) (node (lf 1549291054145634328) (lf 1130511268005314572) (lf 1549291054145634328) (lf 1549291054145634328))) (node (node (lf 2885804043) (lf 3449251) (lf 8707601870102859120652) (lf 2885804043)) (node (lf 7046897703) (lf 1008923975214694486) (lf 7046897703) (lf 7046897703)) (node (lf 9371810785588483047582) (lf 8264925065921484406828) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 1153045214564942032) (lf 1130533258909286422) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 44533509398537) (lf 3391803) (lf 6789149498030877360148) (lf 44533509398537)) (node (lf 97318524510375) (lf 864786790262095888) (lf 97318524510375) (lf 97318524510375)) (node (lf 14027399305) (lf 7822320306140008218676) (lf 14027399305) (lf 14027399305)) (node (lf 16175145191) (lf 1130511270421233712) (lf 16175145191) (lf 16175145191))) (node (node (lf 118209782210711) (lf 3457393) (lf 9002803831672416895012) (lf 118209782210711)) (node (lf 93091568025198314593337380) (lf 8264852997332330070040) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 12396716473473078755400) (lf 123158993305676) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 62129722499121) (lf 1153049058358591592) (lf 62129722499121) (lf 62129722499121)))) (node (node (node (lf 4630683653) (lf 16443580601) (lf 9445525674049088651272) (lf 4630683653)) (node (lf 6509797393) (lf 810742501865848876) (lf 9076861030542101807152) (lf 6509797393)) (node (lf 1548459) (lf 7822338307344378200092) (lf 1548459) (lf 1548459)) (node (lf 1827027) (lf 1130493675953225742) (lf 1827027) (lf 1827027))) (node (node (lf 81000834017453136398098436) (lf 3457297) (lf 9445561705045130936332) (lf 81000834017453136398098436)) (node (lf 3154485291) (lf 810731499300257808) (lf 3154485291) (lf 3154485291)) (node (lf 1153027620231151800) (lf 8265060173910305767468) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1990887) (lf 828752499644497956) (lf 1990887) (lf 1990887))) (node (node (lf 83418980732527781374738436) (lf 3162443) (lf 8560172037099036901396) (lf 83418980732527781374738436)) (node (lf 8781505959783715618958) (lf 900819985864507408) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 51132727140421) (lf 7822284278442500816950) (lf 51132727140421) (lf 51132727140421)) (node (lf 13429734148749317144652) (lf 1153059505128341552) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 1677910025) (lf 3416479) (lf 8707800041680603316260) (lf 1677910025)) (node (lf 1499191) (lf 7084369463003828371480) (lf 1499191) (lf 1499191)) (node (lf 14430150867) (lf 131956428636256) (lf 14430150867) (lf 14430150867)) (node (lf 141303419347177) (lf 1153059509289091182) (lf 141303419347177) (lf 141303419347177)))) (node (node (node (lf 2617319431) (lf 115457101795695841518534718) (lf 8707800026287440527368) (lf 2617319431)) (node (lf 1466531) (lf 11678277678) (lf 9076861034940148318264) (lf 1466531)) (node (lf 4362575917) (lf 94568603549726) (lf 4362575917) (lf 4362575917)) (node (lf 15101305045) (lf 698140415546802196) (lf 15101305045) (lf 15101305045))) (node (node (lf 81604190059559036492267526) (lf 3490079) (lf 7674584203072756809742) (lf 81604190059559036492267526)) (node (lf 90673421184014633310388236) (lf 900805692213133328) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 117111478853765) (lf 100067235512366) (lf 117111478853765) (lf 117111478853765)) (node (lf 6778560549) (lf 1130534359360454692) (lf 6778560549) (lf 6778560549))) (node (node (lf 117108525670533) (lf 3293529) (lf 8560036930209727168534) (lf 117108525670533)) (node (lf 35737416605713) (lf 1080973869248479248) (lf 35737416605713) (lf 35737416605713)) (node (lf 130306155323533) (lf 131953610063926) (lf 130306155323533) (lf 130306155323533)) (node (lf 69826572574767) (lf 1153059505665212472) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 84122707067016) (lf 94568939094032) (lf 8707655927592038826022) (lf 84122707067016)) (node (lf 101717107957911) (lf 8855401009271242670104) (lf 101717107957911) (lf 101717107957911)) (node (lf 134705007206597) (lf 828747552714588168) (lf 134705007206597) (lf 134705007206597)) (node (lf 7986913395) (lf 7674485120582419595272) (lf 7986913395) (lf 7986913395)))) (node (node (node (lf 1140924421) (lf 141304358772929) (lf 8707502790911056789516) (lf 1140924421)) (node (lf 88859811120685952352403462) (lf 954868685058244672) (lf 8781695128555888640080) (lf 88859811120685952352403462)) (node (lf 8523358271) (lf 9371810767442782191646) (lf 8523358271) (lf 8523358271)) (node (lf 15101321375) (lf 1071941933398343700) (lf 15101321375) (lf 15101321375))) (node (node (lf 26939175854093) (lf 3391789) (lf 8707745986390446866446) (lf 26939175854093)) (node (lf 6936768500368374268044) (lf 1080950779503951888) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 126458200129670) (lf 117659421818926) (lf 126458200129670) (lf 126458200129670)) (node (lf 7986864231) (lf 1130511269750145062) (lf 7986864231) (lf 7986864231))) (node (node (lf 84023517438318590189256710) (lf 3309929) (lf 9445777883324803252246) (lf 84023517438318590189256710)) (node (lf 3691421747) (lf 15033171984) (lf 3691421747) (lf 3691421747)) (node (lf 1663119) (lf 112163608428616) (lf 1663119) (lf 1663119)) (node (lf 17114718383) (lf 1130531063778312272) (lf 17114718383) (lf 17114718383))) (node (node (lf 85837127663780156267462668) (lf 864774695835664408) (lf 9445777892120896274470) (lf 85837127663780156267462668)) (node (lf 9076653869361651925142) (lf 6641602571436743295004) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14430134423) (lf 1153006725885853704) (lf 14430134423) (lf 14430134423)) (node (lf 16443662517) (lf 7674521149379438624776) (lf 16443662517) (lf 16443662517))))) (node (node (node (node (lf 1204363) (lf 16577781943) (lf 8707610875103090622472) (lf 1204363)) (node (lf 4362330141) (lf 1144000075715338268) (lf 8707800048277673082928) (lf 4362330141)) (node (lf 106115288703129) (lf 8264961085922410414108) (lf 106115288703129) (lf 106115288703129)) (node (lf 778333) (lf 1130531059214909452) (lf 778333) (lf 778333))) (node (node (lf 13624254603) (lf 3211529) (lf 7674593209172499939340) (lf 13624254603)) (node (lf 7046832165) (lf 15033720928) (lf 7046832165) (lf 7046832165)) (node (lf 8657575993) (lf 7896017206044386557996) (lf 8657575993) (lf 8657575993)) (node (lf 876645) (lf 1107970730551590934) (lf 876645) (lf 876645))) (node (node (lf 1543675923) (lf 3522875) (lf 7231916391796985692180) (lf 1543675923)) (node (lf 105015240155279) (lf 1080959575597105168) (lf 105015240155279) (lf 105015240155279)) (node (lf 128106595131529) (lf 112162266251316) (lf 128106595131529) (lf 128106595131529)) (node (lf 16175145161) (lf 1130531061630828592) (lf 16175145161) (lf 16175145161))) (node (node (lf 7896026205551489900690) (lf 3277173) (lf 7674674287159932289060) (lf 7896026205551489900690)) (node (lf 103916265447589) (lf 8264916047727113371672) (lf 103916265447589) (lf 103916265447589)) (node (lf 14027432137) (lf 8265105231896812109908) (lf 14027432137) (lf 14027432137)) (node (lf 111225898279995991999184944) (lf 1099008061853302892) (lf 111225898279995991999184944) (lf 111225898279995991999184944)))) (node (node (node (lf 11074084997) (lf 135256306679992) (lf 8707691939896383438856) (lf 11074084997)) (node (lf 6510092313) (lf 963864884028997667) (lf 7674728341350577111096) (lf 6510092313)) (node (lf 1564843) (lf 8855392004271011168284) (lf 1564843) (lf 1564843)) (node (lf 1728715) (lf 1130500273023090702) (lf 1728715) (lf 1728715))) (node (node (lf 95118293049477) (lf 3277077) (lf 8707800028486463782924) (lf 95118293049477)) (node (lf 11745452171) (lf 918817891967762448) (lf 11745452171) (lf 11745452171)) (node (lf 565315) (lf 116559775957036) (lf 565315) (lf 565315)) (node (lf 1990819) (lf 936838887815544859) (lf 1990819) (lf 1990819))) (node (node (lf 86321931657363) (lf 3178833) (lf 9445777882225291624468) (lf 86321931657363)) (node (lf 35737416622125) (lf 12214255632) (lf 35737416622125) (lf 35737416622125)) (node (lf 59928551661581) (lf 7896107283534492270646) (lf 59928551661581) (lf 59928551661581)) (node (lf 132507057873101) (lf 1130517868027969592) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 204821) (lf 3441023) (lf 9445669804630327558180) (lf 204821)) (node (lf 65424767508503) (lf 100065759117336) (lf 65424767508503) (lf 65424767508503)) (node (lf 14430134419) (lf 1130480481410842632) (lf 14430134419) (lf 14430134419)) (node (lf 141303419347121) (lf 5460866824533992112136) (lf 141303419347121) (lf 141303419347121)))) (node (node (node (lf 9597689991) (lf 9445881521099197104318) (lf 8707908112678497615880) (lf 9597689991)) (node (lf 3557072901) (lf 954862087988478004) (lf 8560226106682844512324) (lf 3557072901)) (node (lf 4094009373) (lf 7822230222052832739358) (lf 4094009373) (lf 4094009373)) (node (lf 14832803997) (lf 1130494775867523092) (lf 14832803997) (lf 14832803997))) (node (node (lf 9961448981879765196806) (lf 3195173) (lf 9076536752677232869390) (lf 9961448981879765196806)) (node (lf 97318390292621) (lf 1080949679992307728) (lf 97318390292621) (lf 97318390292621)) (node (lf 1026937276964864197) (lf 7822284274044454305838) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 15638241445) (lf 1107975676541976612) (lf 15638241445) (lf 15638241445))) (node (node (lf 7822230220957885309074) (lf 3440987) (lf 9002803823975835500566) (lf 7822230220957885309074)) (node (lf 7583834161) (lf 963882476215304208) (lf 7583834161) (lf 7583834161)) (node (lf 8707854109071898132676) (lf 112163071557696) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 13503584177088541540398) (lf 1130531062973005892) (lf 13503584177088541540398) (lf 13503584177088541540398))) (node (node (lf 101165338624136) (lf 105564055535632) (lf 7231952430489609371686) (lf 101165338624136)) (node (lf 135802505339063) (lf 9371954879332323426328) (lf 135802505339063) (lf 135802505339063)) (node (lf 990909030104334484) (lf 936833943771676680) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 16443662515) (lf 6124985639985762959368) (lf 16443662515) (lf 16443662515)))) (node (node (node (lf 4899151881) (lf 141303419248833) (lf 6789068428839538032652) (lf 4899151881)) (node (lf 1035927981531652258) (lf 12885450816) (lf 9445795929609149972560) (lf 1035927981531652258)) (node (lf 8523341871) (lf 112160789856286) (lf 8523341871) (lf 8523341871)) (node (lf 2089183) (lf 1153059503249293332) (lf 2089183) (lf 2089183))) (node (node (lf 44531361898505) (lf 3359023) (lf 6051207677487115059220) (lf 44531361898505)) (node (lf 8707709974640019669132) (lf 810742494416699408) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 44535120437257) (lf 131953073193006) (lf 44535120437257) (lf 44535120437257)) (node (lf 16577798375) (lf 1130531060959739942) (lf 16577798375) (lf 16577798375))) (node (node (lf 100615582834835) (lf 3260781) (lf 7231871364596804927524) (lf 100615582834835)) (node (lf 12282388627) (lf 17046683664) (lf 12282388627) (lf 12282388627)) (node (lf 1071978771065159822) (lf 116561655005256) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 70926084202605) (lf 1130537660848177232) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 846763051944411276) (lf 1008889885857701912) (lf 7231952435987167510576) (lf 846763051944411276)) (node (lf 1515577) (lf 7895981168451274506268) (lf 1515577) (lf 1515577)) (node (lf 1108007568553951382) (lf 1130484879725854732) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1103514964915290292) (lf 9445408580458776805384) (lf 1103514964915290292) (lf 1103514964915290292)))))))
set_option maxRecDepth 524288 in
private def p36687 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x19427b43f987f210f41fd53e580764e820bbc059041605da9f1c059012a003a458c9a911614f8600a801103354f7e008819c876b263446343b1876a10d41d853dd8cae4f6e3388692a5bf01c496f53d9830e19f42ff53d7829a197c2f053d58b5219cc34b53d38d56201c4b489b5134d4f4633f876b10b14bce24992f2a79f344c22a84571945068e01d80870032032a0cfc1a30036067a9e6c251008a09a25dbc40f080610345db53cb8b6221e434c52b38cae1a4a3a8c01f01764aca3a6c7510d5e1d3247dc99911f523f649488fca7932f741178c46a78f1bac13853c58ba619229e1d3c3171608dc5ee53c3845e08f462353c1887210cc33b821687bf039401243d987be0f642284285891a124414253bfa77e27d411489eea77f088c11d8a24a77b122c1f953bb824206729dcc6ad0d5e1de29dbc87d0d314ab6111823d191532261898845255923de64488f6a73704840b05391a7224e6c83a810d21d14ed604d80f0a76719e432453a18136032a910d21f24421df490e4c89936e26f2094c1e9025219225edc14727412e666448bdb04562e62644c223047a32229d8c70d05094ebe32b865909cd4eb69d6823b17b94eb65c28bc2a757090411e8bc6a6b308f44fa4b89847627f210ac68104291a6e9ac8b888d331a6c3168698a753196c9b0491f938a10c4494891ea74f0f349d2c9bf122326c44884b89a7462e2410e8b96a747088c1178beca743197c94a539fa73e4e84120822b171d4e869cf8b9704522f0a9cfc223047a08ec63852f589224bd25c2c23d047635a2102c1e7040905960b28241047a08dc5c2539d8cee1a4a5c0d39d047608a411a8b80a73b4e745c2821d171d4e76111822f17cd4e6e08080f5214d4e6604d80c8a72f07b40f380c8a72b16e43f35393936a26729c8c103021e0464839538f84aa0aec012538d95622abc1108ac2a7170c1458b5389890a12ca9c3c04b0bc14e16470899f931a267a9c1c37908a14e0612987090d814dfe384806305014df64da889e928f258c4a3537b85720cba9bccf4f071a39ea9bbc04109c94dd636088490fc219229b9c04b09c94dc64d98882a6df11cc251536d897e13329b5c6350c8e15825e2c235045e2f129b4c107022a044c85353679562087c55d47dd90921f729b2c4bf0d9213f42664bd3837e172c5e953638a4e15829b0c6730d251f763ee8648a6bf0ae405080f0a6bb04840ae40d18d06125442f40cd819a004c06852af891a4aba411c8470cf6208c42e462183d208522a4c67526b915162a286210a914d7642388770912217a9adc23d046e2e2a9acc23d046e08ac5c044bd9ad236dc4338db882cb05945c4823517850596117823b1855057e0af801502c912ee25e8433097502460488011011d4d5e030808e9113012c2704887801e2224443454d813e15340655355908e204442e86370fcd4b261b292c8a623001c0009310a6a7124c43053518dba137a9a7c6df0e414d3698788a2a697094c140534584a64d129a4c31b268f094c3878280a68b0f8414153438ba2175c324534184a61c0c14043818702114299fc7fd107d4cf628a933b8e0213da99cc37907e94cde0258160911f223c4aa8618a61b079c986533582420682430c84710c14cce18d92f0a66309440268024a65f16dc324532d89ce167c272532b8dc6156426f53298dc6156427353278cba192245ec9b5117926164d98984912322444d053258ad615bc991c5f70c91393e7288e4f0c914c86375804d09c54c7e4b18932a63b1f1c1b952d58b96001400092d491bf25444da88dea63717a430c48e38246114244ac89511c54c664ac8137262f22544605315804a02960f680a4a6270c6418b8450a5ab186496a8951136a02ac45e8136a623186496884cea61f26344aa530d8c9210ec103530b8cb2149c2d08560a61315cc2b88334a60f094c14253058242066a981c5ab0d254a5e32d9296a60303bc19a52ff88d6080a97ec157028e009297dc14302a2009297cc5731e314bde07782b90669080e32f8202a5eb1a040f480ef042d4b660f392d8a5e7211c33f877710bd4bc6129870f05094bbe32c85ab0ac14bb623184b6a5d721c44398d68a5d324bc455c9a911554b5e0f392d6a5cf24c4972c98d117d25f64d4897ca5c7196c61d52e1936a24b296fc70f05054b764be89a9125d4b6e4db88f6912f225c4a652d98cc24b5e2328204a5ab001c00084cb25a71864968c92d136a254294cc66125314a76355929d12554b3e49689b512e14b364cb87a2a5970ae419849b98f4a265e4dc89bb1325226644c8996a593118c259529f883e4a7a963c44506714b160608204a587095412b8450a5830ae417e52bf886e0cc2958c471256123364db88cca57b115c658412982520852484c9b712114aee1bc92b98572119c22852b788d2052c94a52b5a56a08c411d8ad6a56b2af411a8b86a5670814100846902c14ac61bb83cca55f07a40c2821492cf1b9c27248e593662392493c9c50946226e44d8926910b22144b386aaa55b4aa442a52ab83120772954c9c1120b266448248ff937623fa953c12100494a960f48216a54716dc2f047a7855a1e9a4e1c9c311af259446b52a1937626e294fc46109654a764d98966a53726e44dd8922a533079c062929788d60812101c1e7029a080a94ac1e704054a4e396844b0c91) (ReplayFast.packedGroup 6 0x228c464827702f205ec00180d5010150de038918100ca50368048295233d501e08f81af0b9600dc09d53eb8386173430c4bc981f6020259bc3b702e9179e9f5817480ef46d403b9009166e14645e488370122022c8dd81a703a60754020803b2296443c8d490930bce4b56973885a979314645e4808e9af712fc0e289569793467c5e487010a3213dc2fe91bd0bd2069c0c681cf221e022ca1a8041230246a4a0986fb097e255a5e4c7010a3213dc2f4914b233e06e40458bc9008200f401d91a9221e424c96a940c97930edc1dd9406966f01dc80491b50e02146427b8679166e20e44188837237a46ec3eb8bc903a60234020803d0bce46a488789330b961b4c4b189a10fd52f268df914b0bfe18bc2db869117920234020803d2352443c2e581af17952f260ea910f0b9a1a2c6bd4b378a32467c59b808d007a443c0e28bce966f1c0428c84f71792467c0c694352302504c59b543584a64b7a5e4d19f0e02146427b8679229650cc0468041007a46a488781ad179220a42ff85cb0b6e2f2aa19cbdf03b150c641083f8935b073c04645e7804e01049fb91a88bc7178c31785e692af172c01b861912a2255c4da8963125a26b426786a1101950bea06910f285b00f404354238422082c5ca542188c60bdaa0cc20b15e5503608f85cb02f21864464892112b133ae01e808c97bf00f40454bc9a21e467c8dd83b107222eba4d2c1bf221d216e019811f0b9607c409b48098cbe0802266c0370b96047c267817912560f764d988c280ef46d4266870100ee1b0ca06883723761b3436991b7235214444c89093021250648c743d7808e2022194c3030eb901dea11807900ee503441b91bb106246f441c87010652463c42d91810df646fc76283d70d3203ec34590d707ba09d45e485e9100a15ec2be8859134a10945ef49a58e0213dc38f89a5063e0dca5e4c68b0fae503c4a88957136a258c49689ad27ee201c8d4884f0a2246e41908cea934b1c048df8ec509ee15ec38f885d09790f7641891bd106e46ec3eb8d410a2250848d443d7906246f441b91bb10b6460437d87011d8a3b041db841b134a17a42f884f722961c7c1ee83d727fa0dd242dc70104a64d14a018283229646e41db85f10dee2692194d1bd237e01e4762835d052203f48c090d704a60a041418329065a107420d885b2372213c5e4540da33e0a541539181281a463a9fac5270afd26963eb880d134e26944da89b3125a253c9fa54198f761c829fad3f527ee5062a09c3bd0776504c8de542b925a172c4da89510c3950a6392873aa53b1c9494e4215842a4ed2a13d10f284b047c0bc5423820e424aa0fc31b2681507635c8024a81b4d0418d80fb21ad264636c80470a2220262ad84e28eb717d432444cda36a1334361940d0eb646dc404919f106e26448dd91810da646a43808291231e1eeca0d475ba81a1b348dd8837233e0a543ad9180a81b20a4a0691bb0d9a46daa07c68b0c350fbe0c681dc87d30fa41f78450899b46d426686d9281a20248cf8837237626448c080570522463c3dd940f23521c04a0dc5110e41503e017941d27ed264641b91bb04a61c0c1419345083a452c0db89912352144427b93730cf24fbc5e54991836e0154a0d4809a81a46f436c8295054e46048c782530e060a0c14094030f760edc181831b23721c8486b86f700a6073428891a9005e020444f88a5136a24844968991135e4fdc8dd8833237e213c40486a70ec1503636c86ff1062467c14a82a7039a46048c7825305060fc43dd940d22961c8449680550a2226d48d4889f005e0202676c921135d2d6e4da89690d5513367628701281e46f426691810df60a54148919f231e20e441b91bf23761f5ca1091a90a221b74390941f27a21ecc13a91b916b6213c6765421805e17249fb87eb11232244499541f8fae13dc9b985e926a71fac406899b13c326cc4d244cda81e46f438091b704a60a0c14083b709161d6c8cf8837268a10741ea91bb22961f5c2f881b7099a46a428886dd0e4227e44f0475b8e02094c1408303237a0a9c0e6918f28060c6c8dc90d700a61d6c8d485110dba2d6a3adc6f70e4a00bc040889f114a26d4490892d13224fdc8dd8833237e1dfc427875a96b746e48de870109ee1c8433c87c526a646fc4278b5aa81f1c047628831233e0a541539181231e094c14182812806208440a831709ee1c74a0786c0a83b24b44da889f03920202266c1b700aa3b1476084bf005e020444f889d136a26cc49688c327ee13342678179237614fc2e185cb023a424c8878043074a00940b1809d03f21142a0dc02f27ee4df69be808093c31dec181876d23721c9437b875d130e26d44b489e10d55506636e91a8a7eb1c04a0c8511235212fc01793f4a83313dc98d93738b864dcaa0bc307060a46e42be90d6a82b0f8c141533583a24cd2a09c5fd22954dce2e485cd23524dcc887541185821142a07c52d0e594df69be892c901f07e40b1480b901e1a94405540d8e02208441484f7237614448d4940b805e4fdaa04c7032689501e8c08703280b094c1415403863a4d02a00d18f063a0a029ffc4950d0618829fec2eb05be11429fdc6390abd4fe635d8778a7ef12fc36993f58b92133a9bbc51326ed4fce03893f18a264fb29f7c5b70bfd4fb6020808aa7d7002406c53e98b96133a9f3c70b07f7)) (q (ReplayFast.packedGroup 6 0x46a436484f90afa46e404cc77d0e29025e02e820b02ee026404b81750bde17b41e083c50c5610c41928960899b26bc26681d5221e1e14457c06501151e164d7804100761e148d492d521251e164d7800b004e01048d485012789133604889ae82f705ec4d7806500162304046910f008246a418cc4bf0d921404266417b82f626ba070c00b233e0384804417b8bd217c49f391bc81c326bc03282530e1e33b496f8281063a0c6c07084f70cf215fc31f88210bfd03865008ced04a61c3c4d7806505020c6c86b831906064b7c1db914b233e06e4042851323521e148de83f70be20dfc0128093041605ec463898d116603823c2c00b0d92094c38789af00ca0a0418e91b90de20c6c86b831706064b7c1db914b03723b1476083e905da1c544b789b3041622ba176c00b0ef61df43c291b7237e0bb42578374915f22bc461891501c128064d780651402510c8d44a0199da094c38789af00ca0a0418d90d7233e021c8a581b9140212fc4d7800b004e00f401d910f2126047c9e293e326e224aa676cced233d5156154918ea8a70bd422852bb806e4f124b2c01f018d2476149918e87af1b8c1eb432b89164aea192c96512390a0e031825326fe1c24192832b05055146031872899db33b48c7544d80c2021aa25c5e903410a0e14183d587aa1142a24c1f10165510e0208086a81f20d4a0791bea84f149c2b248c9878e2322a0bd1810016505614b919ea0130a5c8c04ced8552002a464c179101a33b44644b91a7fa068a4d7c00b20120a648c08253055a467c4d7918f1d821d7c038870f25be452c14083db0636435c28681b7282a505c108820b09d22e42a11c6790bfd505ea0a900900160ab48cf8299230201c439491bd0ebe452c0db85f1135e463c129870f05020c6c86b92df07b63b04a115415a012002c156919f05324604129841d25bd504e18180daa81b094c1f1870d04fd4fa6129828305020f5498947518cc21d42394c2530e514f1625f86c927d14ec6a249180a6e717649e253538b9e133e25f84cea36b0edc4064ceb80da094c1f893b0935f002c15590088ebf094c3af499d81ce00924afc25307c64b7a4a6c25307e24b7a475c62b129a26c44af475f87c24b7a3acc09f0c911ca63869414811f1ca432440518e4e1d22005d1b500a213e43af8839106e46fc005914b00de023c80488c103a6443c04680412352178c34c868b17a5023e02884f9236a1c043af8837237620c48de87d7011e1bec41c91bf0a0646a436e93730e421dec148918f0f661eec8dc91b70e4a213c36687590fd64e4c4c3400b8ebe46d441b91bb106246f43eb808f0df6014427c805d0be20f1c40689af124223244ce910f00164024006c0651181002e475918f0ebe46d441891bd011e0f1c37d805d106e46ec3eb85f1101a26bc49088c90e02014427c8503036e46a40bc86dd001a1c843d987bb237246dc366800a933b047c0d7817891d7023c02e875f236a20c48de86fb04960f1c41b91bb0fae17c440689ab131a23aca0b827691830754675475b8bf21d6a2bdc57b0c91202e03785fd09ed023e3af91b50e02014427c918104a601c4141880b20121074047480b8ebe46d4380807104a60a0c1f1805109f213dc33c93450bfe140c317863f0b6e16f48d486dd09ca4d443608721008e510a3afd1b50e02014427c919f0ebe4604460806509ee17a4a09880b0d861b7436d91a9237617244ce91bd0fae1bec9a9499d8ebe46048cf91b510161b6c8dd86dd2352172402884f90e02230403284f7282620845ef8d04931726d44ce87ea9017467c3af9181236a1c0402884f91182019427b94130bd250348de86fb051e1c848c7877b0f761ecc3e291b7237246fc392884f1016262c3ac540d80a213e4460806517be014427c91b5105246ec9b987011182019427b88210bea467c3af918128263414020937709c64fce32e85e09a0b46ec8cf910f0762178c1c88d0492d3002406d48c18ebe50348c0475fa33e46d4380805109f2094c03884f70bd225a41408283076e20848de875f23761f5c9c3910f076207141c893f3221e46ec8d485c90bc651045d889a3031a24848a588c1280d4e1e0388bde8ebf0c0c8da870100a213e441986db237e1c843bd876d23721bdc427880b0ebe262e4d5898d131525a68da8071233e4024a26919f20124e1ca289449237a46e437b91bb0fae46d4028850323521b7403881cd0e0213e427b85e9101a26bc49088c912d216dc2fb84e52296012c02a942692d346d4380805109f201c427b850323521b7433c8969236a01c4a0f944aa8a346d4028807109f21c0427b944f904250d29c3d1b500e2467c9c3944da806512e153918ea70f46d441491bd106646fc028850323521b748dc938728930edca1a5387909e1bdc8da80710e02014427c84f70bd2202c4d5898d13164d0439083030ef61d7a4b4c57f0c62149c271938726a1002e37b8725101a269c4d789b5124225a446486ab001605e2a23c7b30e4125ee4da897aa88b149c32454438e7e1592a20c6d30b9e1fc2a1fc209033950f606d943b936622ba4c4c9a9131150e616786cf0a7e50a2a1bc20b01bd2456004817480ef26ec48a843080a346d403b805100e201bc032806b2302452c80490d7049650dc4188837237a46ec0db83c70df617c43eb880d135626bc4c6892111d6) (q (ReplayFast.packedGroup 6 0x19499d8ec29a7f433403293e712ae437c86783c70be234fc20e83f8a37f138c27086e70bc146f633b8212a37742240f890fea3731b8ca1349678bb6259a8dbc065267546a603293eca33f1a0c10c452b8a5602928c7c3b5001d4606105914ca2971a04109510f8416450a86bc20b228d3416030933b1a09424e00580d89a0b018475f8007134a010401d8ec3133226a46825009a11614ec8bf4ec5a33a14ec8474ec38a0e13ec8d54ec18a5e15fa75fc70709ed34163448b5499db1e6c3c691c299d7434c8d081030d12141c5aa4bcb8a764d925c8c8430fb621025c3d3930fe1280637184e2937704844ae49b792f61cda4dac87d097526ce43f84ba936319dc95249af90e21a624d5c65b040126a6081810f20e12696030808a931b263414b82a922f526669b08673064926368c8828f230525de18e896d8e124d2a4b5c87b0975067e1db819e92c71a0424a92a492c34b94007495d833a0684246895b8d024a924abc70f09ed2556081811921a109f6036827c90b706fc42d494390964a4a49dc03b010d24de37e944692671e0ca1c492d847a4e8a494c66125890986124826083ef078c0fb44c9897e1322265c4bf0995134625f84d092431004958420f83ca083a13bc24b04ed2146422885090af211442b4853908a214a42ac84510a9247628092ba91a324a446848b9925222e2449c9211125237649088dc916b248445a48ad924222b2452c921114923ce4cc88f2916f266445b490b9362242a478c9b111e123b64db88ec911b26dc446491b936e24ea315c9bb0c5524364dd890c923326344d548db931a236a48bc9a9128522a64da88a88a4b26cc29248839366220a355c96d0d5524564b586aa8c57256c31548ed92ba18aa292c9370a4910c648c8430918f246c218488d922e10c2007c88d001d222e445800e9107220c00748939126003a461c6bb0e9520260f38808917f196c9ce485f84a24f1a42ec25326fd216642493949047211c9e8480b890a4b223f3c06d26891e16381934e8e5b079c94b45fb8cb24b8a095c1eb025517b642487e68587095416145d7908e21622e8c84710b91336423885e84ff094c13f41ff83ce07fa100c1e70401081e0f3820684e30944138426f84a209ba135c25104d509b6128826c87e3212c396438384ae0e0a134c25104d1084e0f48212843307a410c421183d208421e2c70b10150f060369408863301a4a0f42ed891e208a068c84701a10a1603892f085031554271427d84a609f40cb80f0812f05f4012400ba87624aa003c007034e269426689ae800f26bc003800b050a1c3c3af919f0782001c04b89af00c20a1438784f70bf61d7c8cf82531d82002c76282a905024b7c8c7857f07ce06341f686310a4e0bb40468b91235200f484982010a02443c0f88b8685db025c003870f101626bc03084f70bf61d7c00587111d823b1418c883e850b025c142919f135e001c0e980611d82002c04688c1008200ec88791a92126172c28081f1179620245c34285a012002a10bc06103a60232070c1d326ad025e4d7800700c23b0404b918104a61c3c070803d0242073c01284e927760a1434080e5042d0a0612989af000e018400582a9280103864d7809723021c3c070800b0a2646a427c910f0b964aec49689b512a218642f482812352443c2e58007135e002c37986f1237a46e4a288ceb07e21ddc68287db10490a0600592bb1266258c4bb870f04a61b244d7800700c23b04762871525be0a043af83e7233e0aa48c7831d26260bb48dc4097935e025c1e284cd807a17421e2c4e909f226bc28991a9012e002c37a824b01c2001c030910f257624cc4b188ed099a09dc02d90d7010e0f1400a80ef0339133627c800b135e144c8d486c90dea443c95d893312c625dc38a877b0526463c14b919f09d2025c00380610606174400a84cd034117464d7944d000d0f1627c800b135e144c8d486c90dea443c95d893312c625dc38a877b0526463c14b919f078a133620d837281c303849d843c5812e002c4d7800700c2172c95d892d136a25440438619002a512a070c4e9076e26bc0038061012e068400a8086812f002c00389af03a65052003c00b000e467c4d7914b01c2025c02c90d70e1e0f06a2a830180c6094c18d828085f70bec21b8300864b18c42bf431980821b9c9bb84e30bae1744a2240e1935e001c070800b0a0246a4020809709f207d6031808a82f71db43e64007a29606cc005914b02f6016486b8097135e094c031870f05020c6c8c7832d23721e24a2891bd0be21bcc003809109f2144c8d486c926221c542e48975237626344aa940e800f025c4d78253229605ec96f83b700c6001ca2891bd0be2075488787850116002c37989af09f2144c4ab91a882f7452c0d9914b135e025ca2891bd0be2094c96f83b700c607d40bd84f90a2650bc8d441f5812e26bc12992df076e018ca2891bd229617c400581d5221e0c649f891a8812f452c0d989af2296460404b9416826f4fdc968861c812f04dc887803d012e07ce0328086826f26bc04b8065135e1e140434097801601744d784cd0a2646a425f84f904963b0c75f81d5010a443c08f85cb257600dc499892b1262258c4d9898d12ee220c46188bf001e216c09b8093212607bc0fa81f3018e025c86b8325236e0bbc48e432580161bd400589af0a26) (ReplayFast.packedGroup 6 0x1c000868918f2069c06c806312ee09cc27c8073000e1464289870f1d8e3b2c8d5934b25ea266457a8b6d230219b415781cf129a23bc88891c50b9600dc2f58ea90a6e14cc3154001800e31e406c806312ee443c049868909f2144c387943526964bd44cc8af50b3a2db45ba8941128a245c1b4836725c222f4987897316962c2c22b866d03ca00040d3861d083a16d400286c917964d942e387150a7214cc37882db1daa18ac47a4005800a00040d38247233a087c0e7840d026a44324a4c91d115b4b3c38a4093800e03640318977221e1a2463c808501b2018c4bb825309f2001c289870f286a4d2c18192f513322bd42ce893f122e50ec4b980db012600940bf88ad048e1bc44a4510f98f2036403184f9000e1e1c289870f0d1246bc9a592f513322bd445681cf13da444a06fc4870971036663c80df219e036486885190526436246dc6890b3922b6105914e848f082c8a4419f8d9e025401982cf016a4ba49b640df915a036463c84f9000e040c0cf917b0d1214640328513230645fc3cd859d128224fc4a292e12876236c48e91071376450c88780590366037c1a28246833f31e428c819e972f2e5c9718ba491cb17740b0469d890e256a0cfc8ad01b231e427c80650a26067c003942d0d12016c0818af3060a0a4c8a69181235644440d980df0b964ec20cfc00701b231e427c88ad00c2144c4dd868900b6040c5798305052646ac88881bf0b9600dc30e8951129e4b84a1d88e5099e037c34e8209033e09da579d18d232227b488448ad98f203648d88519115a2bca8d8c5191319424e33092d4a11714e49b25089a6ca33ae675859aa013266457a40d998f2146406c4ec58b9606bc30c4ea98c3a4b442654ea58b96132a703c6890366186a701c30306dd254e01b8103012a14eca2445e78cb21a42121c20b0206090ca1d83dd0bcd25263648714916b12c41ba48a7812a424c5e545ef8d8a1e4438a40d998f213e400380650a2617bc8679183116a03648be81d3114e450a45ac93b211603e434488b481b331e4289917f000e433c7528ea909f2069c4f69107039e443c8a181030d12016445a80a7048650ec1ee80d9001205d48a58af5080e23669db8aec916b45fc8459009237517be63c851300ca13e400385ef21b2435414b90d30f3224ec8388bcb0a7624bc48b89a920f51e660ea89ed219517be4a9805b18f2019427c80070f3222b449d89491d8a04b44d485ef212a460404a853b0d12036445a85988bdf016c94990891c0e380c0d9820b048650ec1ee80d901be002413a817484871a240d988d9127e253c12382430b32187430d84590caa07dc29985c50bde50aa8d6c92f122e41ee34485989d8b019449d805b04963b148a69111281e4252762c6f50d9243fc97089710e2a3b1407c8595211241ec0d79416a1ff24749f14ec593da4a4c83d494980ca26ec4a449ff874a17724a4c0651276016c12589ff135224ec4a449ffa6ba42524a4c94920f627b634481bf282d252625f8095179600cca00892a915b31e400381d303aa22b48a688a78206229a456c0070206069c27c80070d12229ca0b90fe914f082c8a58af88f33016c63c851300ca13e400391ab15e624ec84880f9012a229c8a4820b03661a2406c88b328764c3c49f861b0b3a17c43cc91b1105e46ca453c0651376019449d9091221a00c404a80f900b6092c34481bf03e202cc298853d235a22b4a0088a7127e02c42ce82c50ef61d32456c9ed135627fa059c599016622b44a44b93a6321872579cc790a26001c0e991490206082c00386892292452c5798af50be21a6441791b092a7016c1258c790a26019427c8007282a254c76291a11276425429d935d229a06e49a7914b0d122e5c9858b92a6bb14ec019809501f212fca0494010b86172c4539111016600f40f7935ca81312fc07c80950a765004a044ec5810e00f49d1941e92a731e42899415000e13e44a98ec51d9a3b248d0914d07764d3c081868922962bd457593cb276e0dcc1ba8aed06561034574540f806e025429d940e9d8b001c63c84f90a2650544a98297269e040c3448ec522962bd49e593b715ee0dd43c882ef23453b168478ec5237550ae31588ca92a7069c0e7941f2222040c34480370b9618744a8895325c2245c26784cb0b3a1b3c298853b0ef6470484a82ef0e99507e14b910b0d12505ea15891ca82b46ac14b919ca81f12fc08f85cb1106502649584caa80350ec44180d9023a50fa9f1cbcb20f54f462e6861ca78f1a0c95253c58cb2157a9d8c8b3261e18729d1c1bf0396442a005c0db0016132a5e5c03317954e5636984cea6ff17c48e253718be246629a7d18121ae0a5c887534580824c4636e84e298f331e404848b5916a2522971c49104214b7e108848d09224bc296ac46525294b262438210a58b00dc9fb52bb891a0842958c57f0a4e027c0644ec386f604aa63ccc7900ca34fe01d808a931b26348d0917d0526462a682c661040131e68d48d05000e3b0c63c8d3e9ae3172c6b852978c721a4a63cd1b718f1217618e885ca5271a248e1c53b237700cc5e5859919d7245c4974c79800e46a47618d0500ca4f9c4ab8ebf000e26a44cc914b237607541fc8ceb18f245448a18689077a35028ddd1bb18f3082c3448c78a37742248a690ff2376452404a891d006214ec97480b29d87)))) (q (q (ReplayFast.packedGroup 6 0x13e45b68b8f01160244937803f007647248648249012a50d44ab818d083a45e492b8059071a2df25b6d27d16da02ca5ebc521172f1f1c3904b8f8082147404549498dd609b246dc10311b502ce2e391f910ba4a340318955228202cc864803b0116144c28c851724de4a1c93e86f10f0e251636489488167171c8fc9435076e018c4aa9141012643ec04a80310166145c4ab808b012217a4020803f034e063493791c922f212fc1248059023e463c0bc40b3a4fa1a244aa914103e2024c87d927d01f2171c8fc8031012a029c03180b30a6214ec93780410a2613844ab880927ba30ca477c2e704d9171e2e39287171e25548a080650a3223bc045926f004e00fc01d91c921921b5c4a2828924ad171e5c7828d239200fc2e34b9580c2074c04345c780ca022c28985170b8d2e4e01f8268971f13e45c792870a0246a49374b8f96da49f427c809321f6016c125895522821f1c5ba926f0b960194380808b0e4200fc01d86db2392432494785e3072602545be917901c20ec407a8b2a96fb00dc25f811f12c2501a5bac06511dd2db627c80930b02141c27d928724de019499d86dd268a24dc33c93f492ab00f44aa9179161701840e7808692ab255493e803d00ca23624aac03d12aa4a1c4f6c06512db146404549558a0e1a2404990fb020616041058167007a0194049808b0a26171c8fc885d25be4022049c05f01264fc4937485b8a26022a049c05f12aa27b492b8b6d010e07540e9914122f225b449892e510b643240498b0a92db27b492b805f16da021c0ea9141123a25b49434b6d860247e44aa803f23920a34585c519250d2bce340862093db25b4943829723f20c06387830092db14644aa493f927e24c24aac05f0116009c01f803d007647248a090c90dae25044a2925705460a24943831923f1251607091790b96216c97384ce928313ec2b9927c927f4b940f8813c91df010428f808a91b3145c0454093813600ec02f8093010e472417393cd0196031c453c14b08d21e6633092948127017c01d80871f4a0a8c146925723f2074c18d80928b8f49f4937828d052e472492b803f13da45042b4c1d5010d158e2b186310ad10cb601b8ea4862f1d1c3e64135865a1c2498340d9865a25b2049d2f1276a123410a4005804a063c0784001800e31e427c80d900c6000471a8e37026a1464289870f21b2435436485c7219a229ca1a934b060626a44aa868912ee0c5c86e87990de21e1c0ec87150126165c4ba85310a724c3c86d8e0705de17c4066800521bd229e0318087007626a22e3c51321aa146486c84f9114e1a242e348a78a3243643af90d30a264354364806309f2021c4a68027007600f486f907121fe432c379853b25c2172c0e289711d52165438a469f8fae4fdc4068919126117ae20c84b2826b1a7c06c80630e1e000463c851321aa146486c84f9000e1a2445390cd03664d2c181813510ba1db4868879b0bd62f5a453c0630ebe26ec86593a3282d1a7e06c80630e1e31e49a583030002144c86a851921b213e400386890b8e433409a885d0eda43443cd8b6f0bd717c415485eb21bd04d60038689026a43722f5c72921a5171e0d381cf282e432a005c0950a76002a2e2c8fb118d16763cd8787232914de1bc83aa8a670b0436043e98c6e18fc2bf42f582560092171c9710e290abe3fe87fb09cd091e36c80508487176c27340dd8d6a1d22049c6f101250006000800704861a24003810501b2018c63c85190a261c3c8d5943526960c0c24592f5048e037401d82e3055e4682171c0630e1e4d2c97a875f28a245348c0937f03662e52157c4f9000e072c24d82af23022e5c9db8b8e855f3b2476683e727762574888801f023a172c01b8b931d5207bc2988539019e47041719452848f0364031870f269650d463c85190a2646ac04292f5000e041427c824723020abc20e849b2341091e0d3848b0676018c12981cf02fe444401285cb006e14bc15f8ea9066a14e43b6824723810abe46c8af4848f069c7648ecd00c6094c0e783e702fe444422880250b9600dc0528ea905ea14c43a64243800e00043cd810501b2018c63c84f90a261c3c123943526960edc18186890b3a250449f891725c250ec4b982a907d21b245e5891d0e2a1bcc157875f28a2454476d8edf00b206cc12142afa2160abc4dd914687d34674157875f22910abe02c9436848f0364031870f18f2144c00380010f3604141298085286a4d2c97a82470d120abc3a987770eda15e45b78b7515ee2df434c93612566079433688450902218c325865916d221545b185c5137a14cc47642af89164bd400381050676266419a8af5057e0ae41548025161605fc1a890d708322d2a123d2f5000e1e6c082833b0d120abc3b68af70552091c0e9919c855f122c97a8999066a2bd415f824702fe0092000c00702060002002c1f907d100060038c7901b2018c27c80010a32144ca1a83b715e650b40d3918d23221a247568eb115e6505c0e7914500b2082c45382428003001c63c80d900c6000449d80050d12037603184f90a32144c387909523564d2c04a80330a760c0c97a8599016624fc0f8943b222203749dd9180800b0364031893b000e31e406c806312ee1a2427c85130e1e4d2c1818005026b1bc43c3859d012724fc48b898512e61d7434f8714800b46bc8e190988003) (ReplayFast.packedGroup 6 0x45041db80550356047c040889d11420f7448b81790bd20f6c99e927c87b7003c83481090f1a14ec2cd432d82d24a1c0138011001e41a41ed91f905164724026804924de45041ed91f9001e41a4196810b01e649f42b990fa865b221c007906900ae0cb40404887801e070c834432d913e2274970943b110e43ec2b9927d0a760cb2443c00f20d2015c252c0950616036a1edc00f20d20c649a090fb0606014c04a80f307b60204a1e889c87b7003c8348b03001e41a41e081cd24ad05a60138011001e41a415291c9009a0124022926f22824324364800f20d2141415291c9055648dc1569257053247e47d48fa5094a1d7c38790fb22f24fa402980f303560b941cf808104d6227c37492e126a64a3a03ac00f20d23ea47d281692192273403a91c907b64a1c14c82ad055647e492b89e3246d0f6e03a91c9001e41a47d48fa50dbe09bc136888724ae0a541ed4887801e41a41da9237110e0a448fc8703082e09fa1dac4f9001e41a4284927d0e022e5a03ac00f20d201d403f807d09f243247d48fa5054a0a2c14e82a1250e47e491b925704a61c0c18c83c121f645e404a8071286a4fa49a5933b076e10dc18185e90cf2036c45983b502f217fc08e863f262927360079069139a27549438abf23920a2c15091f924ae0f04581c1b122f12afe00790691f523e9436f826f157e45e459b91f9052a2c0c92b4b3780da2552581c00f20d20e840e19140957f003c83481b50356495c1d0914093ab003c8348fa91f4a2afa4e6c00f20d200a47d48fa5139a43ec02980f30102227c44e88a9287627549438abf85320ab415582a523f2495c91b91c913c701c438793e905ca0e7c13449d5801e41a4079809500a627548e4828b23f201c4a09934093ab1c04007906900523ea47d286df04da0b1405a853113a249bc29d927d0a2a1c843e3923705220f6e1ed91f893a3144427149cd801e41a401484a5250e273418f923724fa0c6408591f90516015c14a91c90102495c36f88a304de4c3c1d083a322824a3c41c92910d0e4f42252c06b001e41a414c82ab23f24d2491b431f801e41a47d48fa5139a48dc18c91f905160a548e492570dbe09bc13682e505ba0e64228831f094a4c724e6c00f20d23ea47d28291053a47e48e4806912a905a6007906902d2472414591f9053a48dc15292870542495c4e68433001e41a418c90fb078245e4381821101f606c41058071280a107455849cd8e063ea47d2807127d11abe00781b120d105a60079069139a495c0b491f905320a4435749cd801e41a415382ad0d5f48dc94382e7050505a600790691f523e940b4923705564a1c1edc07112a905a60b482e704da4f3435686af07324fa4989801904fe0b0c1ed845082d30e7c0b449c988d207fa4a0c6e904dd222e31685fe910f119c96042f1830204aa141c6df04d905de2db93b2812716dca11400f8126003a0bac1f11599035e2e584ce8127018404992371f523e9406b91c9007e2e5492b82a9051e221a06bc29f050e0a6c94391f90782495a007c00f219200ec03280d712da4a1a06bc00f2192035c37a86f123f24a34032803b012648dc7d48fa505520a7c043943524ae4724141841502d30bc413440d781ae43ec049923702d213e4289851724de49f4364879b0e2a024c91b879b12e6245c46d416980ca003c69f90c881af003c864803b00be022c06b91f9012648dc28c8293250d035e02f800f219200ec043808b0136024c91b825301b24a3428985190a2e1c3ca1a802524de4a1c93e87cd2696122c1bf878907ee07548a0812b0232172c2dd8b68816315d493e400f801e43ec058805f014e024c91b808b008200fc93791c905f60b244a0810d160502c600790fb00be029c04992370162144c28c851724de4a1c93e85630f3614ec5b187cd052603648fc40b18126043491b400f812648dc07b80b102d2003c032803d010e034c04992370106075496f821124ae126c8fc8491090e4e2a007c209012648dc07b809522f2450408f81af006205dc02c89c9139a003c44583b5116205d406b83b706060c1414291f882ef4504049923701ee034c053808325be08440f891f90866124418281ff159d05a6058917902d2021404189d12282047c018817693a3024c91b8fa91f4a075492b829b05520a3c8e48887a50e25548fc41778106069c049923701ee025402c80a7110e450410581f113a22754565800f135620241da8af515e218040bb49558e061b7c462d405269609bc195826c910f069c02c8093246e075492b820b13a22754154828f110e4a1c8fc88c50e062cdca0241698162024c91b80f7012a45e402c8168858f1bac1374169814e144c28c851724de4a1c93e8563097e00cc29d8bcb13c62bbc55f892b02d2220a058c091012648dc07b80d3014e45e40589141007a075492b849b04162d2457684bb10c60b1c1dcc46309660b3621f82fc858f024c91b80f722f2082c24d8aed16da47240698fa31f4e255416682c707724a7c13443b988de1214241848915ce2bac57d83090772247c4284b498422084c8de84870cfa2d0c5a5860716912db607b80d3014e096416482fb12ab2c049648ae48163024c91b80f7012a45e402c80a7023e00c40f880b323920bec12482c913b202c42e3c8ab111502ce01f88ae8127024c87d89552282171c8fc80630166)) (q (ReplayFast.packedGroup 6 0x2b541108aec97cf08dc1158be6a8ff284411b89dea8fb47fc2819026a8f7052c1d842d988ae0cfc16c5479a01a470414c91848d771aec3ff42718dd209c219bc8190cf61742199c337087e0ccaa3bc679030217faa3ac14d1011512e234944aa8e721bc40c882285b30adc16c5471829a177aa37c65b256d214e251929b10a551b6244887728b53ade43f926e918f3adc463546b8b7e04aaa34c48506dd519e43e90d6a8cb1214232945f884a517aa31c863238551862129400a8bf21f425b545d867626d24e1c66f090220144e154538cb621dca29545b88c2107c25b545980d24bc2a2bc75728ab12043378854a8a719d434a544d8a5e0292a25c14b03fd51262c49180a88f1b9413653f98d6e4fe23f0c7e10b8150fe1a19236a87b4e9442b49c382e6215c4e1820e85ab01dc47a82d4a873108425b543780da4bc247cc45b06ee100c12d839511f20b6aa17c6e504d54b5e13a88c788f6079421888c71222241496b542b84ea0c32a0fc87b2281506e32d93d4a82b195c9ea540f8cae435aa04c87325e5500623284b6a7e312141b484b8a7d30adc1a182d8a7c719d44388694a7a3196c98a490b8a4e157a47cc90b11f14ef613c93bca7671d143a086c0a76310349b753a390f249be2d486988bd7120c2f549b5884a26d28d7c87b235d18969378c7a8a8f46043d186250a8e26529cac40d06be128a9c5c75710a94dfe1bc83aea6bb1b8c272526fa4de08a45ac526fa4de356a9a9d3a510a54d3e0a985e0a693196c3969295008602e409f8024a63b1c2413f531980d20cd298ac6730b521a4a989c76d06614c1633a8692a5d316ec09552e38516475296fc42509654b5e1e4820b06194b0696082f6a59f196c8e152cd891221cc2319293884a12da937d26f25262d62960c6e504dd4a9e0a583aea52708ac6c250ff88c60d9487f529189e61b02947c27507954a361b5928790f649f621284baa4df47245ac821d1869495e0348024a46f1d5c8c051f98b821caa864c6b12191472632d887d238719cc34a51bb862a46de4828912a2f3196c8bc51b18cb630d28d7c4210975463e0379304a3034b3442a45479236151a8bcc87f27a9454633b92aea29f0ddc13a88c722932414187491f908a20141bb891ea283120c20d84b6a227111417c510f8b6e1772885c43f05f105660ac92949ee3213c7b8491f923e215a87fc485097143ee32d92d4a1bf201442950dd90fa433286cc37700ed435e3388694a1ab04cc0fb50cd8cae1a52865c2f7057a1d22500c04b1401432635d8748a133012413450718dbe09aa834c65b25ad402613582690d5a00449a54fa98cb608127d3c483083212da1eac48b07aa0ce27d2c5cb0c3a4c3c01b893101ad3e8e36f89cd807e09b2459c519236d1cae021816303ce07ec32443b580ce4a9a091c123070504d60348134863f0c4c48288c6816319d42e840758b9e4e52007c72b00ea003c83480d923f20a2c05891c881b301a406c40b18e56003c834829505320a4492b9287246e3b7c36f9141076a20e494881c301620c7c137927d08461a1c34c8bdc816320dc9478edf228217340079069038620e4948872b00ea01349378fa312624c3c30e868701611cae00790690e5647e44e6828b116601248e44fa3801e41a4017883727ee4a3a76dc07711ea0b62459c9cd0e5647e4007906905160a5414c91c924ae22cc9434eb18f621c824e6c72b23f2003c83489cd052a495a015c02b0a06035a754c04504d9381e374826a966f1b74a0d49cda2822734943872b23f2003c14c9068957f1bac59b49cd8e5647e40079069139a0a2c8e449cd80ea1bf40079069005643ec02986df139a48dc1da8839106e4a4494781c30b9a2afc040889f11464b8498793f70c3a49bc34386af24f92afe00780fb20d1273639591f9001e0a44834472b801e41a487d80531c0e48dc07e872b1d524a1c76d9257139a0f0441b9179251e2afc8a081ab053a47243c284f90102227c97093f71d612afe75492871db6495c7039237001e41a455f8edf809222ca76dc00f20d2381c15392369dab19f49524ecb802209ba763c4510fbf1f7c1c14eb18a2249ba754c00f20d2381c1559236901f010c4074ea5a6960caca0243a980921ba41d4826e96df2d5c2748b6e9c6f011c27049558dd60134273472b801e41a4703923700ea1cac94387b100e2255455fc29d239125567d48fa524fa003c83490fb1c0e48dc07e8955157e01149378563219214ec5b2472b801e0aac83442c38e560b0a703c07518f30c74384807126952db618d836e96930e8c1374b37809a1392581c50f0501146e36e851b05012afe026895492cf012c4b34281808e0a024f1c6dd13a115ee2bb857a93ab245c45049cd801e41a4013802d005647248a088b38dbe221e1d0826e8d5f1f1c294c51b0e410f6e29483f0865b1c04390416986f20fda03ad28d001e41a47d48fa500ea00440138169250e0f6c19690c9008e0114021926f23924504145829d05421b5c8fc923724ae1c0c18c93e9078243ec25582eb22f2014c357888724fa03fc040889f25c2035a443c7c706e90f6e1ed92371166221c93748b38dba0ed2443c00f0a0641a21edc00f20d20a748e4804d0a0649ba196c169250e009c008800f20d20cb491b8291054e0a7408491f924ae472438183c1009a0124a02917924de) (q (ReplayFast.packedGroup 6 0x3c642848894833f112c21c82fd0a52067c7918e0f192a3c540208dd3009639840e1804d1d5e0b440f3863d0c860a94150828b19663c747888eeb0e520f043818f310bfe3a14a0285f117fe2e7465e8133082a327a659c0411ba60134757804b0c6a190c2f082a505423c7441b8f10992b067c7078f230a52191c0f386350c86131429f8567192a0b4475780491cc2177c2e58c37986e02a45ae4c958c6a191c2628567033e383c791853f0872112c17e8cba946b079c5fe803d03e239824c1c1110a762c1244ac1e90c49067e0cf8529112a379c01f8ecf0c7a190c143829b053e3c047a28f870ebe51444a1c5ff116522560cf843908960bf444a82ab1f0d225614e8ecf0dbe0a44153826b1e023d1438184172809067e294843908960bf43238635112a067c4a182cf146a01042b38cb3192a529c4c18521053e3d7264ac2cf0a7e2c141a38361192a1db465c4cb38c6a010401e86470ace250c1678cb30a7e32b44bc84fb0ae239aa659c041059e15c44c1cf59294a260a51ac19f112a14a421c844b05fa250c2b88a349613025407b80b4946b0b3c21c844b05fa191c31a85651bbe14f44c1c111160925e60f394aa9287191c31a8dbd008200fc01e8567293215c4a528dfd1c2a18d432185df0b9632ca0cfc19f112a0aac70e86fd1c3a10e422582fd05220a741538e0b1c0a384ca0286df082e09aa0cfc8950ae2067a3c2c29d1d91067e32386350aca067c08482cf0872112c17e8b050a7a0aac7ba419f853a067c03994a3059e14a421c844b05fa191c0f586350c8607b499880490dbe159c1538785292e17941488ef51cba3c2429f85cf19651e161488eee833f0a9c44a86fd02120b3c294843908960bf40f581ed01b24d2ca028979266241c44a187650f0a105c27c8e411e7214fc0cf49798dfa501421c844b05fa18f43218eb507821ca47408edd0bfe17c40db841d1739250e21c844700921b7c838938112861fdc1d74943888e190c3948982912b14a400b843908960bf4323863d088218d43218943146a0cc444a829d05560a9c4bc84470c86381470e8e130dbe1c0c3948b0892f318d432385290c7a190c4a1844b088228d41988895053a0aac15389790ace0cd421c82fd0212393c1678b049303260498f936c96131b044c1d4970bd925e600b84470c86013476489831d6922562258441146a0cc431a863d0c8e190c4a18529002e111c44a8979098a529c14f829b1bc6375c4c1c7030dba1ca436088370bd925e644a8dbd059e10e422582fd146a191c31a85671bb614fca568b04912b14a401f94990c6a191c02085670872112c17e8441146a0cc4a5781e70c7a190c44a94a71c2a0a7c14d8f5d1e7251441e08f6d1d1217fc2f88bff196a02ac58448958896110451a8529007e526431a86470082159c01e83310606009c21c82fd112a381429f8b0502224c2400348958f0610e431a84470c860a7c14d88950a7e38746fe8e13106e38a42f083b30b9e0e4c64e48958d9e1c940f38bfd0e7625e44c08983130a4c7c44a875d09a2098437786f70266501473183e31cf952be32381e70c6a38946f582cf008200f42b38f651cee14fca5554ad889611046de81112612377aa53d4a7009a01046e554a79bb600fc75d4e4f8ae6529251aca351c9e529c6e594a305564d2c3818ec8a94f393c51a94a3053a0a7c9a587031bc5509602a81ab2849393e51a8e4f1c0a0a7c1438e1d2682382a727c6350c8e14a402085670872112c17e8a352932010472794a71d75393e020829f050e393c29f8f5d26823bd2a55c1f117f928d631a864703da07ac99885670a5200fc21c844b05fa28d46de82911c164d2c38182ab1c3928d61678a35294f14fc727cc95068e2c1251acddb05223bd49a5870305563d72294d4a90a5210e422582fd03d611040f694a7146a526c1984a35a93228d4a5581eb03da526c7275499a95a526471054ad85920b3c7674e4f9c9e0c241828f049c9f191c31e86350c8638e41838e4ea95707b40f480f0a94f14a421c844b05fa07ac22081ed03d23c8c7078f291d5e0b44012825306623bac51a830b293b03c471e45298872112c17e864703d618d40f6949d1e46383ca548eaf294e15942b3802504a63bac35c86b3051a3c743d88528a94f3abc16881eb03da529c29e853f1e323c5401282530d663bac271851d293f0a2c6e9549d8872112c17e949f295e1104a4e832f293a191c0f5863503da52b41678a35069252a4a508025148a1ec42b294aaa95307ac0f694a8a95f527c21c844b05fa527432386350aea1594a5594ad9c160a1c1498e0505063872a55c1eb03da0b3ca5394a50a7a4cc477c8287000d52a61288024a94f07ac0f68a3d00495296a52853d0a723852a52ce190a7e3d62a51d4a3050e0a746e754a39d4e0a446e554a1a9420a7c1498ea6a9433b241438efca93f52740f581ed1e02009412882871d9d52760f581ed2937094c0124a3583d607b451a8024a9330b2c7024be784822f9aa4bc3a304d51cfe39f87430d81525637186e10bb9524e12a8253065d028e32f80a30136192421d8204a92308e411f8aae832b06440ca8024a91f16dc2ef548d857e0cd2a45c48d0cfa065c3105489891a061410854878cfa061c10954858cfa061c31042db8c7e18e42ff42d785b610a416b53f58b464fd2a41cbe72903) (ReplayFast.packedGroup 6 0x3be4097852903d607b4143800704a2276601f802493ab00fca5445c79eca12747a48075292e3eba285c7a90e9512767698f491dbe39da097c50b0a5207ac0f6849d1bc639ac294850b1e5212747ba812f1f161e346f18d731c3a07b40f58b5d04a600940138f5d09fe14ec14e8ec9009239bc4ea85c71d2127563af8ec48b8f01540d589d4825f14a4794850b093a378c6b98f751c3a07b40f58b5d04a6009432381e70c6a04bc2b08f5d0a760a7476480491cde07c456c412f833e1c9c285849d1c3a07b40f58b5d04a600947948529089610e4371933105ee3b2412482c90e9e012c7378de31ae6387401381e70a62136c2be8e47160e2b344ec8053012a2c2409785c6893b2d74794819f093a2d7e36c87270f521c3c3238635166e15843a44b1184a6507224ec19f03da07ac5ae8253004a009c79485290c8e18f431a86431622158424e875f268e50d439485ff267633bc6b98b5f1d1a3e042f88ac1836e10745604b5f89f218f432185ff088221845af8f651eda3a243c685f116de2dcc3db8f7096bf18f432185ff09f2110431e886116be38b47d98e9f0a761e3402a81b713ab166c4ea808096bf13e45af853b1c4a38043c685f116de2dcc3db884f1c5d2d7e5af85f11d321e34a4e4cef8c7a190c2ff86470c6a15846de8ddf1bb63724a568df30a7617c45af449d962212747948cef0a0614247ac449d912a1c7c2948f29294a191c31a8b110ac210e431e84411e9a12d4348849d054e3cf47a48f391ea614ec3c686871b29127631a863d0d2238647128e131c5e1e3424e86871acd3d36a5285291e9a0a9c7094f4da94a3ca42948f4d054e3cf27a6c5291e5252943238635162215847a682a71e713d3629d85291e9a1e341538f489e9b14a431a8643106617741538d8f0b923d32a52c8950c8e3ca431a8b110ac214a46de8ddf1bd6376c088878d0a76527638f8b629e5b20841fb4b1196223cb2a4cc8310bfd3cb62888894962314a4794819f16ba10e422581ed03d64cc417b8b1103da07ac9988509053a001a588c51112ae07b40f58253004a13143878dbd1bbe37aca538111059250d459b87b728e620846fb8b11109e37ca677cddf09f6376a5aecb5d1b9e3ca46ef8dbd1e5a1c040cf85290c8e112c0f584410c6a190c0f6828f2946375c12893311dbe15846ed8dc50bbe14ec2e5941d066237ac1838ceea83b1b6422386430e4e1b0441b88310bd92d767968f290a52191c0f586350c8607b46b98291054e528c7058ef91dde4cc476f85611dea177c72e853b0b962d72796c50b0a52378c1488efc9e5314a42858a351bc6112c2b884410ae60cd414893471df93b161538f409cd74cc43c24a358e0228d40cf4c518db203743904bfb994e2fec1108c50997732ec7278b0106862d32727c33f069a2c3265dcafd163e0d6458b488f853a0a9c75a450b8a1615c4447852903d607b42829331197a1434447450b911e07ac0f68cbb1c9e4cc4282ce6b0a0a142c7ac4e6b9bbe13f46ed4e4f911e14a42868cbc997714a42258441197615cc19a8293268e373a6b9c11702123862447c52903d607b44478cbb1bb64cc465ec29f1b9532ee1558528911f14a415582a90d9236f46eb8033053e0a4c6e58dcf111e24749fb8dc5075237ba447c7291be61bcc97089710e2a1e243cd8deb0ae2377a294c5291e3a223c7888cbb055a374a65dc5291e3a223c7888cbd04a232ea65ec5291e3a223c78881eb03da009401f8cbb85463aba64ac1eb03da0214012488f8a52223c78e81eb03da00941288253173b3abc1468eea911f223c2948f1d0c7a190c5ce8eeb0e523cc43af8e850bfe325465ac4f912ad32562f881e9192a374c0428624992b32540f581ed054a3abc99880491e2a398401592d11d89223e2948f1d033e07ac0f4888f033a066c1f08eeb173a07a465a89fb89d21892447c1eb03da3a1444789fb197600941298eea93f707ac31a864303da3c544ff8e610bbe172c0d789fb004927fe0f581e70c6a190c0ae89ff02b532ee2948f1d03d607b4998828d1d5d32d627c85010a0e3c5478c8c9f8dc630da447c5291e3a383c4478eeb173b0a3414c8eaf007e374a447ce851e3a2e74020803d28a2327c78a8e611e6224c428085cb035e17c44474b9d9e3a3a14225863d0882190c6e981b7196a1ca479885ff0be2255c2919309173a2b0265ac04d19670a947574c9f808200f478a891d1cc1325636486cb1e2a01347574c378aa6138a294c1eb03da14a4012852917fe067c36c843903ce18f4220863503d230dc6e985190e421edc3dc8f350d223c643438a19097228b410f8a78986f0944757825305163baa5ffc1eb03da5072294c19f0a521c0451a4a8b8386020251ac7b90db21e2e28a87208a5314a478a8a351ba6140c0138017033e1b647078f1926d614ec380878b0f5201423c5cbff1e2a12fc36c8635088e190c794871f0f1620cc4168f2d0bba17b479886d30b924fdc3eb86c10dee2a2c495872311091e2e78c863d0c6a3cd434886870f1636525ffcf190db218f431a87210f6e3cd434886871ae528d6294819f1e2a00fc01e8e610872112c17b8e0f03ce18d432185cb0bbe2ffc78c936b0a7630dc51a4bff8db21ee4290832c8a53067c2258439009a0bdc2944b9d83da07a4079949c8a5314440208dd30a521ee42a9874c8a53))))) (q (q (q (ReplayFast.packedGroup 6 0x110431a84470c861c0c9a593091ae21f1c02280430e423b3c73986db1f3e0ecc2f283930b9e345c03e8b2a81b701d47bc857301b6379c380819f0f8e07a459b8f610a06189206dc19f0f8e112c21c84410122275406d82ff0b66517c1ba40db8f8e191c22581eb0872110431a81ed0ace4cc436e86af05fe1bf4381833906dd01d603a8e2112da011c06d8ecf1ae23c0449b82871e4524de6ca896d00ea38840238c790a2607b40f58065004a1acc2c08cdd0c7a191c2bf89370a0e3e1a6cac96d18f2144c44a4d7183d607b41298071004931e66f38cdd01b63b3c2c086470c7a0a741458f2318f23c024b6c5810c6a191c2af8cdd01b63b3c03a8e21089610e431e896d272e0be4008803b1bce0a2c78089770afd337606d8ecf00ea38842c086470c6a07b40f48d951e4601ac66e80f10abe0c6c9cb8f01007635c266ec0751c42011c2c08d951e4625b406d8ecf03da07a403580f117fe0c6c1b38f01166e33726cac0db00ea38842c0844b08720cec17c896d8c8e079c31a81ed019a031c023855e81b701d471085810c8e07ac31a81ed008a036c998855f272d036e0328de701b63c0403a8e210b0225b41738c3785223c8a06dc07101b525b6022864703ce18d40f680cf1292157a06dc0751c4202de02294a880eb029c06d8e4b186e01d47008f0080eb25b46f3805704e6036c7258295189e3d140358d951dbe39cc36f896d1bce00a408581eb03da4cc47b0853b03e206ec040889f25c222a403a80b71f3e0b14a4b4d9592da379c7678d951c1f0a947c34e0180d2067c6fdc31b16bd365606d8e4b014e3654780831900d204ba6cacecf12da35c61458de6986f25b42848de692db036c72585810c8e18d4053856500be30dc0cf831b1e0236547b0853b13aa3b3c1468f8709f625b46ca8f610c6a190c01e8e731bf6177c6b84dfb8a3233761468f8681b733742c086470c6a029c2b280db1bce36547b0853b01f213e428c8f87235a2f2a66ec5810c8e18d4053856501b6379c31e80d31b2a3d8429d8065033e15fc66e8f0103d610e4223864303da37ec012803d007e39cc767828d1f0e24dc36d8f9f076617941c985cf1a3537ee3598a83126e13f47c34d9580ca010467785130d66138a66ec0db1bce034c2c08647014e18f4031819f10ba15fa06dc0a701b633746b9c071025d337606d80d30b02191c31e8c7998f215fa66dc06d15170f8497848b1969209bc1d085e081b73c04014805301f2025406985810c8e18f414a8c4f05220a2c7a28f231d9e3b7c36f8e7319b6036c45888a10afe1bf43d9872109f22a2a66dce730b0210e431e84410c6a190c13a830b1f361ecc41c8831106e3eac34885d11f3e178434385cd097a45046a44c4f9e020a647c34c3783da07a402f80f097f70a346e549d9851a001a285c1e703d227640f381e90a152fd657a821b15b92d7e038934696bb23ec4924a358e5217fa4ecc9d9159608b456e49d98472087c57a498393063bac1558efc93070a4414c8f1c92f30a9c77748ab825e22ac0358dc092c3007437e941c92a7258409d48ab825e01bc6e48dd300e2373c182844101a6112c197851d03d2082c57347bd8e4e1c2422084470db22c449c0881507ed14a636c87208a3b04bc28e8e0f020e03d46e9805f1c791476089810d020236f402f8dfa8a17520c5a541758dc6010428e8c36825f22ac2948979025e260c01e803f02ea14a414f8e051cb210e4225812f007e0bdc294810d03e2142c294819f0872079c2208953159a1ef41a884b915a9260e0f581ed004905d60ba88ab0a5225e612882532941254e0978529089607ac21c81e703da2b7c1aa8025159a00fc17b417583d607b4012812f11563874294844b087200fc01e82f71d9239bc164810d03ce05d2455ca350a17067c28589831156254c5af8f7492a704bc28588ab13061c24294819f280a254c372803f04de0aa420b8f3c92a722ac5b78528915714a44bc819f0a1604bc1298cef13062d7c06c89d903d607b4012803f007a2d745e5892f11560a7c71a89531cb12d7601f8bf492f3067c28586470c6a04bc1298cef0ac2260c5af852913b2112c0f5843903da3d7429d8025007e00f417b8ec91cde0b244bc49d98a16260c0cf89d916be38724ecc5290a1604bc12981eb03da276414f8e0493072d74097850b04a614a40f581ed13063dd4012803f16df0a7c0034983825e142c12981eb03da2764294812f0a162d745b786470c6a094c6778561089610e417b8bfb13062fd67ae829f1d752dbe4ea8bf504a633bc5b78c4f09fa38741648ec8989f094c6778b6f03d607b4012802717f60444164853b1d9233b48444bfb9c0a0a7c70e4b5d825e142c3818b5d28092fd670c82c9000d2dbe5b78e1496bb110422388b30a32024420e818d1e592c1e01e81d88a1704bc294819f089610e40f384410c6a07a45838b5d05ee2fec285833129421b6438088b30a321c849ed87b70972336c1a88bf5043e313a66dc6470c6a293c66d8ce119de160c2b08cdc8a1714a45ae850a97f7067c294812f16ba10e422582f729421c0436c81e903ce110431a88b30a320d1419e872127b61edc25c8bfa99df07ac0f680410049142ea50819f0e4e10e42258b5d05ee1b642854b738d7a1d3a5b7c2c91d752d764ea812e9613112c22081ed03d203c42be8330960f) (ReplayFast.packedGroup 6 0x2f4c30c8de31b961b2c2828071033e14746e0875f1b9218f432181e90e5237cc2ff85f1283114160cf85051b8214760348aea8a0b067c3af8dc903ce1abc177851d019a010c02388b50aae37146ed8df71bbe14140d786871f491abe07a8dbc8c33067c5e980710a16067c5e9875f1b2a1864764802d036e015431e86430e523e4c2ff86af12d2227465a808092d317c40db805528760f745af943506060c6c1db8de712d205e2357c50b033e2f4c3af8d950c32079c5758de701e603fc70e8f7505de155c0664619833e2f4c28586190c8e18f432181670d5e004439489770bfe2d7c4ab831b0a1e15fa357c19f1ae22f4a30cc2a517a618f43218ebb0c3239640388b5f286a1d7c6b88729063617fc74080431dba379c2f88e0501e62b0230cc2a5038624742e58931261e18644af8edc8c33143430c875f0be23a02285c19f15fe1abc2858c948d5f375c3578de295ff067c57f82590dca02dc1748049008a009c026826b070a2ffc3e08b6d1c26529c6eb8dc51b7a378c0e2891d1c43172c49f4e13833e2bfc71080531c263d0470e8f5d0a06073404a80f301022274a1d941316bd384e029850d055a398c7098f3903862474079937c97ff2bfc008897717fd2bfe57f8de31b9e0a5c6eb4e219c8e0ab47204cef99de372c6e782891bad22d63df88b48a3b079c0f6851c9c1f3c141458ed29bf73b941458f0c97ff18f43238dfb0afd2f4e5ff8bd31bc5380644894409bcf391c1528e349b2b3a441528e8097f70ba43a54aff95fe2fea677ccef05420a547534cef9dde0a2c75a4c959e820a9475a450b855a142a5ffcbff1dfa0a2c7644bff85320a947534bfb9e820a647774bd397f6373a57fc2ad052a3bf2357c2a3055a372a285cde305423b220cfc50b033e1abc57f8063286a38046b8803d01222e760c681d895cf1eec38185288d5f2bfc573850b1bce067c3578cdd19292bfe573850b1bce067c57f86af0a32325257fcae70c7a18d428b8d710d2602140e58b9c95d707b40f4831b01e12b9e285819f03d22b9c5758bd315fe18925e9cf4100c6094c67785011e712bfe031825319de3ce431e86351c02145c6b886931e7a00f404286891cc6523c5e94aeb90ba191c31e86d90f761c0c18c87210a4215fa573c50b1bce067c3578d951e81147617780c68a17067c225844103d23884285805f00c60cbc28e8e871e223904777810104160c14573451d8a16067c22384411c42018c1f9805f002210e42598e0f15fe07a41058aeb0a3a040c0808bff1e312bae576840715d52bfe71c828f1c79275637282f304d9142e097803b13aa11040cf8439096607ac0f6802504a6142c57f4e2183d607b4030812f00762754710949b15fd3886030812f007611040cf84390966142e04581eb0c7a18d40f685210d26142c71080249c4b39842e58f1494d307ac0f68a690049383e741828f05123a146f38e80992b3b241448efc8d5f1abc15182971d4d1abe75a828d1ddd067e31e86430d5e074c032819f0e5217fc4ab82531929142e0f381e917ce142a5ffc557272d2ca620e9404833f1abc0e9863d0c86067ca4c88b2833f01944ea86af03aa112c22086350c8607a45ff85df033e2ca428b8d3f0ae618942b8850106723e2c77e8e6f1c3a391c18585cb01ea2c6a594c9d503d618f431a81ed03d21a4c7078625010a00947108689165138860f381e913ca386650c821d1459383e27d85011ee92ffe03286af03a6075431e86350c861b8c020851326ee2ffc2f084f7105617fa0cfc19f1de9313e19c83728d5f0194357893b025d1abe62781eb03d2379c7078e8100c206746ca8ec90d5e001c28389fa9c1f01946278d951c1e13a40484e0f83d607a40ce8e91051a3a0c700c85d0c8e18f49a389570636145c2bf4de7807e02da6cac51919b930de5c08c3699bb1eec36c832c989f07cc008803b025e18f431a8c4f09621a540d98b9c989f079c0f48b81036630de9b38aae973b07a40f3869b27192ca65948006969307ac0f686bd00492ca677c828d1ee92bfea508b9d1e391ad635a874a8d5f145c048419f9d760a347ae40b785d2511a03ac0751ef202dc5a4819f1d9e02dc03a8f790a2a383a0cfc6af1ec202dc27c80751ef22ca40088027008a00fc024819f1bce39cc28a8f870386247457f8935114a0a640408f0100a64d1c18d8e4a95ff2ca401f8de7002201140cf8e2101e62bfc7254b2980ea3de405b8b290a2a3e1a594c0b700ea3de45948b498a2e379a594c7111ae2313a44ac6e916911abe03a8f790a1e02de05b86af00d6392a357c0b70d5e01bc74a46af986e379c66e816716523c0444a8f6100ea3de40f38441088e07a435780911c42082c56581f11ce607547a283f307762baa66ec8951ec201d47bc86af01ea388261bcb29112a3d8403a8f79186e313c3808c798f8e2cda61bcb29186e3c02594c071016d22560f48625112a140c6f3496d8dbe2e5a44ac065016f02dc7c3896d1ec2140444a4aff83da07a4078831b1e020a641468de7007e3b3a4b6c0b71f0e07b40f593311d9e25b40128253051a3c024b6c1ed03d64cc476780b71f0e01041528de6926f2bfc0578b288d5f011c2aa939681b7112c21c81e703da0324066804505f102de06d80b71a7e379a05bc0db0d5e3c0414580b71d9d1abe03a8f7901b6146c7b0844b0872)) (q (ReplayFast.packedGroup 6 0x121ca4249618cee1a524a9d295040a026c97e493f8cd6437a45dc5270b4215fa2d7c6590b5e1a4245ac49101de0862455d1b90ac1224e2359348911f206c1fb4883832e4aea313c6590b421a421e1d2a110aa214431383c300ed205e2d4857f0c621a42018c0950062254a3dec369257e12d23cec4770eae0d348c047858d0612542e8476f8ffa4d3a3a0c185091a0fca391c76b01a11b2e95286248d6b0cc419a809b24ad1abe233911307591a1e3b988170bad191e29385a10ac9190e2d486908c7b012c9b9935c8ab31dbc360454f8b46509a215c495233d0f462a785590c910f3e1e8842b079d18662e683930275171e36488ad2815155e28b8d3e8487012c12140998d8a026228ec8b30cf2146436e9377268a19742db94448a171b7428889d100e2139499d85058cba149c0bb449d80c204840e781a0888f3f4c1438fd085ab086c1138adc849f1d1c06441b980d62c220cfc70102e31ee429440d78a1e327a02cc50f0aa64c82013c075004e016406b898302e202dc6b9417182e232cc78e417185561e1206bc059033e22ac6e98de3016e32f202cc19f00b202dc09788ab02e201c406b4171906205c402c80b700de04ba0b8c70100b202dc097801105061b641378251088e190c0b883a30bda1b043a0852909da04ba0b8c6d900b202dc097801104de067c455825108961104223864307ee035c034827f066a1c9c36087f70bd9035e06b89791dd5035e14882951e2102de02289d480b3067c015870300b2374c6e5829b1bae0f040cf829b1bae20e46fb8dc90c7a110431a8643106217fc6f985d10be202dc3dc87a91bbe1a446f58687109e36c205bc19f0be20a6c6eb88391bee18f431a85290a2a035c6ef4059833e00ac381863d0c860164757888f07823a0441c88310bfe3b742f880b70a521454772863d0c6a001c06bc6910f3a1a1c6d640b79dca18f431a87b90e3e001c34885090d0e360202cc2a1053a3c4405b80d71072016206bc44b0882503498c8728816f1c0c58840599e6a110431e88371e620f047428703089618d4321807116be35c4588812f066a17fc984804700864be471285f10d0e1a442ee8d9e8057528c775949f1d5d009e03a802b00b205c405b819f19de110431e80d7004e1d4c43087bb107237ec34586350c7a06e4212869503922f720dcc6351bf618f434a84bc816f1b6417487bb0d6a0ba405b81e1008a1eec294874d0b3e4daa06bc171033e20c46778829016e012406b40278f761b6431a80270e4e1bf429487490e96167c177851126c5009e0b880590db23c147078fb305160a5405b82e903c23d2424e802704d63d94a4b83850a063ebc30c85c682e3191c31e851d15ce05c43818977063a01b43de827e82e314542bf405982e220c402c863d0782190c2ff851d00e206e20b8c05915ce067c28e81711b9201b427481b9a806191c31e933d0afd05c602c819f02e250d40cf824d1b96059c6eb81eb0872079c220844707ee20a46f783ad071e06e40b1804b1bb608362e48d228373016457386350c8614442ee41719bae06e40b38439088218d422386431b8a076ca1a83f7105237bc2f083af0b9a0e445d84059833e110431a84470c86373c0b88dc900b237140d7820d1bae33bc1f981db05120eec05b81e1294e177c2e58bb8841b37246e281af1b9e18f422084470c8620c42ff83fd1be60f1c2f881d7177501660cf81711b92373c3dd844b0c7a11042238643049a33bc41885ff07fa37cc37d83c70be2353402c8a6912c237ac4308d510eae3354076833880b3067c4188df3004e012c6ed8059049d05c60cf8dcf02e20834677824d809202da106c19f03d607a44188edf03a237cc6e586fb041a0edc1268ddb13fe016401c8011033a17a4127c8370d3e37ba126c1eb03ce012c20b815a841b07a48c74171833e10e431a84470c8637140b881e119de372c41b83b31bde17842e683931a45078602680b682e3067c6e28ddb00b205c441b8cef016e00444148dd71b9e07ac220844703d20fd46f981a5077a1bec2f48d7a82e301640cf8dc5006e12fc6e7824b0f761b646f786d327ee24ac498899f01ae20c46f986fb0fae510444283930e462fec6e540d7833e10e42238cef075e0ba4838405989f23372015c075033e07ac0f4850b0a0a096437280b705d2012402294970022009c026826b070a016401594a71bc637146f786c90a02035c2e5893125ca4c3c4cf9407288237243eb8df307ca066c0d281a7263500ae0b88e6f1c3a3e3c7ae81c30b961b4c49f802a82e30a642868e0b1cba3c2477a940b0386388202cc0750a0a1b94174826b070a142ca4b80b7009a01242f180270022011412c833b033e18f422086430ebe1474394897710c217fc02c820d02e2391c7198e531c8614340f0940a841b3a447448e571d3e1abc74d417182e217c47c98f6d1cfa1b2401581e1a5ce501a0b8c1e103ce07a40b8824d049e28fc50b8a2b153a117c106884505a905c60b88e7d0aae38b20b8c0530bc607a43658e6f1cf2399c6fe850d0de6502c2e4869f097e025449a8c8102e2224a365c5571c3a38a470a86af8a1a502c30cc7d71c01155e0db805301e602545be8f5d1ed214349f5934d0101016631e86430bfe009ca538dc51b7a37246e08df3097e501c2e5811f012a01642f888bb151e220a282c50b033e) (q (ReplayFast.packedGroup 6 0xb1e02682c69a731b644214d0f9a1e341c2068d389a1f100c2038d0ea69b005400d8086a6971fe43604941880647aa3f9c04512811fbe010801701911a863f986a10fdd43c6858903b01e643c2743d3471d0e032a9a4c3af00920eb29a3c0190022032a9a2c1ed08a14cc601d81f48c7f19742b3863f0bc94cbe2348bc382963aa4a254409881234e42058bc2a63b50d419c531b852e4092295c2bf017614aa98cc6df0db60ec2983c6e10e954c060368332a5f30afca2652e984aa094c19850a7933a429a973c52d02ed4b8e33d8860a5bb1b943a552bb900a215a13dc3790ff61fdc13d52b9909650423bac7710eea1b02953c193031e009294dc0ef12f23bf4036832ea14f0ccca4682790049263e424898e9edb010c02283b09dfb3db419a42c38cba4cba050c0a105853bbe7778efd01e603fc85352918b7e192272cc6811cb1360605687350ca2151a3a8c15908d2079c33088a712521d446c08b6ca4af15fc2969290a3774a6c49f4ea9a3723aa41d551b987561ba41d751ad891a0fd272ec6811cb9467e2348155076201140ff511380de068264ac37919290f0e23f88ff07853e062448f80a1d30adc16950df8e064c1a844c87328b541ce38f88429f6711fc3ab83129f5f121c9524fab8cba157a4adc48712b53e9623c847f1aa93e7e34092ae92b7034c4ad4f9b890e4a7a7c9c2a323a93e3e80b9001054640727c5c87b06dd3e1e32086330bbd3e0643a8e0e8a8f16341a7847f0eae151a6b3c35d06c2359a6cfc43f04aa367c2664e8380763a0a0c1c18322953d367a6919125c640b27a6cf4d05320a948bd4f79a4724c748ee4f7192fa25ca7b6c775280a0cba7b4c18927793d961ae834719c13d8688584b49eb340dc8ee828b23353d36801828d20292cde2338263166d3d1624384b69e831c243bc4f3d84fe4c7465a87032062481c156922a9e7302e40524f35854e0aac14891e29e630a3c80c4f2d8ffa4cb2794c3df229517b62de88130fee17b2791d3b307e21b0278ec0d1105e32ca78ac37907e53c463408f0c849f093c17b4f0d8c42019c9524f0988ce055405f81fe9e03021c49d803d03fd08560f4821504213bf67ea9073021643a277ccef51bb20aa46f24ef59baa3c4c1568f1e9ddf3f547e280f920553bae7898eed052a375276fc04305f53b7601d80889ccf399c8124ecf9eae3e641518ee69d9326f449f4e4b9c9642da762c05f0116004c07840318b9a00c2266c67f0d0e15642664ebb8dae3e92753c1851d4e1d0275ad1eb204a0a848c44e478d02188472392a49d4f0fdc386934b00d2084274fc2750816405a74dc37910360fd274cc59313713a5603081a09d2324441e74e8d891212da744d1bb251d3a1e00a81a09d0b018ca024e8380320322740c81b0f0939e62e492469cef01e48234e738cd62baa737c49125711da63a287689cc312447304b37817e0bda3b5c76b166d39ae0628661284d399e809828d20c9398e73181a0881310242038bbc9cc70dec09083aa881310246a94e399c72354a730c76d2601397621e837b1cb30f7c9524e57830e0762729c67912ad393e3fe815307612eee2338bbb0755392e07990469c8f05f41ef4e21892a3882721c2c107e139064bd87389c7b10fc17f4e0f8ed6383a71cc27519f504f602f806703ad04e609e8003027138d612b8d949c67061c4bc4e2f8a7e48fa716c84b057a1142132c46704ca1fec1d64e298cf24fd21e1c3c3061d025e0c180969c4b017c0454e2187be4f1a103c0c5040d387613287fb076138561b687ce9c2705f497443df81d60f7a707c67f099926960ef89a503b1382e2db93d6933b03b44ce4e0583d60dec95c4e01861a10bc1e94dc181d237026fec263029e0ec26fdd3b500224e826f7c2ff0f7e0bda6f5c06d2695379e34192ae9b9f4b7439d4dcb828a05540124dc98cba134a67cc34b06c633e26e2c445086e0eb26e0c0e3004936f63108129034117b61be85ec9b6338049624dad94861b026cfc37d0fee4d521f8c52d07e136561bd8024840f19841034d81828a00926bdc3311ae20cd26b9c0470a45354694a8d51040914ce961853308a10a0e02282829ae301a4a024d518086032a6a6c205252a010c9d04cef90de1c8a4c7c37d08a1251e4a3898e99ab114496182bd0d8132f600f81a0996b018c97844d389a6157a1ccc39908a132ce341849510c1254e32f8952993f1d4c3d14c95891a1142477c04511dd05662348158990318fc2af4bff82a6178a5fdc94904da00fc291427b8d822ec413d83f49777111417f4bb985f60bfc15c83729763205440f86c096fb1d8c3b386c096db11a494a4b378b4e1f42588c6790afd1da6233836704ca0ae417c47658eca1da43604b0988fe50fa40bc673102d1ef624287bc8f3b219c3ce4619806a18622e3c50d0b8d028e0f380a295ff1404a0b475180261d42575c47f271522ae29388aa81331bc404c450b9ae2142a16ac22305a92b061a58e4e953b16fca3b4a8f8b6e51c2534c241292128fe23492a68a4b1304292493f88fa24fa45dc6731175189e33986268d0f19fc34346478cb2191a2abc0650aad28ae3749496942f1c0459b49ff8a06502a0acc65f02b1275636f826e93a3121c4d8492983ce24a24c1c465040525e634088b484871b9c1214949809a25224abc07112ad217e026885e92d3) (ReplayFast.packedGroup 6 0x90411c8ad6a96319fc6598495078a188266ac46719a938be717924aa95f005c06754ab8dc6137aa54c03d0765036e06d812ea34307540e982f4873f00fc7124399873e0e627c7d1a1295652a414682a51f1d52ae8d082ad052e3e3aa54d005053245f28d0d1a129520a241508f8ea953478c145903ca34346848c18295201552660a7814107bd29a63428a6902ca2b541198abaa90352048e791d5055a4052a40d481205a0a5c813548185320a5490153c989ee1adc2e053ad97ce520411c822d15954e9e2b581769d1b2bf47464d95a58636542284e8d9d1a324c1a98b1695fb0d7457e534b8e8e168c735528f844e27d28dbc479251d3b7e342939f236e3b7a95dc62f025546de113823f15d93b7e558822d15752bf61a2835115f932f600c8cbc9d1b0d1c19e8b008cdb006c0088162841f19b40b9820e9d131fd49a547758afe19242dc877491ef4fa447b8aea9c9710cc2e8421983d20f3c10c4d9fa5f6077a6b3c25b06aa466a1e6c3cd01bd34e61938b768d771aec3a4488d86ee2232193c135064e14a46b44d0fa79a42640ff4135826a109419394aa951f197c54744bd8cbe081209ac4bd026a2e962328e8c9207507436045298452322a1e7c52908a10c9e25e8847026a1a0c24a862112c6079c19383cf08d2052ca2584232586026c04b83e58076077a1e7c135097a1e14068849512c61a0c3a983e501be1884740816701a620049798d531ace38e467d83111206244468783ce864f12f424a83371d02211c09a868307ca037c6b386211e1a079c3118e95024e04845d28469064e11440ff8d9f05c21fec1d94ba58812109c813911d03762f721f2c3e51d11204605f814903fd188e24a8e81066e0682294c3eb0c45133672590f487cb12f409a84651e8a10841e6c78508ca3d1424a86830c420f94786896301a2079c423862308a202849fe81ff066e4cd209ac4bd079a2e940b2892717664aec6b3878510221a0c95780d112c604d438284951c8e13341338d391e9a20c438e85291dbe077a69cc267236e00ec17d86e11a714e969b48fcb021a40aa5decbbd021e04547e352bb974a249c744c4bd06420dca5ded0b1020e40ea5d9ca19046a29e25d2c3cd097a122423184b721fe12e419d83ff083610942108bb3177a2e9434d837708f209d43c280d112c620043a980d31d1146de0e986209d2b4d3474a50f3807e021a86ac01f003603c27bcd0e121a60a348794c71a5e60dca480c6e90d811f8e12b8023003a06741fe4623824e0c4a1e6cc710707311c11a8d6886271f8c1c142d386ee11740f182b708f20c4c18f89011206188c46692db122207dc169838d079931c625e8c7109763cf6979836e98e310949e444bd897a36e247dc47d100a4aec9d2928e91af117432990d4897b235c47d8db71ad20d8c11d822917ba322c97a8db7097a33ec3ab841d06e638e47bc48fb91ae35a41148c8b25ea235c6db88fb097a33ec3ab8d690452322c1b18681255e354c71c83731e7a101c8f54c2b8cc20524a4c4927924e08d41148bec924f30ac10e8c70920f249c49f48fba75a235e6db88fb21fe235c67d834f120e1094a554907a1fe33ec3ab83ff090e106c6a98e39236e241c2128bdca36f354c1bb84211a55241e23f93a71b5e19f431092a502ce034c1e491b70621235e47d90ff08c636dc25d84b7067611bc24384831916354c67d8e39043a19bc06a8757188e0c4494c8907120a365c46b89c10b1a0a141078857077e43842b991e0a5534aa418848fba952109447d84bb19160874623846528d1316662c821d181923eea548425295e52a4243945b12d236dc25b845308ca33146958c471aa636bc0f188fb070f0adc1c354af9f3e52a6a5494aaa95b05cc9b554ab97ba088c64554a9a9524f225d9cbb3045e305a5d2cc0d045e2e925decc1f045e2ef21c4c18b00be077203bc1e300ee0e240fb420788d6081aa54c0df294f4bd41b754a5890e4a4aa51c48715e552861469054a93f11f495d485f88c6450231fce07285e4f3442f90990c7d51a6a3484b6a77b120c9de549d8e820c6ca44549b86164772a4cc0c10401525e97a8c8a92f3065c4bc5493902620749d954918cbe05daa47c4c7247d060e1ef8183004952362df812b089219229bac70b26e9223615b845b1119037e23280dea907004c00f8160a8ef208441e54719b2e331439a8db6a8831a040f392c30cc224a429381291cb150fe2ba9426a87b1b943a4541d80420074078541990324fba86cc47921b11f963f285bf07051f2e3b687ca864b18b4192541789164b2a9d3c47d257620140b793a6a82711f4a1e83d2a82312440779492a81b007c00a80c8a817007c06452bb8cd64aeaa03c7571385500e3e985750f95262e4c58970a78f208442053bd883612d29cbc48725d94b7e24392dea71b00ec064538b82de4daa9c0c805124125963a983388643034419089628b8b1c043604389871a0e242e282d2901f010c4b2880e80ef116c03b537d90e61742193c1e9108e1254341896301a20cdc3108f0d0342049c22880a1864e028247dd2f519f50e1e23c87570cd6247a03bc8cb119e01dc47d842f070e0b4a9b5c47d100a4e9c49f487590ea1c8a9b3c2f70dca0c52197c3e7065d216602289d4885b1fd442c4315807e09ba188c315085a0c429aac18d16be50c29a7c18d0125)))) (q (q (ReplayFast.packedGroup 6 0x16446d98821096a50d48f4901723be17246d485e302a227b22c8c6070c0636dca738da8896b36245bd807d1aae09d467f848528c2312ca848cc906a602a425a947d2072375c8218dd91f8e13ec2e480cd207636a44078590896b53ac6978c4b16f65324664825b0152423a09ac135105a1bfc41488310d621c7436f871b0db21b7425a8f61158e184c305861116ee2dc45b585f58bea195c2ee4f619ec204d441686ff105220c436186b10e3a1b7c38d86d90dba12d48078b7110322dfc8208b770b1e2194a788d66a0833d8409a882d0dfe20a441886b10e3a1b7c38d86d90dba12d4a7394ed1962435c5b58b310cb619645708b650266131c89491df233a19b4145904ea01f181c3018b7729ce2daa7b0c135105a1bfc41488310d621c7436f871b0db21b7425a8ee516ee539ca768b6b1662180c2018b7110422cfa772c60d0c0e184c5b58b71158e393c4108b3108062cfa658c94d29de077209ac135105a20a4418871d0dbe1c6c36c86dd196253b4a7389b52a1653e41b78485280219b41e281d89aef411c81f877f208132c638e882d0dfe20a441886df0e361b6436e80910d6212d42c9807d1aee32c4823903b207e1dfc2b890409aef404c80680070efe15c48074cb1905a1c7437f882910621b7c38d86d90dba024435884b5051232c441094350b2601f46bb901a99630a242c9807d1962255c6bbd5011d6a1dfc2b890209963255c80d4135826a1c6c416883125d904d641688310d861c7436f871b0db21b7437f88290d6212d403e8593026a32c46bb8ee50d16359a772d4eb1a62100c6ac848328c208dc6264d77847a2f8a658c71b105a04d437f882910621b0c358871d0dbe1b6436e84b50b2601f44328d6719620244a7d906d1bee37e482e85c90b66181c3098bd50a0a2f626b3d259208e493c92391a70c1a16cc01c853109a2155c2b8892f216e496c4be82d10e4a1cf2658c82d105220c438e86df0dba1b6437f871b0d6212d403e813510ca164c65890131dce3b94003860d0b660f1445994f722a6208428291890776352a658c82d105220c438e86df0dba1b6437f871b0d6212d403e813510ca0a24a758cb1071e41b4a7b91fc996320b4418871b026a08dc1158c191c26318a25acb5906c2540c7b084b51962346412d8d672326462c39a840f080635dc5e78d43101e206c6c288651b15540e5ac9503179e18941178e131869540ea818cb108c653f2a81d4ed1a322d64162825b06de1214a308c350152540ca64908f046e1894201832722a2350aa81c2c52a061cd46bb880f046e3612a87c53f05a2326a827d04f071e40e2a86d4ed1a5d542e1e281dca9f753ec829550986ca3d82a83c23717dd54167a284bb08c60dbaa7cc09106ca53e49db4f3d8cae17745abc6370d2116462d98f3d0a0a20922c1c59116ae160c5b145918b22162c6ba466d8cda2f7aa64d4c91a7d12d623094bd0969540e0ee894d2a035404806903f0512407aa80d50105420a548c25501a3460a2c8f254ff854e0a848c954fd9e8a1892a7dd1b30542491a5a9c58f0b2a2d4a940c00725020e3c92754f9936a0dbc231945f087e155c17f544fa89e255a09bc5c9026d53de37f94f580c65014a79c821116553be58381f4901f19644da836f29ce53ac86b8695090a53bc31c94610ace53244078d3f03bd3d862318f60a9e3140c92354efa7c6450441254ed88c252f425b54eba97a516aa74c657221d539e32b94e6a5db12ec24492ed1e794fee32c93fb0d21539e2ee86370d29539621b84330e3a15cc98e83391042255aa71c483083612caa70c6572545537e0098011010a367a047d4950e92212c047538b86ee4e2aa6ec5a526c1536e1ac84a2a5f31a049578ad29d974bd49d64e9b84fe4bc43568eca84d709a413580110d5a501223dc4171d35083e23d820e9c2711947a241438286384a8a7c65712c1390e07392f88ee31dc472140f988f2453a005c0f900151ad697486b4923f11f448f400580ce001271ac4691b9638d41d94cd388fa334a66cc47708e611c466c54d99ab6184c5e354d7847e27ba947c22d251d393e2118e4e85e3050417854d5a0560a2c8e94f319e62477c14890389e630a9c79854d3a052474414a91fea9a3199c3348afa81fb3bbc07e80f7020a3f2aa67c63b0c8a15fa6e2c2431b89533608b81111f79532e03784f6a993006400880c6a98f1c3c36054c59ac618046b254c3990e180464254c1808e138a588cb1109ed3c8e152828b23e10af636082bd1e4552fe35684f6a97b10f421983aca9771bcc2e3401f803e005406554b9850e0a7480d54b784a252da1cccf4d07323c7c6ea8ef985323bb277acef91de94e26230938885ab1a1416a4c9583d2325277ccef9054e0aac7a154819b964a5279acf3529014d4e2c8858326a552de12a82f8a96b1b943a74f6d9eda4e829d2c72f004d0bc62df82f0a6a72b6411c8b449b471b7427243d388fa4d4c1e94aaf955e2f543048da2955f183c3008bd885ab1a6c16a86850d362ac41198aca85ab0b541108aaea6d33f1c8138111207540f67e590570a7e41227e2d3a526d2043c08c8fc49e6b3cd481e82930552405a81ecf35203a0a3c81e54b388d238d41d783ad04a2372a5b9c4e3002e1b021bdc6b316e50bc61bd82f0928f251c2cd40f1802600440784ad795ae2d0c11b8c2495af) (q (ReplayFast.packedGroup 6 0x4d629f8033130224ca07bc831105a491c01686ff09f2140c27d9047249e22cc410857124b615cc87a8b97241a0c2439085571d0a1ee42d190b70666496429f80f7163100b60b9825f005a04d436e871d106220a4416950b178e5364308849e82e7097c12e8173005a04d436e871b0dbe1c74414882d01220dcc1ba82b9096a35a4a738d771ac6344c30184031aca208469d44b58c1a181c6b18d651c9e208468984031a7505ce09a871b06ea04d40b98d5f0e3620b41b9862725323b2c6b44173805a12d409a86dd0db21c6c36f871d106220a441685310bea05cc1b985b30572539c6bb8d631a261274263839322524b3c336417398e2358c0b985e284bb097c25a81350db220c4416825d0d5e134212ec25f096a04d412e86af86c22d3a12ec25f005a04d436e86d90dbe20c4414882d04ba32ac3578d13080634ec4108d650c06181c24fcd6329ce35a212ec6df0dba00b409a825f10a6097424f8d13080653cc69d425d8dba1b7c41490030e7a0972429c2a10a06463224fc83110521b7c1d8825f005a12d409a86dd0db21c7401e8065011a393c0e78d63093e18346af8cb11ad1127e39a84c72425097e01684b50db21b7c418882d06be097c24f885309a210342038411194632945d08e4f104232fc3018cc089a3483490284d10efe15c49034853893e12d41af802d0dba1b6436f8831105220b435782fb10a622442ab947c91231b6424f88290dbe20c4357825f096a0d7c01686dd0d8620b4206840708223424410881b1a4e2244433919b2476486c15085c91a32181c81b8cff11c1214e1af84d1081a101c684881b1122219c90d84fb244d134690692050f2a480224fc25f005a12d409a86dd0db21c6c36f86c3106220a44168375093e359c26888531992164c2c28b7727f62d92664d23f0a0640ea429c40d080e360c79e8cc910a6219c448881b1032180c6a74cc99a4633246a544d190d618342684d839a5633246a94d67893e00b425a86dd0dbe20c44148d6702e64c642f18d23081a178c5b58593000e49341c9912a9acf20b438d802d093e183434c8d3898e31614a47449f905a20a4418871d0dbe1c6c36c86dd026a12d40168375093e359c6384d7f96fe08d46264d778e3a024436c86df106220a41d8846728f6053c0e782ff011632c47414c7198e2214e40783cb0542214a638c86718e20f144488d7700fe07745f14891881a101c6988cc91ab1127e416882910621c7436f871b0db21b7425a802d04be1b0c4488d7f09a20f1424f4d778ae235da24fc1dd093e360c03f8d8983663fca6c1cbd529ce2f726bfc71b026a0dd46b3c37305721b6436f85570ae2539417f4d198072098267fd30f0c2e31ee2f488b291231604342886b09a201cc6b382411dc91346a7d85032026411c8368039081a1a849c2826084bf12d41af81350db21c6c36f882d058a097c63d837504bb00b425a86dd0db21b7c38e86c3106220a4416825d240a53fc144902f29ee475a12ec25d04b61cd4168889119fe13443ca84fb2435134691184d1241d2246a3e82a1205240cc268c4d111221a8267fccff23fe4294144803b03ea474267fc4d11262267c3508557215931ee1af83752336464c3bf8795232a15c400343cba36617248e6425f896a0d7c09a86dd0e3620a441683cb04be48ec2e4921a90a753ec2e4906c879720a4418871b0dba04d425a835f093e0f2a39ed0290b9240ca1e5c14104bf0b141ba4141a41217248ff402d826a1c746ad882d105220c438e86df0dba12d40a0802d081a097c8d388670e79097e416882910621b0c38e86df0e361b6436e84b502820f2c016840d0e7a219c12f473d9a86206c6c5425f84be1b7438e8831105220b492e9247026e069c5ac80911ced0f2e206868510d649749239259234e203c01c825b099e24bc498897d133e1fac353873d0a6216242d99280805b20b437f882910621c7436f86dd096a0504206835f08aa20042388377005a21ac251925d234e248c1c9890d22660f2c145904702e700f44f6402d8d620edc2068d85005a20946c58867101e53a46bf402d9b0a103440c93e31b0a195c8d88d7f026600b489485c9226100b66c286571afe12746c18675076e1814016816702e631ec24a862082831acc429886710d6362c40d8d431a32101c40c881b076236146c194e71afe18145e78141029e127401681731c4231ea24ed1a50b924672016ccff093a1644145802d129a47a409b91de99ff45942e4916890a71b0c68c8cff06be101c4298d4299ff497492391a7101e00e43508891099d214e400882110360de46c18cff1b160994335841108ee4af44294cff979e51ec61a82391b0a45443124cc986f20992658c83110521b7ca5e871d0d621bfc416865927c6435c6588f151049203e73c925c8beb495492284fb0a0614fc92690430aae42d22c8d0390b92410a25ac82d10521c7438d86dd026a35b425a8d890b2236a430686031b6e36cc5bd90d70cb608d462545918bc6053462594e7047236da25acd8917c2184c30586111b6e36cca748da8826b1b7438d871d105204d46c484b517c2184c30586111b6e36cc2fa8da8896b04d4414882d0e3620c436f84b50b22120ca308c4b16f608dc6db9151043a323a2c8cd570806543225ac71b10521b64416871d026a362437f88310dbe1b745bd807d0d62) (ReplayFast.packedGroup 6 0xe143748f7f18e20e847368db10d4a1f5c3c78f83105e3e12638c8531eee24ac63846a58d924b146d892e10d4a0b8a638c04504da4f3421d84491e7e46e415682a91bc23c6c63881a299ff373c3c54a2b8dd209b4515803f1e7e0ab46f04cc98846021a65fce1105263832658ce491c7e0a4c71d4c7985ce068c13492b701991d3e425943c85d3212c37282e90e9d068e17381a298e3052c066478b80661e2a5fac5390a7639d405b8dfe975f1ba41d48b9787463e1c3ff4b038e1a0a5477f4af584562b1a561c03f074207549a681609317016438a49818d921f5c4c5871492ff18ec221828292db25c404c494d852e3cea357c6af1dfd0c764258847063a3d024a3cde90c9e3752443c049110d24ce7a382ad1bd11bf637e8eb0925719143198561016e157a34dc69b05aa2fd456149159dbe4e7c5618b4b044a2bd2475c16514d22b0c5a5823115b9238644893208fab3bdc1498f1680b313e43ea80b300b122a62838f1a913f214c12886eb0fe6225677f82911e3d2246322863303c200e42b247d58a1a214c4488f5f04a21bac3f98eff09f22afc99082c7112a1f547c8489587461aba3eac6410fd24fcc1d086af852a3d0a354c7250efa1cea02cc89110a613e46f28ddd058e2afc02c86c70ffa37c202cc8531bca1f5402c86a91122377412886eb0fe6374427c8abf0b860b1c1c288531bca1abc4bf899f052e1fc46ec83a31be1016612888911bba1bac3f98dd1049615443838ded0c7618cc4258645089e4dd46fa86ef09f201344298de50a0e378402c86af1bd225f439289150fae37c444a82971bb11abe2a887071bda4c842988949058a1bac4298de5089a10ec02c828105fa37a43579428913b37441498dd49123140442984f90a0602cc6f2485989f63dda429c2510dbe1712407c02f21151fce4258849298d1f6629c8d9a8fab141c6f045c5909621242e247c1808a0b9c9d0464f8f82193a3d8c2971e051e2e29f936c8e7b15cc724464f9096193a2adc7070aa2156a357c84b0ef61df46f4864f85d24b7230ac5711bd917e628085071eb517d69d6892715ea2d2c10f8adc8ab715c47ad45519096212412886eb0d81149636685c90a721322268cb7b0e6a2d92266c46503fd0e6e1cd8122896b1bf43d78720894b0e849e6449fa74e255a197c445065d0fc632c93d4874f118c1b584b8850718843124261892a422212fc48926f9097633b84870c410936293932682e700d436a826082770e8c3f940b580c200f44d640959d6a0a54144901280530a248ee4009906220a44168f571ea600240148095016a1bfc7ab8509249e31e4285920d052247aa04ac4f924ba012c0268047008244cc1d891a7208e070c1c983c5012a076c55b40f780be0222014c82d10623d5c0048f53005202d628e9046805320b441880f722d606dc03980091ea63d5c01688290dfe144409d84e513c600a404a851b249e03fc87a806b0a0a13da04ac073216e13340858573249d00a641688311eae0024414807301ee45ac0db85110276142c8f589e30a62015401686ff02e6493c58180d70ae642dc92c90f500520254040889f115202d416882cf234e25b49064173905a1bfc4148831005a002407b851100e645ac0db813b13c616040b9853109ca3d4c7ab824d0ab6154492c93730bf213dc035857921ea496c37c87810e4a0c2c4a3875c849b00240168511105a20a4418807301ee45ac0db813b09ca1bfc4f181730ba6197402a8f531eae42dca13802907a202042fc889d09ee50ec035857921ea129492d417380e645ac0db81db157904ee92e804b009a0ec40ed9133234e0e4c5d740f7801214441e2403985ce2522004c831105a00e48238009241a044c416883100124834923882924ba00e482389ff126a229401780f7052247ac09d805502e504ee12e8080801320b441892471052497401c904713fe24d4452802f01ee097c927800922d606dc02a808101fe042c87a90b7063247ac14591a705ce0a0a004c82d1062097c92792471052497401c904713fe24d4452802f01ee00b437f880102ce0f1438f806f129a47ac02b800924b615f487a80ff01020a2c0e191a722660944024812104da009417382dd2899002602b924f248e49744ff8935114a24c44cf930f25ca24ac01786d3101e3d547a98f510ea60a2c8d38251093e0e143f886a70faa1f6436080092266093402483a707360fc4136843f1c5900260e193eb027204ec30e80810c9e0024332858b0a4a23ac2f9449fa49e203c92389d520e2216402482e9216e158c2f192590a761e046c7425f805a1bfc3e3878a84bb06dc0b9c94d22d500e607b882d105220c4407924724ba00b437f8173241a00e45eb924e807331ec01c86890c2900e6369895125c213249fb85390a7600e492c90b7016e469a0b9c831105a05cc9278689105a20a4418880f24ba491c36980f702e6493c12e90b70a76132449789170222166212ec82d106205cc92780f71052491c01d825d24b2497405b91a700720a1c8f5894d22d61a240d9813684bb20b44188173249e03dc414925d248e1b4c40787970a721324497893112fa267c12e873b0d4e1fc41c2825f13aa469a12fc82d10621bfc14394f523d5097616282cb1f46469a0b9c0f7106220a4416925d248e1b4c01686ff0a421c843dc87b124b2496c09a8557216d))) (q (ReplayFast.packedGroup 6 0x1604495855b0f9a099a2adc5c90a4b2d7c3b68d8e899318ec320875f14690b8e09b85390f221b1439785811256016442588490c66190412882e306521c1c36086e909923bb478585dd0a4a172417a892f1b1e1a8c4be87d310f61cec1a88d5c89931bd41498f2f05eb0bd429243299e0e0a4c79542e3826e14e417181370b0224ac31d86330d261a245b08103021e39443e08e2685c704dc29c87910d8a1604495884b1092094438386c10dd20734136cd091e15073637a829704a2212442587070d821ba409b8059039a22b49b241cd80b200dc45680590992170c2e48e7b158625b2082c135026e0164425884904a237946f68ddd0d8a1e4438385390d821ba46f881cd1b7e09b42f7897112e64e4c48b89b70d4e04146e882931baa0b9c9e683850fd90416038897701b237546e181050b3509b66f286f50de637446fa807112ee1ca477a41cd8a721e443628bcb125e4b844be89710e2a1a8c37a873b1ba20b3c03889771ba904d609b8059026a37946ee86f1039a37541368dbf05ea2f2a136c1370ea6160449587c1299d073609b81351bba14e43c087530e5e1604495833b0f9a366a09ac1370f021d4c39785811256016421d863304a200fc03281cd0d8a09b419d87cd05c614e409a85c7094a0ca4374855b1c55171e19d8753089a110c19a8b5f19e20c2465842e3867601943c08753089a10ec221863305c6129419a8b5f05263bda252c09b2732021c012813f25290b8e19d872f089a10ec17e8e170a7a0b3c65c426d839a1bc409b87810e4a1604495805904da1ba417184a5013225bc4b98985122e171c72287c11c2e14f4087859a8b8f1d74181830b16be3bda252c4a50399156e4998524894b129409b42f5a5c20bd2252c5390d8a1e043928059013226dc4b842e38f021d4c39785810c66190478b87cd1e5e14e4171426d839a00fc09b87810ea61cbc2c0892b00b2212c42482510d8209b419482e71e2e1f3429c84eb1ae90ca601f826d058a1b1409b80590652385c29e80991ee21aa2194c03f04da0b1437886c5026e016429c86a912f60bd64b885ee839b00fc09b87810e4a1cbc02c8f5f0d9e14e40e68f1f05ea09b447782c519fe387a17ac6e91f2204dc7af85390b0224ac68441cd9ebe1d4c09b8581125618cc320833b0f9a07343748f9105c71774133c5c91b1d073602c81370b0224ac6ba833b0ea6110c12887f317f63bfc965830719e104de1338137039a214c34f41cd826e214c7af832905c63d0c14a8eff10a62d7c18d8e4900a609443f986e91f223d0c0178059039a27fc49a88a517910b8e194826705ea214c09b82e31f1a1c947af86cf00b2262c7c889ff0b9224bc498897d261e267c2528f990efe1cdc39c86a10a7e0b141c293cd1c3d129642387c90962220434281c90c390ca609b826710a63c7c14889e11dfd0b8e2b88266826f0b8c09b855b1ecd04de1718267026e28ac30a4137805e0b8c13382f500b2211c194898b0ae23ec4252877b0f1e1e4c7db8f2b096222040e48685026d12962528f070dea171a252d43507c652ec7da432985c6099c2b882ad1e950b8e1338711120228ac2528ef504ce24042528a2b0de20bd43be82e306524b843c582ad12db3cec7a7891d075239923c5c26705ea2404252877d0de228ac171832925c20ab44ff8f3a86531bc43be8725130e0a6415683291de50b8e17a86c500b20b8c6ee82f50d8a016497093930f1636fc17388ef279a1ba41c2896d1be1129651586f105ea1df439286c500b225fc4b8896f25c226144c0898b06522e5c6ee8df10f164b146df84a51b8d0ca61948b5e972f262c97082f50d8a016414c8ef71e161e2c9628e0d1cbe129617384a4931721245d749819baa278477c497f85ea1b144c5496d8b921a82499d2e112d924061338a2b12020aac6ee490184ce0bd43be86c500b204d448082ab1b7e04ec6f886f100b217244c08df50526257c6e849018676193e3888ef485eb094442982f51f121b9432787f31e3e3bfc148869f9456379217ac57105ea193c7b18f9d0de2193c5158de9005e0164425884904a224cc14c8f030e1e50d43f38901076e0f8c74b8fa1001e17c434f49478e1e1f9c4bf42f5889a110c17a8b971dda0a645158946972f0a4c1558dd11457145c05949e1889a110c17ad30916bd099e128892b10a63ddc1338f7b0dca0ba43f98f1b05263bea133ca2b058a3d6c4298f770d9201646c588531eee099c6bb8f3e84cf214c7bb8b971efe28ac1628f5b0d9201641338efb286a01c43af83b707c63a3c7c187d70de60bd47be89771e361e4c406c71512de27842f8880c85eb1b246c14267972e3dfc5158f5b18e2099c68c82f49b173df46c1c7250efa026472089709a33214c7bb82991bc201942b442f598e2099c4298f770dea1b2402c844d0c8a112432082511cda4b1497089710e2a02643c98f7d05323c6c6f0857d05ce01940528b9505e931c64298f770dea092c36484bf00b2212c3228849089e18ec319825126ea221c3608f831cda1c1c3eb92c5253a3df25cbc8531eee212412886e907521fcc5cb8efb052e3cfa515c8531eee24ac6388e1b1ace3dec68c8a2b1efd35de15482ad052e3c6c6f0885d1df5359e42594b49a333d6c29f87e91eb6342631986410bba17246c84c7190a63ddc7ad8059016e01149e68f7b04da) (q (ReplayFast.packedGroup 6 0x4622354c35304b64232353c00b05f11a96005844d08760d9417c41a386ca068a351c46509651a8624486a08b07160c2c48b528d4321cca30469f892a0cda327c7c71f1d18568e6923b050e47f22f7c25b2001171e00588c48b371ff45ff45998e3e02322adc8370bc5154624a94848a4b0de4247888e89d7465c8c38291202113261bc841309060fca252c487287111ee38f87d287c7123c23d43a38cb216849b043998732041c08990aa873340bc0868fcc865303d407d8fcc862f3f64083907685d315d434c426d8ffe210a0f0c4871da9073620f9388834712149bd413b8cee04e632d8694826f18b494a41358ce61922088cf3129a5036638f808a816700ec6b94099979613f445640598de614044a2403980c62302019c46527e1002e005803301b2044479f80390b8625544488f1b10a60aa47bb403981b200cc01c88531eed00e606c80330016154401c87071ef900e601980d902223cfc01c82a91e3500e601980d902223cfc05983a91cda071400582c7070a016401c81e11c363dec04c8971117a07c409c40b381b200cc0888f3f0016154402c87071efa04d404c82a901663dea09ac03301b2002c2a882c7070a3dfc36381111e7e25c49c987f10fae3e0c38682971df5044601980d900160b1c2a886eb129218cc32083a3110e3dfc2f08e6d12aa17344488f1b10a63ddc3838f7d0f120c5c6d440d980160b1c06c86eb009a3cb206cc00b01b21bac44386330c821784026932c81b3002c06c8105809a1bac99640d98016143c00582c7087611241d781530aa2024442980d9020a4cfc04882ad0016154438682971ba1041621d8449075e054c04880d91bb24cfc38682991de503667a18de516064cfa059c1e11e3500ce0598111001600cc06c8853113e07847c440d9826a1604005810504a2002c37587f30e220364019c00b02221bac1288de903c200ca09ac00b0dd6094409a81370067214c0194137826a002c44f864f026b044400586eb04a207847a388530fe61ec47c44105912204144aa40d981b20b1a088c00b0dd60944088813510a602cc019cdd51bca1fcc01940b38016144c059413590a6002c2c0889112aa0b1c375884b0c8a113c31d863304a204149ba933e8223002c088889f001616044488955020a0444375825110a61fcc357411180e61cbc2c087110222002c37586450c6619049908abf11c2159477a813b110e4fca088c00b09d61542082c00b0dd60134319864111610366039844d089e110c77a82ab0731002e09b8581020a2d7c038855b04a204143f986c301b2214c005813700b204447af8f1f005e14e49b681170f2e33aa088c251020a1fcc361943501b2214c0058073026e01643c88111101e4b844b882ab1dea0f8c79986f30e29044600582ab1e2d04160058853020a225414c82ab1dd9041606c8853001604dc02c81051ebe3bfc01786cf0a724db4497891702220a547a188470b32166c342877b0f2a3e6425888808223214c00581370b0224ac07f810b1c921f0470f41058016041414c8ef6820b04dc06c800b0b0224ac29c8299055a3bcc4c5826c81b3002c0398853026e16042918853001604dc2c0892b0c8a03641748f8905323c0c5af870f00e225dc18d8b1081b30364429800b04a23c7c79382990dca1fcc77640d990a6002c09b85811256212412882ab05223e2477f874f1ace1c3c9d9400b90a604dc2c0892b04a20364082800b1bd21b9417487f3113900ce1498dd08017212c424825100ca04d4252811106523e7438386c10dd23e842e4800b1c4600cc0d18f2705263c0c5af82a91e8e51443af84c9001e3a5c2f8876d1b41068e09a84a50652002c711803304a221244258f9d0e0e1b043748fa10d92019401f81370b0224ac02c897703460b9c7818269019a07341c2814b0d4a2fd2019c03f026e160449586330f3631e4793400b826a129419482511092212c7ce87070d821ba47d085c902221b2403281370b0224ac02c8847006614ec5e592e112e214943bd879b0ef23c9c2be830312ee3934781805b0015149602c87150dea14947814329826e1604495884b1092094437282e90fe61b043838328894b212c42482511ec63d9c37282e38e0e1b0209ac1370b0224ac12881351ec61b9417487f30fa904d602c86f1026e1e1c364871512e24b845e58973122e019401f85811256094409a80b70dca0ba43f98cbe826b10ec3198e23094a236c72641118c6619047c383a90bb9041606c81370b0224ac425844d1092110c1288f891ebe02dc37282e91c3e1fcc3608f1f0a763bfc38381111f1a0cc41838b1881b304dc2c0892b10962124319864104a204d408280d91ebe3e3429c87070d821ba47c885dd0b92160431d86330d261a246c640d981b23d9c128884910961c1c36086e91ed604dc3c886c500b218cc32085dd05c63bdc37a871512ea4c3c4a6813700b22b0c73486890b9a06fc30e42e384a2212442587070d821ba47b581370f221b140328059286a21741db82e30ebe1ca47458f6f0de61f5c40642e39e2e0aa479d40d9826e01942c082e316be03642adc97704cf0c6ca6740d984a20b8c3f986e9026e14e41338f2f1f62036412887f30dd2395409b8581125618ec22186330d264a943448c7d0552082c7a7875f1d39099e12882e30fe61ba432086330bba04dc29c87910e5e) (ReplayFast.packedGroup 6 0x2c7898eb305122784776473d8c8218cc2ee8443087612cc685873d1e5e172478b473d888610ec2598a5d0d1318cc31d86930016113421d84430ae615c42e283350db20be47464565801a18ec320882d12850bd641982cb007a20b42b282f48bf3002c7898eb3071e3cba17ac6410c76250a165c00b05963ae476c83911cb50b3e51b85c485974de41c783931cc90b2600582c91d6638441688f2682eb1c0c74240e185360a1c7794069807201a40058ecd1e860a6c78f406980163b3401c8f4300d20a846f240698122003401c80691eee002c7668f43087618ec2218633089203840e783ab1ce24a54349838d0d12305c0f883c51c3e3e549988eff07ea0ef468340e1801a00e40348f7700163b347a18645087618cc22480e10f7e1ed47c494cf1c4a00f4020803b075639c494a8f5f0abe387c1c681f10a72304a070c4430c760a0c006803900d23ddc0058ecd1e8610ec319844910b23d7c34981d90d12259c1d68f91071e34a42c98b2c80d3002c21d84490f9215c40328f8d01c201a41d5814f011503860058ecd1e8618ec2218449071a39c401e81cf03ea3a4c31083f31dfe0eec634820b0e7901a621d8633108e1904a1981cf1ce24a540348f5f0bbe172c6908b2b182a349410e875718be4bd466640699ce2002c766844d087601040ba85f91f12155470f82ff03e20b445fb4039807201a4448800d05ea37942b98571112a12c43e480e1059e0b2a44ac069112200e40058ecd1e3e278415542f580163b3441782f50bcb18ec32085e4859711342218c4e80d301a402c806911522252034c03900d2227477682cb11523752165c2a50595227614682ca80d300e4165828d001a00e441782cb00d218ec32085010a1a179444e48a98122074c167489d9dee46a46e840698c76110c141806901c20a946e842cb8596002c280850d1d7a46a46e642cb8c76110c2b986ca80d318ec22186cb050601a418d8a8a80730b2c01c889d113f002c14c82a51d550b2e165889d0072002c6e8828d1b990b2e165863b0886227a44ec2cb112218ec221889d1bca227e0708282913b224401c831d80163b3417ac28b1dfd0b2e44882cb1eee13ec2848f5f23523792165c0390596002c28389d884cf3acc1468eec807300e4448800d04ce0bd43da831c85eb3c7c78d8507128d099e4488039128e0bd41338b5e85eb22a478f42ab853e0bd201cc2ab00ca00e49f682aa8bf318cc32091be859f18ec32094510bfe255a165c5071df50aae448800b05560a7c44e42ab9d9a0aac6e642c980160b241678ed085930b2c1648e2280b30a4c005829f1d5500e6448800b00b23b3401c85f9113b0a746f245f9889a0cec21d800b05ee3b3499882f5850e3bfa01cc89100b23d7c7bb84fb1122016417a800d00163b3414e8de5050e3bfc01c8e7100c6094c7af833b089a110c31986410bbe172c657835505920cf42fc8e1f19d21eac44e83348bf3212c31986410e964c1ca4a8f910b9235f202cc00b16de17e402c8894913b00ec22486410136468404440598f36002c14f82931d5600e4a288e5b00b23b8244ac2ab00160a7c6e642f591220bd47af85f980160a7c75e42f58c6619142af88910016225444e86ed0bf2227c5b7889f001613f414f82f51db1227e005844d067610ec17c884b10923b347bb82cb0a721e5c65c8a3d05c61f322fcc6330c8a157c005844d067610ec17c884b10921bbc36085f91d9a3ddc1658539147917e612986f50bf23bec29c8a82913b20d4006489580163b4414f8f88912320e400642cf859e382227fc00b1dda3acc1458dd4801b13fc0058ee70c761904448800d1f320a3478785e592ae1d7c2ff400d801a39fc27f800b1dce10ec31984490c821c0441b8fb907660e4c44a8f730bca173c69148959cfe002c7738fb90726112421d83b31096212431986410dba1b042f085cd14bd224627f83ff112200247cc489189fe002c77388911bf251441468f0e9123002c1528ee689ff002c7738f5709fe0a846fc44ff9eae002c77384ff05363cda27fc4ff1eae002c773844d0c8a10ec3198449001a3b3c1448e7f07563c3c1c6933100c62b9c7188b8f1f5a0bfc2b3950f1ee5159603089ac89ff002c76784ff1eae002c773856505123c3a2b2d33115ce159227fcf8509fe13ec7b944ff9f0a2dd42838f98801b002c773800d1eae0a841448df9270e3c3a006c00b1dce212c424863b0c6619044488f37001a37e4152828b1f323c3c12983c10e063a8c36088370dba3ee47b984ff0f8e177437f85c90a063eec2ff85f11af113fe7b9863b08863e1427f82829123002c773829d050e37e401c8f0e8acb3eb47c2800b1dce1134322843b0c66159471882ff0a7a0b446564129824a04a421992948dff1bfc447c02d0e41217612d82d690a700549ef480f88aa4e5204cc6c901312036319863b0d2d1fce1a7847f246d1fb63338aea8fab43bca4d92388f6312141b292ca8f2b121c1d3478f9cce0a2c15291f68d8f2634363829b053e0a1c8f146c78d8e0a247c9478b8a42022a3bfc41f28f51df6a3484ba8ebb1c7c3e8474f890a0da4259473b88ca17aa39cc73516111cde0058ebd0b923b62353c44d0d4d1c3600394b929a91c1e14e8287053e4072379d17d23160a4480246c7a39e0a3490146c58832202a361c87b074d1abe8cd91c70526)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x48a21bdc0170a423892165d2c308ca005c01080c70d7a1acc3a5837b0596043c2d18fc5002e27b4128800704a6474c146921c8597168c128908d2586119423086b90d66005c01186bf27223f141658577214a158432e81630ffe41f485685cf0726297a4c0c28d215125fe01392c308c2119419080170042031c35e86b3021a04644c0874b06f6168c4bf87a9217a094c149909e92ff0464129810d213e0954198897f218126060808119021a42fc83b857504a6043485082550662431c4bfc30714a608dc506497d90fe0fc2097c017003a00840f380c7025d25ee12a825708c652dc4b8d3a508a124be14e828720450c8619089712796280c4bd892f152525ee3088a8492e30c844b88a0292ef005c00e808692e30c841e5892f002e008c0b0896d0d721acc00b801d0e4202341298251037e07247ee8fe7051a3f7a4b6c5a5276d25360df81c903963f8a497c3cb116319cc86e4825837e07240d98fda849f118c00b825504a200841b5824f296d1e2e129801d0046095c0ce91ad03410f2e1e589e68e93196ca6e43cb8642280c11d8a7c865325345554321802e00741e588630d320c842d2808a864325dc497878b084a107445883cb10c6279c35e86b90d66005c35f8251004225c41948961229e19644b687ff0e9203240eb883b05f6061c1b98321104925de49783cb10c61a6435c86b30b4a1c82497c3cb10c649ba194c943065228923c5c3cb28c60f2c43186990d66005c00e86bf0cae25b43ff81df0f16210a458c3cb10c64b3a1e5c9770b5224bc4bb88b10d721acc1298017003a1afc12886730746169434a90cd01161c84271865b0ffe28543c783ca925f25dc45889e70d721acc00b801d10fa1a3ca6e808b0e4225c450d825304a21ae43598721002e00740458bd3001a095c4ba872d06e64ff41818a7d045224ba4b8c9e704a609441ba8a7d12e23d324bbc8b12752286a458c8b110fa279c11a8a7c9163279c11a89e7043a28bc53e8961084a26d434c86b90d661afc316896d1162077c5eb884292eb1af4359929908d61d24a5b497186ae0d8c522496f8ce64332194c23514110c5e194831692db005c01186570cb6058a4a6c86715491d762d8875c8d3f21c434f49478cae1a424a2c403081a29924a1c943043e08a44e74943942208744ef493594e6131c5374933831a50c2498c6730b4a1a42497ca2f0922295a495c67b2831240600b802304ae09441d683ab0ffa0572470c25304ae20841fa4799802e00840638799019503f677780fd299a3f5c084907489a3134458746b5866a4ba46e046a78016113435382f70f561ad246dc019002203222cdc59b2642393a462c15329c122f61bc8415075d22c686e87fe915b12444d8473790e2206439b85710d3122a62488702913b0cfc9b747c588ca196c7d487c5252922563408891a54a3c344a948598b7e06442ff47dd8ce617fc2b8862f0d211f1612e856713a11f0e15c80b901ce51323dfc9630aea03423b9c42303b11cf633a88770912174239bc67b0bad1c0e33b89b1076a1882365c5a50d311a2632d90d68ab31dcc2ac43bb877e0eec8ed45f9a2c20ef48aa45e1810a020c01245678136010c1da455fa54a10cc10242e38e4e0b8a1fbc7dd26861ffa18cc5a1117d0bd6224843b00160eac3ff42cb8082019428984f726ee0aa628284e28507105c99c420d986a08bc5ac40e1a56a2f045a1822f184900e602084e0801b0384106800d00720a0c31d844305460a7c1528f131bb2018c04886250d964abc999428380163ae431d844305523acc14186250d960ab418d8dcd26ae4abc65a42a980160aa475c40e180720034106850d01c2002c16582a31b99038607082cb92ae50d4048818d29dd0836006803900d103862868dd880d3002c07080691d71038600582a3052e3aaa034c2a3051a3bca006c039001a18ec3208069041a20cc41680e1059602d44a140e180d2038400687c5142e01a400680e10f8a0834416803910660bd418c86410c661774005844908760eb469143198e6e0c642e48f4f05123c2a18ccf3b05123bda17ac00b089210ec1d6844d0c8a18ec22186330c821c0c9988e8515ce1c8417f83f70dba02d42ee856705964c341648f631c460bd42e48fa085eb327460a80af1a350b2668f8ca30e6a34ba106c069001a03843e28039001610ec31984490c820b246ec8dcd10660eb46f8838f05ea1c0c39086dd0bba08346ee42f5801637346ec82891ba10b2603480e1001a00e43e2800b05923ae417a8503142e3af217ac00b0c76110c3658319052a3aaa164c7c505921b74390870305420a2c77942c98c76110c150828b0abe3bcc18c86ca81c301a4164800d00720bd441986330c82038436e85dd0aca3cbc2fc8dd51e2e17242818d168acb002c2b28dd905363732070c00b0b8a094c2f080e10aca37322f0c2531dd51596005829d054e3ae22afcf3b0a06376217ac00b0876112416742c980d200e4006800b0876112416482cf90660eb2164c00d007201a42b28061106618cc32082c90dba010427289ad0bc10b26221843b0966212441982f50016212c22686450c66211c34488810f6e1f0c38d871705f2157c16780b50d820b2494a8021295d1a2632086330bba1cf43df88590d12126c7a7485989363cea344c443087612cc2e48a5f0d111efe319863b0d26) (ReplayFast.packedGroup 6 0x5ec52792f50eda06e441094350662272c1f385f510f61ef21f3ca4f085906e6220817b149e4bd43b6934f286a06e419889cb07ce10b621285f487cf0f9c24285f487cf0cc46bd8445086e0b06160842d0a663a2438d883e8663110c2268d7a82f7110433c875b10424fbc27484f306620f840bd884b001a3a24431947682f70cc419186790eb620849f783e707c215cc279848b0882272c4b5877102f629544b84771885a1c6c52286c108a24e943b84a458e361b0415e877108da1edc5224a5582f620fc99f86e10fea0af423643318eb6122c52792f50eda0cc422689cb0d351d6e3b694350eb6110c22683308eb71d6c527c65726291d6e3b6943513961d6c242887b257e4fc24e5c5b703ce197c2bd475ba5ea17d2220d2f50eda19e4011801d002e094c97489cb066611042218485149e066c9f785770eb6195c4c34a4f84a2393c1908986949b197c97e92a28e4f1f4439387d2949721e486b4a4780c600fc37485c687db0fb41f38450826f04dc3104315862a3e8c36f825111661c0428c87210bda0af2522c7fd1079216e020806510b516e62dc824c9487005400881a09443047c1df81ad02f1272e24589ca84f7105c13d465d86762882098c65d02611d7643c875c85eb212417a44a588c21292197c43d065d1016202938a8acb159477544b38cae12ca3f6c8650fd9290632b8930926710744994a3d807a2c2a42cc67d10b1149620b852482e70e4c0b943158dbe0c5251cc00b1dad28de0058dcc946b002c75949f180163b9a03bc45f00ed276e7868dbc93b311e4700438788b60e1a4e5d2e9214d263665e8e8684f7122c13d49438cf2495a48fc66b123d24be2349480857b2df415e492789224a6a3f7cbe7124d1f7620e93c68f5b095c72e47ab891221cc19b40c984ae094c3ee403381922634129825506761eac019843308c611ac98989428d2f1e2c4ef403380661a5a353c9db13e2088c11e8a2314a621fc06f40338066295a34bc33b0fde1a5c52789db047609044f8892f14a51a5e19d87ef13b2134c32d832109a60ceca5b872f004e094c00b82550046095c51a89df139608944e984910cee39bc19886a70f5a1a5a51ac33b296e1cbc01380170046095c9df84910cee39bc353869489a7134c4ef935914f1276619d825513b239844c349d986761fbc497d46f06411fbea5b874704aa09443f782f68f5703244c6833b12ea1eac4978a5506c2276a3d5c94328221eaa4a1c78b149d0326064898c8f57250c3c58a24819303241a28a7c81930cec128825508c652dc17b87ab0e8e0cec1818253002e0084064887b01be507415587a9050d1eae19d89750f550aae19d82ab21fa0c148fd49d784aa095c423848908a11eae12789e7069e2a92352ca7d068a295a019c9d90d4a094c3d8824f0f5600ca4c6c33b025e26344eb4a2b8f1629f2194c32914f91cae39581de8d5f0ddca56416b82d627c2143c2530d5e0a1c8ee828d24610a1e143829f23ed28861298251142b1bcc143829d202d25ee4bd812e93c32ecc120947e93bb26dc70c49d9890a0d944bd49b7846e08ac50449ad8cce1fca4a2c94514ba101c52d499f84a60944846909b0512428a4c6c35d06a628ea0b5ca2302d6293216cc0ad05b1262e9b08573290d261e4c38a2513a609045164987930e08b411589de930f29e411489e4930b074c2ff4977883a4d52497c365090a43fc405826712f51f8e12b825108ce0eaa3eec7e3083a0fd23a0c25304ae10743a0469f8ce20074011869f0bae066c3ee48698d7a1ae435986bf0cae443c25985b116e51e2e50d823513cd1d2e12984170f160fe230ac28d1ba117e643c85ae8b5b298412089dc8ac70e4c53144d389a62e244f244d3847e280a1ddc1e9077512ce33886908787211415b8757078512b64348aaa8777211c24a92c28593094c12a9312825f0b2421084bb025e10cc164825704a210841d6825310661b1a183c307077617e48ac43bb878e0eec8e74307a4160eec8b0402984a609448cd802924190b260978487145e04bc2448aab025e121452b82c9108a0794097848308de298c523888d14d90b264de866f06420b245018227153d0b2693e928710c62bac55242ab8ea61f54184830721cd04c62d684d2825f04bc21d84b9026204bc133c83900b104c6097843b09650166129825100b2099c78f405984a6094402c82ab1d9904be0988977059204bc256927c825f095412b812f08a10b2e12982510c290b2652381310966119423082cb097621ec25d825104a61b1c39786b90d66005c12b80210e4220b428f852107ea29b416480c70ac50b2612882c904b6100c5528355231504c63a58131125d25fe2b0900282631194230897f24fa298c50d8131140525fe00b802324fa056c523825304a2298c12d9109220e0a447ee492f89721d2e129825504ae09443a5802b08a11d2e256846508c2218c129825704a21b1c1908873105a0fd43a581dd02ce24bc51b8a0b1472290c525822108060ddc510936b12d22902497c25304a2298c536825b08061bca3a5c0170046056c4a68a0285270a4c80544eb89d624bc8ec828b20650b2e16589e68d5f094c12886ae8b9f20b41fa4561852a45ea1ccc6f306f7409c14591ce8597009c9618465002e0084063825304a225fc16583992156464c8eb810f01ea487c876837b051a)) (q (ReplayFast.packedGroup 6 0x17403b86b90d66094c00b801d0046094419b84ab0a6623047a68721149e147c98a4533802e008c4988a410a3f196c0ae44ab80ba01dc129801d04a206e42fa882310623d343b588c08597065c02e807704a600740118251019212ac0ce851f064206e414382cb0051147e03b825304a2105c3a586c71e2a20a4a5e44ab819201dc35c8253003a094420e80290d8e0ca438f84f6877716c434c419780ee065c01486f300ba005c01186770e82433409d815c874b102c4fa419780ba065c19b93ff06524e8c0dc419780ba01dc129801d004609440e88623074a105c0cb832103720a1c4598f58874b008c00e805d03a2188c00b9335084e19f41d28337065206e42d7813b10d2057219bc07704a60074128828705973d6428c88c080bb01dc129801d0046094401a805d059617d40dc80c9077610cc19b81a503421e1425581d310623d32255c07704a609443638829076225148c5851f22390eee064801d00460eeca3981a48597017400e802306420b2c2118417033604ec51542cb8642017401a807704a60074011825704a21b1c1d583b10fc610cc234882907ea1e2c0588329019e16bc33b86710349033e03b80170042033c299899e80bb0174128825300ee3d343638017003a0b2c6648320859700d40dc93ff130d017601a807704a6005c00e825100ba442488a828b05123f8488e883710620364255405d80ee094416591450ac6017430cc837232d01760d7811f1062094403b825322f601749b891990df61f5c464456384a201dc8c583070762465c1c88a6285970b2c183851f84a20ec42b1851e860f01dc129882907f20c1c536451f80ee094c8ec828924110b2e03b825304a20b2c28f8619106e13aa30cc3931406108c531451f835e070c7f844ab84ae09442fa8329064219d472583b2859700d410b851f05961fa42e685e315250b2e10b851f09f201dc41b871f22be485c25581af1d75085e00b801d011500d603b8253002e0074128912723360a1c0148f59006a20dc41882cb247a0e4c2e686d50fae1fc44d189a1262e4c7c3b8808d042e069c8b1811f0c311dc627c851f27ee486a3adc8191965179623f8c888b5717942d547418c9e29f2391c9dd13ca274c11089ce8de706e439185f48193123c064425580ee09541289421025d1976a3c865d23e60a2c82f465d854a0a3480f45e58bca28b42d5928f044a27f2327c32128de1e2a176c2b71f650326176881b1d020322198c331153d17d62558a9e8bcb4a3ca6b45ab944a4a3c53c4095812a47ac8d3828b208d14ce51d8a11015e29ca296ca2f045a2a7a269cfcf05a241aa256c78f1cce462414c91c6895729f44358aa4889b101c20889f28883079c23592c2837306e454f433195562194552432f92020c8203bc32f066221ec22689e700ee27742208a09045e27bc190832f0662094c00b801d04a2107c9e593b70116193a220c9e7065e0cc41b48077095626dc4ee86bf0d661af435c890306d6094c1288223043a03544f58a0b064211847d38441141e09d486744ab941a0874511444d8662279c1978077145e08ac8bc8a9e88830cbc19886bf0d661af41b486b91206096c226844106f61084530444d84a6005c00e82a305420a2487180d91fa51106129825121c23de413a87c7276e29aa03bc331090e279c340862100ee08dc11e8a1b090e07a42328e13258618cc94a81d1140501de197833106d61af435c86b30d7e01dc2208dac80ef0cc424389e7065e1a0431081e9002e01dc232941b1c264b0c5ca8633252a074421089fd14c201e412d8a3680ef0cc4197887515560cbc198836b002e008406389e706d2113403b844114a5113624381e9258612dc31993d5143208bc21289fc80ef0cec255846100ee110450c40778152113403b844114c101de15b847f108a094403b825b211d113632593d5153d10b653c847713c2134c4c382c10e8212444a28a6b290a128c8dd8a96866310b44f3833114f9112e32d939d0f9204ea216d3a3065f0cbc55243cb846a286a198c241153d0cbe19789e714fa090411d8a9f0f16280ca3783ca865f279c2168a9f065e0dbc11592f5145d0cbe2168a9f08962aac43289e708c60d9452b844d065e08ac1988a2e8897279c2168a9f089607a44eb8465046e286a226c487089708ac517444190fa1294190442d93ce10b450d822f043a280c517848725ea0dbc231945e885b279c35e86b90d66094c35f81e708ca275c555842d14ae1de43ab84410906121c5368903145e09d406a90e48883295c4eb8aab06f60cba216c4650cb61ae43598253002e0074128802106ca3544216808b0e420dec7c7442d8b564eda1f3c8810776261a198c4b106610dee21083208663094c00b81e9258618ec78789f10c420a2c5ca8df8865f1af435c825304a221343bc8757065e4b0c7a48f0505123b4a197ca391e960a2478342c188d2052c3cc944a837312b453e417b84a60944379865d06f5039e0bd80e703720da452792f509e613d42fa898703ce197c0bb852f0a5a3a2452641b98eda110c22694cf263a0ce42d387c90f8e20842f2884081cf05ec1b48a4f25ea261c0bd8369149e4bd427980e71d12212c4e585f481cf05ec07680e706d2293c97a8a4d0be905ee3b684f30cf211040bd8333286a0ccc410848b27de0cd43f3832f086e112c22682c082f7) (q (ReplayFast.packedGroup 6 0x60a16cc4ff143a0b6428f8651152a1134543858508de292497f89e904762812237c4bf0e6a151405689e885b328c427f8a1d127224f495088fd08de292439a92f514b20b644f4446f8cb611ac39680b9252a02fc18282cf14b211bc24a8aad10ce1d5c73988511536200402c88590429147e2268a870b0a12fc26085410a861cd4053872d149113fe11a89e8889b169422644ab8cb611ac396832125291136255844d146222fc50e444d93d208d42d2844c89d708bc50344bd898620142f944bb8cb24c0a255c9e929ba196c10e8a1c889b4edc53f4447825a075a220c22913d110b6230938287cf494c832829523ed0c3623c8275068e0c321efc4c1098623b21e5c7a5132e51521e3c06b26750ed633b824f0c410e962a994aa871f115ca6d437b8d02149c33080d90252110c21d8621058a4a52094c1e7025219221a8ccb3091e4b8c429415b8042056c0b080b909790cde02489d4866311ac102432f85720ce2194c43d258d005e00b88948643005c2b34309802e1782171c01705c50c1e00b8558860b005c45442cf802e1c0a165c01711210b2600b87c4858b005c1da42c1802e537a15ec0170b890a6e00b892e851f005c71a4287802e0af213dc0172931099e00b8d9e84af005c6e54255802e1dd2129c0171d11094600b9374849f005c9534183802e060a04bc017012d085e00b9492842b005c79441b9802e09ea0d1c0170ea1065e00b8942832b005c5be417b802e391a0b5c0171cb104be00b899c81b3005c1ef40cf802e3702063c01712a5023600b93b2810f005c3b24077802e2ec202cc017032900ce00b92fa8057005c39f4029802e4bf2012c0171125001600b80048047005c3604021802e009200ecb4515b2087c577401784a2007400b825300ee008c010802b0052021c02c40298056033c0118863005100ae015802100ee094c00b801d04ae02341fa8033074a25ec0438564811b01dc12982510d8e008c4198021297a0c84019808d074a12342d5408d80ee094c12886c7004620cca5e8321004204bc43d848712ea1a6a019c07704a609443638021002e00740bd8519011900ae03b825304a21b1c4168022804301dc129825100661b1c00b80d9004227b40bd4021805610cc010849900ee094c12880330d8e008c12b80c681b300ac010846702d500ae03b825304a200cc36380231066008432781970932005c00e85ad07ce036403b825304a200ac0bd856509d64b0c4a2838f09161a944bf419780ee094c12880330d8e008c12b82ce818f173c4a24021804229f403b825304a200cc3638023025e118c4ba87b7296d0086019802100ee29f423189b525be1c8a010c077002e00840978a3b018e277c50883530152267a019c423006505ae160878a8067033c0118863006600a60148a7c819f008c03b8267032d00ce011883900662974011883502d601dc12982511e9a033c0e981a3072620bc20e917b228a46641e38a64834701dc1298251232e4764146922c832f008c03b84a712f505ae011807704a609440ea80588067008c03b825304a200cc02cc8391e9900ce24c803307961a5a019c02303aa074c41c8321006621bc03b8059083a20bc24c8863003a261c2d6845502ba05ac3cc8433042a279c120842d154505ae0ea83ff0046218c2358441252a11bc317862d0946261449192a114da2aac49f8a9882bb07fc100843300bb18b431040338932008c44093ff0a5900a61a88032804701dc02e927d002e0074043807700ba04bc23194b70e5e009c4eb802902ba0cc43a382550d7a1ae435980170d7e008c9cc80df12061214164403584ea4002011c03500ba01dc0978463296e1cbc01389d70052057419893bd049e037c03b812f049e094412981970346118ca5b8023060a1a9a011c01d0046066c12981b90e0e0a743d48fef20420c240b541b984a609448a19001022606c41058ab082bb01741bd815c832f111c148829d219d057603b84bb00b900d603b805d09760174212807704a6005c00e8251006a021c7a640cf80ee094c1289109222a0a348914035805201dc02e812f08c652dc397802713ae00d41bd8330806b01dc02e812f08c652dc12a86bd0d721acc129801700461afc3d487b90f6200d427f897b090e093c48183e9064a264496a8837235e239201ac017003a1662014c07700ba04bc1628253002e0074128803300523d642b4803481930a3c14d900080bb29f402e8351094200ca02ec197019e01740ae833709562064064832108461a7a0aec19700ba06e40ae8329066d06e60cb805d08460cdc19081b882bb065c02e807704a60074128815d1e9a0a1c46093cb037105760cb80cf00ba01dc1298017003a008c12888370e3e23047ac81b90ce216bc434815d0cb6190a0cbc0cf00ba01dc3598253002e094401486c7032e06e419486710b5e1c7c2718217022205ec16583a511c210cc344832e85970c843278153126a29da0cbc07704a609443638029019e1ae435994730bea1b2c39040cf80ba1134067833708460c8425540cf889a008c00e81970596069402e807704a6095c12880290d8e0c1c28f817b128a052c1d694bd08ce033c0dc8e0f0be9033e3278627019d147e03b825304a222cc363444d8596017403b8253002e0074128851f00521b1c1d2817b011a1c7c29985f4874b11341d28a648a3f) (ReplayFast.packedGroup 6 0x1d1c0c146a58e8e521c42c93d900d618bc010809b0661060ea42843d290e061c072818308de51aa321d2f50c85192ea42843d030e050c10a46438c86192c33ac2370cdf0904617464b95c2190c11c8b4e8c87522c4b481e1090e034c3d5935b0d86192c1198ac915722ad43218ac48c972b3c5698ae315be190e13a861386921d5c95487ec8ac719bc2c687f288bf006c00881608787006c27b438f817e0082169cb710c960b4c1c7867519820d0467b835b0d8236ca1c7c2d30d4a2dc218fc33b250d04de0be813f026d0b4e16993a30c250b4e30986751982192c5b88db3071e310c1e18d6505a636d43cc864308be078c3cc875708fe0adc422848713a245440698d4f063e0ddc693846128bd0b4e1e18d650cea33045b8838f1886184c32582d30ac633da169c0a90ef21e64a368d270e7a20042a4875304ba45440b382d31a9d0f0e1c78c43046a2dc21c7cdb30c2619d4660864b16e251bc693838f28a60b242328db5190e0f0c3598cf68787120433781e5108a116c15b875701aa0c7c2f2837710c63e9c6a7438f8cea3304325861328de349c22d8db316e235941148c8722a2353c23884010b9e36d4433838f12464bd41e18cf68c272dc46d787750ed6192c3098daf16e21dc43d8c4870f1f21eca30461396e2192c33a8cc11b5e36cc3d88db50c261edc3c78cf68f6f199c2ca8757056e2c242f2873501aa364c64382370ad2310a3d8cdaf16e21dd432586a10ed51e3e11592f5190d1de606980d512c6321a359c48528bd19d65b8864b0d6619d43bc8c430f1e1e6610e8c868f1f118c243945e8f173a444df47798d66472433acd650d66192c5b886750452321a33ac7510ce91dae6d7876b16e11ace6d78b710d661dc61158c868d672dc43b88daf0d661dd611b8c428ee336bc3b5c2411ac91da635888c28ecb20f437f88428eb34edc2ba85488ea3196c3a3846b004a4a5400c846e8e9f02cc9cc474b8fae1a223a3c46b10211d06212880a8e7f1d5c2f247238aa64b62381d2df084a3e2c7a246f3817218bc0c1809702551b061b492868d7f1194212874e839b0d940e645698d0230ac330837b229615a42af46bd855a4c6a172c42510e6541216ec2dd05ca114235cc62d1a991ace24386b30c951ad624386b38d4e05ea355c14b03b11a9e0a480bf09991a961ae8d648ceb08d4621464b96e22f6433a8bd90c962dc4117822318860b24643438190fa43fa182c84907010b6632d830480630b64018469f85b22d6a34dc2d90d551a5e16c88848d130b649e945b188d60ed223dc64726ba4c2a1f4c5b108f50cd63fb87fb032904be1f485bb025d032e05980cb27423b0214dce37111226aa074c4690769021e1b382b908d612440f48769131e2cdc04383350d6a03a4071829b1c0914ae067852a8ceb08ec6b246538a5e3ce214dc6330535193e1bb91b68c97192c6d741a39e22068a325cb71047a2f62321d2f519ed0ac647982b08c57122443994388c2721946d945f5920a0c322f0d1eb1d36469a174c87305d101b6a2c92f100da4b222e7c65b27c5171624888ad0c4205f406743b58cb63ea494a8043091a0ed404d89b08b5f3c2495b944b029618bc05c809700ba10f409581828b5b21f431345ab90f225822ccc49125ed15a605d80968ac721dc979444d8dce137a16cc2d9089a08dc4f44545830e24aa277c4870cfa15140f042d985b213bc55040c783f2055c2b1806b018d15962cf8dc889df287427785648acf13d42a94565952a18343008a8709d22a6a2a9c0bb01820082277c4ef1462154c1138a0489df13bc54d8609140a154e4c1855314fd13be04f8a870c26281409ec20308665212051c09b03ae04f401d8020813f19f40ac85b70cbe079c05192a3252a177c10087f9086610ec26b83f70c42027c02c40a38cfa16dc0a381570ac6028c27780208ac719f42db865f03ce084c952855f00b2110c3ac4559856e17921bdc0e506f5154e12089e88a8b0c8431044eb9e120362261c0a30051037e43d836b01bd13062df8191028a3b0a25fc48702f5084624880cf042100a60148808897b220419342cb88ca121c165444d85b22a82223c87b09490f7e243805d25a90ba625283cc85b3111c54d82d90412151422686030c490b661ef84eb05b211342608a891452152417489d087bf15142ac84bf03c6194c26186030cd621141ef894b05b215142268a2904ba059c25e860514ce45444fc44c3889a082431285590983180c2a244bf89d6189c2b185590aa60b6425f84c1151a287483482c9014e28c42a181e5098624e22b1c4eb0c96470a2acc4471535154e16c887d0b021a62261c4c309822114335862a8a8b0b644588a94888f19c4223865b0d2a13ae43e82d985b229fa223c3a305b2113425f84c10a8a27a42758553142629c453a822f043a161c05589f7144e150c0c39485290e24e449e849101a623fc45c88d114a2111c9d18a7a888f0d3c7d9811b085201cc22381f68aa727a450e822f043a28144b48a3089d727a416c85530f56287c275821d12d228ca2a9ca13150208bc10e89f70aa2289a2a2ca1d0caa2a32275c4eb143d15064b1857d296114ce431852d801a192228fc49502f50b6616c83a3151913fe27194e8860b11ac39680b9252a02fc18242d9a7460b64553444189c2137c00894be85b3110416c446f827e)))) (q (q (ReplayFast.packedGroup 6 0x27ac5f08bd1178e2e844c28ac7046a02b45c5804517c6275c4f292f51751011632d89631a9a11a45e3835912c64ffc5da92f5178e2e8422b874d06e22ea47908f25215611cc15b8edb06424e8489280450716464a4f2c58d13c9227644e93e893d72f1c5cd8229158d22765ae889c92e319f44b849e9878e15fa454cbbf100a2f623e9c87f0f291036203840d17551d1638d87450fa510de0ca88a8857f10dc15f8d508c3f02b439a861f11ed279e64f833893cb1fcc30fc61f0a8d0d661ac83631565278692f850320a9277e93485f122d924d68ad85f1243121a62c2858d15790d361a68ba310d22ad21a6c34d069e2aea383c707088a24d238ec7e70e3a46f24eec38f0e59275e5f18be110ce2f1a4e9c683092a4ffc7868e6282db05bc0b68c64939f0cf48744525869a0d2c5bd43e3903614941f18709196524f649e8cba93970d3460149a385d2268a4dbd38f19290ebe2228437075d267e11e8b4e82c3238c0b04609806a1824169499d88ca538a4bac465283d1e9e11e8ae086ab0d543d3485d86aa21723bcc5fd1075190e39a8d6c806b00d497a873c89d726745cd425389e6094a176cafb10ca2bda01ac9750f5600d45e8823d16c900d64d0803512ea13ac32181e101a62f8c0718be10fda270448282ed1741190e2758be309d600d43bc866709d600d4071899f135a1a145cc864289d700d4275823d16fd13ae11e84eb0cce08f407184d116f616245848b0e935b162439c49a384662b8201ac03513432ea411e8b20850b2e0c11b8ab6806b25d443d80e30e7a522c25289a11322119427482850122343c5e78ba1177e2ed401a8ac6934325d443d873d094a522c0718233047a2b8423284e9050a02446878b3f16b22cc4587827500fe17ba4cfcab304562e324cec227047a2be24c8cb8b131f08dc563498795ea2e6a01ac25b00fa00d2446c47f108a2232384c7091bd5261639a8ba0928b1cd462b48e581a63eba103c46b040d1ebe3d788e4814b4e3c052494383d65232237c14908dd24f64a189448f2f4fe449e47838f2e1e0a481c46b120525fe0f394908d57107c35542ed86860bb24bdc87920e510b6241842c8b7321242dc488590ca2212238c47508e118ae230862a8dcf017c49d43f78dce0fda4a9c73512a51e7639a879c92eb1dd411fc23f04822b1a4b8c0590c41227622b889c8eeb2f1c11e877492d711a40aa81fe92a70d0c3d1494b96c62d9c3ab8b18928b2514671835b192525161a7834119511f8e952843f0fc6157a4a1c36315820d5c64c49418afa1d6c440493da7720b8a49cc97705091f5602084e68d670c4c35942fd90964b9a103c207018a0bf2155c2ab0fa924d637083b2925f16f41e8492b92aa3712481cbdb071d02262db890100ca0222480c041007a177a2c8d3e111b616420a0c6790c42064406c4111822217242e5890107520504819829523b124067f0911d052a4452447d20f0a0640aa3f2d21d0a02483a2ffc4510fca0c4c2ff4591a816066a24ec49d0b22223c14490190b92408a447d0110b92401a2c8c2a1052a461c2e4917e893b1274447828b0b21223e8f485c923bd1af640e888e87cf0f9c35e9047053247aa479c00711e60a8c47ec28923e123ce924828d23c1037635680dc8d6f1adc39048e5a77212d23c9d2210f0649d43c4927a8f071e0c3c9927691c707ac4714707a1960bea149c079052509b65c8826c85273d343838293200123862b6864891a313d49da48c989e61c8217ec2f7110e0bf437282f6833309e40cc94308fcb19043f284508ca713a400640a580420e3c05242bb8576194a461c27513b123062868501209122e669b8d35098e34ca454c7d10f9e1c5c04648958c5e3202449c345164522460c3948704f61dca445c363191d11c623b847118d522162ca89ac88b31164570487783d64a4243ac0410096075a435c3731f8921a61a58363174d21665b58b65098e2d62429c38f06612146317888a8d7b1af41f343ab876620ac1d5481188ee11fc66947e781721f9a38ec0d90b7e15ea38cc7190e3a008a3f8c00b05fd1f9e05f80588fc718c405243f386fe0fca0c0c18b03010e3e05c838e8f6f062c03281d6824719f424892a50c42064406740e382461edc11080e315c11ede3db80e381c6048c11587c7846e2fc23e2c27512811ede0718af883030604010473d8e7a1eda3decc9110ca323a321caf7044e2b12091c0e30c86048c3dbcac7079b089c57c41238246260c32183cd16d51e660c0813f03b11cf6115823d17351ace9c784508c8708ac11e80e31736048c4c1822b01c632141e6c0e30c1a27ea091c0e302462d3c1168af8874f090463a41238482038c1158c7481c707a433e948b0c8611ac94c83a709220ae4952862101c6016405f8f0903fe0cc4024863305ee0bfc22883672192048a1d3c6430d660e9c1e6460f96fe13ae4328b7a879b19f416583cd0c1e2daa1e6c969158d0e9e359848712d2190c11e873d10c60e9c27583cd17c61de64328be08e7b08f4359873d12d21eac5f1473d847a1acc39e864289d713ac0f0473d8cfa121c310819103c225a406f866701a611ac5f08ba90b2a26b43ab834f0e5e179415a80d9017e133402482fe8d671cf43598775969e1dc611f8ac68ed711ac32f8331018e4a5239ec6b3275513ae26084ea8d870d1458946b38c86) (ReplayFast.packedGroup 6 0x1e5405387ab191e324457c89450a8d1ef60718531075600d23cac863083e2e943de426397ca2fcc5f7847f04c51c5e38b879504562d9445387b38456088457047958f2a1c5a2a7c02b0a9d1e561138af48e2f00143ca8c7f114e1e9a1edc7170f661eec1ed80228f5b541c57b47a78f8e2be23cac00509d51b1e00286b58a6e198e116858f84822be22b3c2b7067a50aa2acc09b004114de63a83e784562d3a1f2c7570ab10f8e0028c5b04562c821d5c4610846052c3c784cd087a3aa20b4d2b70c66052c0f3841f08c2120c1bc873b05ba14da002c567000a05a46688ce5075608dc59043ab871a303a0b4c9a1000b00142b3816907c60f9459384630cc600141f2816907c6159c59380e316e22ccc3638b2f07560d244df89c11222241424386811f3e18849528b2502ce034c40288c287cb0f8c0b480050ace0f9c2c786b507c9163e43187950b1e10949cb479590c61e5468943e787c605a4002856707ce344c35ac4630cc721cca5243e7800a34c41f180e302d2159c00286c707ce0b4c33284250cc6118c2438681097e3c34952801301a634bc2ca87f30eae1ad439787a10582099c15a839f00760bfa35ac601046e3052331c16907c6159c00280e30d6a0f9e686866307cd1b1e1f18169000a159c9468d128cc74bfc3008d0a87c700141f18b308b1f34444328d1487cf08dc60843e382d20f9c002858f07c610941b782608b1f05a41f38487000a1e3c1f1451f815602a464d43e7800a0f962b38d1287c708dc60c4169800a159c68988ff068605a21d5cb330fda2cba1a1c68108ca24a41bd8fae850b1b1c5c98f3484c3121c3514169850a08cc11e8ad0812b025483883e6800b00140b4826102d200142b3828f0c2630ba147c4230296512c1f2851e82d3001431580050d06125442381e914d2258c9ff8f0d08d25104072803504ae07fc0b483e31e121eb46ca82e113a60a3c1d588350f0905a6341816913190bd63048bc682d3105c40d816884c70d0c46940058ace001417a866304c608dc5bf4263890e516c4b482d30cca218c94f833b088e108c23f82370f4e12fc0098015029e37f413187fd03be0c2401d8bbb0e5e1f043ab91810b1e2d623e0c60116d1198e2b3800505ea159c309c237169d0bd6309838d189a0e342438969083e07a434287a70f8212fc3408015029e37f49528e1d0fee1ff417a85c10cc615ea3e0c447083e12fc0a7826301862eec3978ae1110a312a3d3c447090e0dbc94f438d883e4adc453814b289616bc316838d1f5d184e61781a38b5e052ca25842303460f943d641a388464cba002c567000a068c5e381a3133d0b8e33e82e28347118421081a3171613bc30984870d4611843408faf0c423c340728257099a1f0429b8e628347121c30481a30f4d184e24381a289df00d4209c66125aa13bc102400583de1a044838237046629a45648ac5090e1184952862101a60394309827504e62ae41bc84132672001425b88272691247e3298504920f07bc2238a688263168c293848d02624fd41e387cc91ff18245da48d38cce1d5c39a9448891b1d9c29385b9032a00ac26c8faa882b12341bc84151d4d0cfe19f89ca880f0d1420384768acf09042b38b3091230e349524567847e0904448856708d2080c467c2d30c022daa3a1ca3f233e1eb22b3c24104722b821c8c5691a3d0e369f281de85c703641c693f50e860b8a1c6c6610ace153a138d125071a0e448c98271246902860f48847092a03443c2896301424ffa465d1cb0962468a095c43502550f3e81f81bb225d028605083ce9183230446582a3051247ca465d1c1052e4612460d25123460a348f248a99152230414b82ad203d23068f9829520bd22c645888c113c122c627d85070a12412a454d251207e0a648f2489d8096138a0cec06f033921a6629825b18c11c16382802290c31074753420b8416434a42fc41d07dd1fae67e82751aa91f4e8a489c0810313e4040445793361faa218c457113903e61bb884501f210c44278911236d1d662468ea68e131054247447788ee241a2a4c377080252b2247c379265d05a6247933902d21c24430425d91a6083a022cbdd008a3adc5e8825d0a921d644e882c925ea2b1c43e940f094a1a642d2857502be2e2c5f08ba917aa2ed45e780ab0eae04cc26390871c6e44e23acc9d10eb22f8a2a4c54910d11e861a785e487971d5c1a783ca8c47196ca3345498cb6519c12ec25d10fe50545e8825d10fe15245638bd5171621a405587d3019a4f2c2528bcf02be2ed42c381330b52420a2a4d17904bb2f444588be104ba15244e880d310fa129416482d30cd62b1c5ea8b8b176a02ac46b88cb25424bd45d4847f0eae1e8442b898510be22a22a4d1c910d1097646782c910fa12940af8677090e3c3412e89d1158e2f545f18b8b176a16342a48623015604cca0685752105233e434945317c51e861a7858d1196233c47f88b711320c4408d82990f4121a65638b9b043a2e2a38ec2b7123d0e2e32d8a4a808b2f1c0228bdd27a20e2a022cbd1178e2f740228be113d64bd45d489eb25ea0d344f689b113ae27941c5875703d2196c39694dd017e21a4006871d0cb653745e78bbf05a6527c4e088990e261e924f2c9ed17c526c633b848d1362279431049ed92c64ffc4f2c4ab07172e2c11a8ac686b321c4068404597ba)) (q (ReplayFast.packedGroup 6 0xe3a209c74702f610f423581ff0de64a521ffc681029204fc23780d90fc503e615b845b070a0db413a840304b603e475690091dd10c3e05486a8843320041c28bbf17520d3c23c827507fe244c482830f056a0c44069821887ff100c3274201a79a4264100439b88d6079c173800b04de07fc358839a82a3116c0a843e7980a096c60c43e38c5a0812136c26d0d6e1ffa1edc27505c90d364088ce708f234f219fc455068a4ec219ec18102d505761bb815c85cb20142c542dd8e360f6a160c5a309190a7e3bd834c853b11e42b3427188ca13ba005c00b05b9099e232841284430f8c6674137834e1822004c1370012260c110418386124aac010400984ce08ac0c180091909099e0c18b6a845b1cd4056885c8307060c116822b0c0213a45b8422d8012060c27494c2830700240c14221801206563d987a683071834312416b884a077209bc137001214da0a8c2b7067a02520a1c29f053a415209bc22d0012163a059d4351e9902860a685b7026e202204ac37708064b5a027c47318b5002602792f505ca0022027c00919de11dc0048495014202542c08583009e05344b1947502f64f9402380b30ab6077a027c477019a028404a85830442002424a896301d60394019817b010a013a09ec27124090256050800908ee4bd449e8371092a1a0c04a814d07ce258c786947502f6489c07293e5008e178c41a8266812b0284004847725ea0dc449e8094809f135c2f18e07009d02563a6854505a6033424a868502f6025490f860709a22b5c0428fc4812b12540bd89630b6615d478e82c0801302540a8814301420254169813d09d200249a98ad68013028404a82d3027a19f40c393ef09ea13a4719948701ca15cc56b803303ae0764325804107fe3a341b680090fc905464b482d28287025405081e90c1d04de0a6865f27ae177c3fc94c0812b0254050815128ea4d1c1018435028610cc0a68983026e1a0497a816b254a004c023803b04ce178c41b87f50ff220d41b681950ae61f420a8c569012b025411b8151026e121c212928710f60da47a28005086a21840368c210f8a303a0a8c675012b2c3c09b822102a20cfc2438221084a4a1c43d83691e8a001421a8ea700da02540f18b3f08fa2c8204ac183159e2b4c4de825b012a22345c98ee2867f2ccc2438425250e21ec1b48f45164610d47538b4100da1f120c1c93f25f105465a782390ccd04de050868502a204dc4c1888103060f9c3a6833f048235b219fc2411956165493f8735067d0f9e10184330d020f962b992a4867f09046af4183826e05445bf8b7b161e02842689475014e080c22989830cca23dc97a8f9f000a24f458b846d162904de0c18237189631340a8818325ea001434092af026e0f9c22d861f181d04de002866517fa302c60d835b0eae0adc09b85e511ca309a0c1c68102a2199497a92af000a060c0f1845d16fe0f9419f8b0d163e11f459e433f87ce162497a8735067d0f96582894b16321c7459c418395c62b7c5668ad9135a2b3a0a8c56902a2060c7cf864c867f19945848b20830705443328667090e1a0497a8f9f254a2b4c6118bf91aae301c069835b07c9054697a800503060edc050822102a208e40f18445046e2d345808387162d060e1db80a104424bd43338151884a12fc0a8836f2a0a01b4419828482a3054426d85e282bb100c47d413788aa11b411c833e8257115423640a1a5ea028409584650e0504ae09b812b0482358a09bcb6b0257180416980a10147521c0c38183002a0524051815c812f30ac095817d0a56025a095c4910422188409f81370c6e04aa23bc56901410b967c082e488db100423b40a1814208dc23682390cd23e045a746698cd22d3a236c0a1046e078c1d3896916e24bd400283e716fe2c847cf847d167d0e9e11c861281430e9c3378f81044211b443780a08cdf199c334d2f505c90e9e3338f9f090e313497a86810c42059c1d342ed85da30821d3c00512d20b4c1d38c208ccf19bc570447d911a3b221d3c37708064daa176cc43127e3132110c2ed044211f41d38af888fb0e14363414f829e02140ef4445888a2b8c11c8b50888b08dc1208c3085db0e1422282ed25ea11f22c5c78b127d11f6222822109d511161c286c70e2e229c1108c7f18ae052c266841f08c20e1457c858b0c560eac6488c8f0cce25141ad888507c612143348bc318d2077c222847d27ca50d44b291808e2f0e1436382210f4d1b1e97a800487cf301411b8b0e84430f9c315822107cf08b41f34221844e08ac56387b304120e143638221091f17a424746c78f66052c26688a704560eac26880a70e9a10842308485271219a45e1877d0676077c22293e5286a0ce43a98b7f28aa26f496d8b0f05ae09641d8883311811aae6348c91127e321a334c14b08d2079c1bc848b037222f2247c423029613344539347003e123c0d286aa80cf019c980464d846e2cfa2b2c5270ac9183e48f82d283734ae40dc4547807e52a2176c0050e79098e423867f288908861108005190e08ac5b842218d8e0f8c002871704c60bb4071822b044214c401a83ab15c10bb600287bd0f4d098e131822b0f562dec115860f01c614c426886690b122c3c5848b7e84c7038c2a387ab0f5a098c1768865046e2fca131c7ad0b12098c11b94d115ca1ce457d454781c614c401a864d2896) (q (ReplayFast.packedGroup 6 0x8de6ad86031ac508ce3a4809683f3025c0fc92ce845b2dfc1148c90845735b465587351abd083e6488d6f04522dfa0fcc09710c6107400487490746003410781f9029a4bfc0ef93471a7d07e60048097083a083c1d1865b26c219cc3a485e9045607e2107c9ab1f52390c0a4813f041d07e604b865b00120afc20e848b0bd2079c00f93471a7e077c0a481f90a9a0c148fc422b8ce6122c32d81e708d60ae4012830508a2006c13c80ed0b822384194420f841e008210cd2f50011083e21a8f68812f00146958009019612143c7800501960024232822b1a1e086424284250d4251843518b771aa636e443183770806083ca568097191508ae00487410195086600280cb1306002423286c51f4e1cec1b4804f10c6343c20c8da5041e198496c8c2b01764b5409f81830c063612107c005198a096c6db8d970e9a51c4056858d045a232c84b800725b626541aa85572019032e002800901a22ddc11494968013032ca37800919a205a606591c902d2032c2e7865b28de002410789610b561d4469893cf1946218c697861f0721083e0b480cb28de002463182291a2505a6065946f00122cc2065c00519f6001400481690196083c1c68d2a841f1a841078413000a322c6a98b771b7236dc06a9406841f00145968d0718c234b406a820f138623543ab89051a524a3414e8ca0819704dc10c85af051e001495b862d02b2512c453842316ee369425e8743066a180c6c2871f0b4e032a10cc005001234aa0b4c009043207940b4870884333e7c09bc005191604dc06841e5800a34aa0cac0050a5104de1148b76823746f431080f988663532004c00901f2046c8a882c90cb625842e785ab0ea2335c67288631a0224f4095411b800a33ec07cc11b001203e48a882c90cb625842e785ab10c622fc2c081950ea215a41a581370cd604ac6ab8ca50f3a351a09bcdbb199635646ce80ad080204da0cacd6f1ada19ac3f981950ad2357a0cac64307fe32aa09bc735086103e6002811b001204dc0ca834b1b720ffc662847309323e7c6a980f902550656002811b001204dc2b48d9719de00146f38d5308024ffc0b3834b08e611541938db710c616342518923124a243444c8921100232cc3a9895307fe331209bc005026e35a46dc8983090e1ec46d294611b6e218c1ff8cc51b0215a46cb4137800a1a846b4411b96420024027865b0b56046c027865b001245444b085cf167e1494431812b16fd046e004804f05922d3a027c00516ed002600493d1009d0026002811b0011013e004804f164208a462d404f8012013c0f281370cd608a4647875710ce065442a4137801204dc10c85cf192108660f2822900110796004813715f22dec2e78b7f0eae219ca2a8195938a226c19f4137800a046e2948b768013001409b811b001245e467d4009801204dc08d9179000a11945bb8c8b01aa07949468cc510f63e9c6a9888d04b9046e08d81950c4e04dc43e8195800a046c94c80090cd62ddc6db8c8b19f6331419380d50eae0adc43187a0823704dc8e48005026e260c004866b108a365c5bb8db7191633ec6d28651064e1d5c1a7858d03ca120406a85b510c651541e59181137a270447688b7120a14d408d8299062104de09b83a301a104de09b800527a235a209bc0d118ea2d3c6728d5f1ada03541a780e325fe51d43a683711bf632ac39a90ec81c7358c3a486031ab503460028d688013001400486a1239236e2014c0051a7100260028008802f00141938b4a801335a42e78d6e800b00141208771000a090411c8ae10432198c002c017000a08cc4c74005802e1a2c004802901a207bc002819480531a2c004802901a31d0400b81ef1d9500a600b868b00120344946868b001204dc11b80e316e200a45bd8b7f16421d5c0ae82279f3e2cfa09bc1ef032903463098016806b100c35740178d1604dc11e8035002e264411f8c2e802f005c3458009251a089a01ac137047a00d434580d1132230bc0048741047a26440ca896905a6312c60780050eae05747cf8c2081a308ac00bc775047a261c068848708ca08f44c38017155d08ae345800925fe038c10c822b2985089e345800901c64bfca62413795c22d3c1318ac7026e089c1a184ea84c71a2c004898301c6233a01ac035045608f40148c4d17c60864648425f8d2e115a11fd28d0011064634081e909ea1984293865310ee13cc32485530b7a153a068c96904e100d65bf80298052034435a40298d8e034401483a70ccd00a60148035043208fa094c35706c6315201ac6630053034434580290cf6038c01a80090cc23b7c24a93ff12c63c343ad81910aa6341409485b7098504a63458009070a4cdc2ba93628053034433f825f092a08644b18f0d01ca04a401482f501820dea094c0d104be33bc4b193ff0432125433f81e7108e0bd433092990a4e098c1bd812913b617043f080c106a21da4a1f425f81a214da10cc68b07fe002201ac68b006a038c004404f88ea013a068d40901a208f410c89a301a10866068823d079a034616a836f088a001434184630912211c229846d10e63a0412f80d10ea60862236c36f158d114e1b78f8117c111164c3836fa59a0b52174c48910e64a4a16ac2d505d21a2c004899085ab21cc7c0848905aa11941b784b885ab1a2c00482d488274a341d543ff882604fc23783ff0032) (ReplayFast.packedGroup 6 0xb241278073038e2ef4027424f85920b4c0c781930e460c842b9874d0b2a0024127804f021e036401e8fcc849f1194780905680bb07fc102933500b906860e581c92089049e2438faf058a188206fc0c50172121c05f897105a6002496a83df0c5a093c78681a1024e0b7c17080df031e0ae4169800904c2006c022832710724bc49a68292824f121c23281e70b8a3ebc3108127058a114431992d48b8b121c232862d0c76238c96a45af890e3c441c745aba53223aa2d3c5950e9a487a273c04b09cd0aae155825c8a6f1e0c3c9878d0f364a0a0e2c1c50b0505ce2e6817311be14da073c95701ce2d7a2cbc50125a62472002c0050fd501160028044897b001425e4327800a0c9a2cac00528e1102600284088b1f00147b2458b800a3e922c4c0051c71160e0028afe8ad300149754567800a2e7a2b1c0051675156e0028b1c8aab001464b4553800a365a2a7c005188d15360028b4a8a8b00145b04537800a185a29ac0050c3514ae002886c8a5300145484525800a1872277c005183d13ae0028d06898700146a244bb800a350225cc0051aa5128e0028d54891f00146c6448d800a320a240c0051a9111f60028cf288f700146d24477800a369a23ac0051b5d0916002824488e700145f64471800a31f2237c00518cd11b60028c6088af001468e4455800a34b2229c00517b911160028bcc887700146294431800a32da200c00519850fde0028c00879b001462443cb800a30ca1dcc00518710e9e0028c168737001461e4391800a2b721c6c0050b2d0e0e0028c0c86e30014670436f800a31121b3c00519190d5e0028d9886ab00145bc4351800a33f21a4c005198d0cfe0028d86866b00145aa433184724a8a194cafb17e608d463b431381364e3217ec2db18e90bd646d8d3e85b700145a78d69044608745e38c2f05ab196c95b8128859b2224025847a857f19c425d42bb89c238dc0208fca853b21244258022853710442058b34851f0d241a28b4c850f16944d740b1892602c213cc433059909c6002838284c7001462482351ad509760028cfa84a700146db4241800a323410e8c48847f001462c423d8cb62db2115c51710bd080e0028b77025302841d1823c81430024169823d0ce2196c9b0812904060282094c00905a608f432d802501f20e2c0948749053618943a68d5f1ac632ac6b6822b098e0d6c11f423d8252034207cc00905a6521c07c9484825300241698025047a19c432d869510f20e8c3a480a301420a6c312822902521d3463f8c85191e2514263823f86ea484a101c02500120b4c0f38e0b040651d454784d7087615341fb423d80120b4c051819484730bf41294237800a322a119c0051b7108664ca89e68417082c8a34217800a3312107c5551c6d07e681392010216428a04ec09d0bfd06360028868814b001465383531695009600482d30016188c002800b251a34e400482d300161d044bb84250f321a9c23581e710c60094254839b031a003405281f9031601940b541f9a71e1acc22882ff0fbe337441f418d8012038e27482d2804b002c00482d3084a1a9c23586a3087e0094052c79909ea0e3a033c00519f6322c6db8db90ac6365a012d2c10771002e005801f804a002427a82d280170014005800905a6007c40c804f097a0d9c10b87470f86019c41788310f95019e00482d303021e640ee80650041007e00482d300161d1c3e18a9d09ea0082005c3ff00120b4c00f88211032125c0528217102620743a3929908d6080c0f3828700ce435418980e3071213a4270800a81c743549af80e280cf0024169801f10421d1c15d818100ce075c27a814d89d2022a033c4f500cd029600482d3003e206405284f50049029600284bd009d007e3a3800905a611ac0f386a5003e4354468806b066207fc9af863310a206340e8814d28e6125c052414d80120b4c352801f11a20cc4428857308d607fc0e7872d10d6013a00fc00905a61d1c23582bb03020b6c428929509ea007a071d3b50fe21aca065c0051b09002e016882f1056500c00586ec814b11443ef883d107e27546f74097800a33e2033c46b03ce052409f801f0c8a1aca00fc149027e0292004c009003e052c01a8485114e4adc0e6841f099a18b44488009003e00d40e6848e806b007ca3780ca803f002404b9465003e00d400480e325ea019a071c01f1661019e1148c62806b344c00fc0970012519404b865b262a025c9678097074607e404b865b0012007c41a8035057e0dd4033814d040651d42f18433268e011c9d08efc80cf025c01a821910c607e42e7820f0482038c04b4035812e218c0fc85cf00120b64033803508e217a411c823d12464a8411486aa80cf025c00482d9047d007e04b886303f200242f4806704664bd400f825d046e090611c8241045204a4095401f829a51d49a3801e84bb002404b92f5047f173c107401f9356076400f81a4845b19dc2e24067812e218c0fc85cf00120b64012806700c6017c01a8471045a08fc3a98333067604ac59f8241845231a211fc66b10aa271444d823d8472203c1148c8e80cf025c97f8233004a002416c886303f2173c0ee803500ce0cec116812b1a86180c6a5406788e2059c0338753045a19ac42a89bf138a244444d9381101e355a01ac09700120b6443181f90b9e35bc69d803518e908e659f854915f1))))) (q (q (q (ReplayFast.packedGroup 6 0x2dec0ddcb4f10ce2dfa0d8c1bb036244120d4cfed03523ffa16bd4e9009653820c8c147169e055e1188ae0828f08ec1178c2e81df195c0bb40eb8cb612ac6a840c78b0e164c6cd4059a5ea0162060c04901a10166027803300b2011418d804917090166077831b009219f40f485270cc2168c9a5814710c6016432480eb0b7a0d0470a40598636198429380ef018e19f43208849261a02ec060805912860b8a075c0ef0ece1d8c2d1831b0cc2149c33e81e910ee03ac324414781de064418d40eb8b7a00ac01180eb05c503be274831b0092013c2a084bc818f00cc02782dd018e03bc219831b0cfa051c024821305ae24a41bd41478866520c024805912520b5a077c4e9019603bc0278327063601244a08ed481df013c03e831b0092051c01e804b0066013c0ab88b105ba010c1a180ef0146031c1a484fb111e3f2c3dd836d1cd6415c022853f0c22123a1a4c04f028e010c025803d2092043c7e443439106109c20490f109f6142481c41578cfa0f920a3c03305ba031ca418970818f0c6c33e8157028e036432f80c70abd0d06279802a8637013c01993c285c302ac0568c0485bb013c16e803300924f0a16ec0330cfa07a4027816509820b740aa821501b20164952852f0fc6110c0fd932285bb00cc0b28b6d0cc20b5e5c28044830f056447540eb89ba2252072c5cb0b2d028e2c7854d068a156a019d48705ae061c0ee81d901ca13a413d80eb0066028c33642d7830e0b5c428898b009e25a471981870cfa0b5c9f788511316028c54e821510ea521421f84e9290e15cc9ec85bd16be163c16e823501a10b7620e838309de0e6c1e5827500fa0b7480d91ed03aa172c88c42dd8b26161c28384fb06de0ee48f782dd23a10b5e417948705ae0b7e2b9869885af028c027896904e10b2e3a28436858b24fc3ab89b8802f0b143bd8569002d0b162a6877b097909f623382fb0e0e0bda133c0071e46528480d425790ce3132115c40d176e2eb210cc4331c7907d64aa83b30dc6139a0f0c4110373102c69d4199a486492c29d90b2829301141d18452820f06cc0e481cb1fe503d63189296814f0974053804e819f24cc42f84e9031e07d2053c365042e099c1b4825704320d940dc80cf04fa114c024832710c6002416980a703ca08dc25c825b0806423c3cc80f50b2a1c8c0c581e081eb100c12d833b11f2232c096874d0aba4b52053c0a7015a4b642a940cf858a06e4133836904ae08641b280cf08a600240cc82d30b2a1d3416580a701ea041c08780ad099a115c0a4825b21b64034003822b1c490b2e3a6859503ca154c12d858d212e217c2ab8006819f099c2298257041652240c2949d06fe033c164cb0703b90b161b482528333002433082d325aa04fc0cc8722837306e413e429388de0874277427d8a9e087497a82368373099c1b4832704ae08641b281e70372114c453877f0b2a1d3441994351181099e97a92ac84c30e9c10e846c831b063410e83f704b60e9a0dcc48508c20de40dc83ac84af0da412b421986d2086412bc4b1005108661b483650432013c19384af1a1e095c10b8b93213241c49e681e50b2a153c31f80a908f604cc842907f055a3efa12bc04f06ca08649e6942f172641c4454831b062d0866027836906ca0cec97a825711de1ab4374820b064e218c12c84850432100421d82230ace052c38488a7075e16547b69347086250142c683390ea61e8c4c992a128aa1ddc1a44219814e0c9c431848504a608dc111845302961c2445383af0b2a3db49a3855305ae50142c692db0431095e97a820b28964b64127d2ad0089082e0ff854e840b11c410e83b883ff087411b41e18712082a0e0cfa7083210d43ac41bd817206043b941b58012188c16941ad8a4e168433987970afd06ae32c890a82830504881916703823fea0a0c141225e06ac81f4141836a06b47f44127928a31fa06fc8730051012602482c9009d01761a7834108010126024805d03c20b24077825c809301740f0896904ce0114243867d0c420b2ca4582c9060603940a0818f024e037c0258049037a0dac193827d096201e47c78e9f1066127424041bd890e017433e86210fce07840a0818f0ae63f12093c2c9024e085a0c7c03d00761332093c127031d064e7e6810f20ad063e232805d04ce0c0c4b480450cfa121c786948b05922d7c7808d0f00f216242f781e4824f017413381e1090e05044b593e5094a049c2108260824f01740f080e5090e19f4786825712d2099c02284b1129901761698009031e528c65e805d032611941a18681131a049c0ff405d831e0b4c004848708ca017452180bf07c6188202ec2d300124a6402292f5031e121c164846500ba12dc431806d294632f474a81bd02ce158c2ad840b1d3e09d417283550376258c1629116837b119406f8121024e16bc1f140df8592037c266405d890e2bcc2328487031e0174164869d0642037c0274193831e0b4c004848708ca290c49492c90d72188202ec20500ba18b4786418f890e2bcc1698009031e064c4ae82d30012063c0c98723008a0b2412784cd071e4f9420d89750b2a1d341e781c7037a3fa2127c48708ca106c25b887b08ca0c8412782930592063c0c9872305a60024a168573008a013c5de840f03c90a4e10286330326063c4b589b6849f15cc190819305a600240c78723008a) (ReplayFast.packedGroup 6 0x1cdc02c804f0f560594027814b0f5604a448a41a3a53201120a5c7370f56052c02782b516da19840688229047601140d1823682971eac39b814b05ba24520a5c7370f56052c15ac165009d0ace308803485632b6c10f8b4685272cd410f8ad285072b8c10f8b5084e730b410e8c72833731b410e8c26832b08d41148bf082f704840cd8821277501ee03d8034829f16b40224127824e323a063c0c72896052c5b6814f02f6107c0ca82730d46029c1818dfb05061ed43e483248507031c0bd841f04e61a8c70180a684e7031c0bd819510c6053c244848504e6019e2ca806684e7031c209817a832b107c23484b7087a4cba0bdc0c7029e0654068414f80120b7416940c784e2082c20f8487018e053c0bd426b8a9e01b410e8f9f046d031e138839b006a02b4066874d0b2a16cc06390be83f31f345bd85370f260dec3c987870f2248ca087c1dd008904260fc810926d1034e069810e84c30d74130426583ce07a4031cb8100c62bb410d8ad484c30d841a38ce284b3077c4a680448187075c06141af84b206bc0e18ff684b344040db8fe4848b22c429180348483161401a423f8a7a38ba110c0650ad603bc27b420d8ef607de4318028822f1db43ae402b925e00aa084c117021242c203fc07f006907360cc90af0a7242c20c1c4c70069032e0028216806b00d40e68183186a032c222822f06690736065887d02ba060c10640cb81964edc2d48625039a49f421294fd08c6529a0e6c87d019506f643c83f0831316dc0474183806a01243124035806a356a070c37305b20dd201ac625006a00cc24c80e10306032c0c48624806b18940658499006a03845ac823b03130c64022403589320b4c01a8c35046a2d620c1c23b16b105763138044825b18bc5ab410f95a20b8460940d38a3e24da061c825008902f62058d02815318e434a400ba8de002a034c21f15c1018e11282311595009606680fc800b01a47cf80a900d206f403492f506f202f4054824500d225a4169848703d20094027806310c6118c25f8681002a1884952816701a612e41bb840301864dac1ab8351079a0014055865508f211741e4890f1226233448281f711ae0c340968477056a135c2f18f871d8d030e2cf80c31f8a12c45de40bd848a21cc03184eb048a01a44b482d3090e013c4318455127e20144df89c11222241405e92f5044102f61a382750d021884952816701a62762054c24500d225a41698487009e018c43180a91f3e13ac97a868104421884952827502ce034c43984550cd624fc40283d3138210bc2fa40a980d2121c340862102ce4bd47cf824512d20b4c027886308c621ec17492df04a60cec05380bd080612ec2518713015102f605e871309760f6c19f40bd8b1602a42518005067e0ddc1e4807d0562244a054c75702ba39cc74c84ba80d300940278063048a118c130842510f60ba44058253048208fc3ab80690526100c0ae827505a624e48f384e90c4a1ebc38991e280d3091443d8253004a013c212880b047e118c17482410eae0d84031826110c6120c4bb82d30cd639cc4de89bf1382233448488f1120a226403480a90f4a1e7c2c9858d021e1cbc31282050aca02f40bfc21d0a9d02f623988d7091902a6129823f0eae0d8414b834880d3094c1b0823f04c202a4389862504d61c443ab873f06220ad4214842f04e60a340348397072a1fa4096883f03b2077c0bf83eb268a0c22054c75706c21e943cf85930206163408a872f0c4a1cfc188820505660ad4139825905fe02f4061818302fe0fca031c025009e09141328011097e4a341298355039a00940278265002212fc11f8063052609d41a3841f0eae02a403281dc8153059c0c582d30cd62014054842f2825018e132841f0312132403181dc84cb0de4122828312d20b4c7cd80a704ca218c1b582531ce608ca1bcc87304890a0e012804f048a0a0c1aac87304810a0e122886304ca0734012804f047e21ec1299457046d0996012804f039a09144e0890510f618ac129826506aa121c11f834705050d564e0890504ca4a7c053833b048a21ec1298025009e18ac141895b06aa1d5c1194355814e0cec0e6858906210a0e149824104ea1d5c1a44265848a21ec1298025009e18ac4e08905039a107c23184830bd6105419d80a704821d5c132828304e60d26188826b81aa08da132c37904ca207c40a882700ee0a7466a8dfd169106f604284be804b1a9c01280090296512c0de82d2848b013c9468326815311fc3e98856812b196c4d592951dba017c9e0406d871e114c027825300da025411b8e3308ea00243608270812b08a410e80d10d7e153a036c4b904a6013c1c7845306920794201837704ba16241a38355093221ec212928d042e116c12d82b70bc214ac4e388dd00da08dc04a88c704d63bc2036c499041201b4122917d01524f3484e435586aa0d261a4928d07560e6e223820a8723016416940a586ba0292056c2e1015a10c21c7c36f071e08dc0d380492786013a1c7c223009d0e263db838e82cb05942a887ee8707448c3c8912482bf43340af437f8b3a46421bdd2290f0248aa09ac6590a4e04d21b7c0d10476013a1b2c23b08a50d560948270869309c40d181368687512c09440ad815a15140578390815b02b405483b886830d040e181af1f810d0683c81b71f7d0c6e16b84fe85c7)) (q (ReplayFast.packedGroup 6 0x40c1bb895125c20dec29881150002400c01780350102014c02b90d122f60c841e0825882070004801802f006a172c884832121a2040c0298080840b000480181b1231a00d407191910a2a001c45088a3122e4c3c1bb85cb22120c84081838f009e14c429c8999048e464a0fdc205114106c607191910a220004801831100fa001c50b85a9009d038e00090030e223d34156875f231503560e480448003000407180d4803b013c9db801c824b172c0df809986ee4b441bd4001856e17a4000805f024a462c1019443056e04948c58099228a1d7c8bd85e9000206c437c821e83630adc2f48001000e03548c681b1211a14642be8293232106c6092918b04060adc2f486e70001026606a85192322144c8c6812523164dc4a28917b0dea0adc2f48007000215f40d8820300be026449d908c824b0adc2f4800100be001c06a8a351d5e1464289857d232246348ca81b10d9207143788099072a44248468973007a026c48b8021024a15ec1aa81fb0a624e3215bc51701a9088633882c281ab28d475782b7000e03542d085a902ea46341a691910e021c8415b80070ad63abc06a8a350b4205d48c6834d232222cc07786d90db6464c8cb85c9115e00ec846853f1b2105d6020822081ab0adc0038571232a019451a8eaf061e13dc2b985e900b2434418491910a3a463417d8e290a0a07dc129804f233620cc8cb85c90da614a4642882d029603548cc847708fa1bdc3eb875506661a6c0ba891923690bee51a8eaf0612464428e918d056e001c187856b00ca13dc02785b3115e1ee401d803d23260bec84691090a7e02b42e5897f091d0c260328308861f0194380919106130d349f6918c8443138c01c86ad04410ade51a8eaf02ca0b748c6851d23210a4e0d8809884d7257c7a6425b8b9227fc9688376843f15f48ca4205922e0e3a0e0c2e9006a464415a918c832707240d98ffc819f033c75b804e82d307cc1224103822a040c7e840cf81e225f406740f181e21dec03684830f1e03c43bd826a81e3114c9e180492559033e75b80cf02d20da43bd887b00da07049e140cf84b60dac067816905c203341b4821f040a25241498fc90b523f2c08185391f7a064c078944685270dac102825b1f462734374829310fe080c421429380ca43ca102c25b043e08141b580cf02d20b840668fc3052621fc1b483bb1d890a4e102836b02d2033412d89a90b52001a12dc1690415081675b8204843f21fc1dd807c840b0dac0b4892d008a031c0c64169a2f21dec4ba806c82a3196c14940cf9d6e033c02281510092088c2384151845e0ee2067c21f06d63adc063843108ae0adc12d845b1f020d5c42280cf015a0ee44e781e311ea43642618f9f0409033e7c08357108a115c1b58431009205a423882d3019e054426142938012435c1694279845e011210fceb7014d08569d79304841b1f6c3824203884a034a0f6c43f26ce09e20f5c85121ad04ce0f681eb0611034e09984e9041a034c10a839f041a08540698acb05a604cc1018ad50b4a1a64431841d084626bc1498ad10a920a0a10ac0d3043e087410a421f81a6075657c821f169d04ce18780d3041a0754032808b008200ec1d3819b06860ac4099821f05b504ce0c18423026642040558af8826704cc1cb823518b90d0e032808b0082080c0ea8657068624021d3c20d15c20834069839f97e20e6e11482da872f04cc2118ae885630afc1588af0857f087415f419b803a08d40cd4391a26e07c485c4389833608a45f4434798522fac1148ada8687178c31b88350d2902a631880a8861f0e8c10142f784520bc61b08272857f08d46374215846a31d2106c20303aa26ac01d8009041a0b4c15f88ae841b080c0ea89ab0076002c9a3808b0a2e4ea2069c20303a619dc8de86210866034c32d875107463532069c1d503a6080c8de821501a60832147c261051e2c5a131ccdf068e2d1a069c1d3040619dc3108491087e10cc01f803b04c60bdc74680d284c70dcc1b685a91bde1a62069c423007e074c10186770c4210cc01d843f05ee124401983a322a232d40698262842b07540e9820322a219dc3108491196a10fc219838527460dcc10a830f007e00ec17b83a300662bf43a6826305e244948c981f107cd098e4598262861f080c0e991bd03aa08361068e2485e3134411a82e11875098e84d89812119085610181d30cee1884248843f086646f410a8e25073e00ec9d18b4f06e60bdc617830f1955085610181d303aa0214106c6770c4210f4a6e92bb0429080e20e842501a20754101820d0971080e24c804f0686080c00488a705a6031c1788388841b126402787ef041a013c1ae849903a64ffc131839702560e421cbc04f046a108c1d3420d841a01b21cac4f90e290e3e27c907a871b13e429a437f89f2133a1bdc4f909950de627c936c86ef13e4292435589f20e3201ac50300690d463898034869b140401a407d80fa00d21a4c58700690cfe2c98034866b13f401a43118a1200d2186c60b00690c0e301803485d3143401a42dd8a0e00d20d8cced06fd06a60d881a881bf3e0406f42038932080a147c347051d09960d38264848f1ea41234169860605a2128ccd90699093602584e309ca174c126800d10c60af44b3852710961764128883a827b0e1409e429d853a335215ac6dd1139059627d80348297) (q (ReplayFast.packedGroup 6 0xd1a091c0351fb10466431868f0a59045e4338c90821b004427b4109a29a3fe4145915681fb20e412240eb81d641341a6905e81d700d4174926681c7066411f81cc818b0314932831120a503160b2803520b9029606792868147053c229409b8572122c1958160810f2f8c229887102b901b62be83c50855010e043821102462632015c043005616940364043805e0cec04d8043014a0ae4493939e808700ac017833b0136045c02182b9124e537432d8b80813700bc015833b0b1e0984746867310f21c7c04d8a4f0bf20fa416584270fee119c1be81f5048a151c0f9402f819600ac9e5802e81371c7c3ae887912f621043a28727041900ae094812501460424015842701c604b409480a301fa0314022807b0676043408c823b1f8a08bc15d9049013604c432d846927b603ac45f82d302da3fda098cc290306309a096c02b025a04c40c384268263028c0928129021104b632b80a3025a4f6c169412d80560314085c30d0089028e01580c5008a0cec051804304c20ae449382230215044e42192a3056a53a2051c5a90056031419d80a3014a16cc3b68599273d031601580c50b560292084c113023240ea062c5a1037a010c13082b9024a04a419d80c5124e00ac5c040c5840e031408441258056126c09240bd84562edc05e412980560242085c88b021504960dc8bc681fb044c08081191fad00ae06580fd05aa01549d1802a823b41941a69052820715cc081411590721a52085c36118e5040ea1a8571066503fe101803b134903f6a2e80cb81fa038c129835b019503f618f80e280db03441b1806c81e7052c25e400980120b4a00ec27304520072073c129114e031a071c35d01a102ce15f834680bb19cc75f92b080ab01749d1805480bb017497a8260812f30b41a78c0880bb517402ad2f5012e0154002805c812f0cec943808106960342040d2f504b9017604b8253069e0dc202ac25300ba0d6c2aa404386ba0d841a98ca8805f0d7401782d501a100be14792f500570bdc1788363003b08d45f740038e02000c00e94cb00563fc416985f1106240d2015c0352676004438094cb106201542b885731176278c49a82d2803b000c2b9802b000213d433c856b0ae2007401a802f008620e441b8081016653a445d82d7262102ce19981f70555020640b8054805f20e42b885730bd20924418883700aa22ec9a892152426486c90c92170e4a213c368802e80ab01f4027401d80aa0074814851b26a2191c2d181f7107240da02ad0311faa37546e9867901de010c199901506160972021c3c10e524fba00ed02f20621c9436885e9049220dc81985c9003a20e43949037206a213c017c6f70e9500768188fd5066640541858cf4800700ac01786dd057a01541888dd3003a20e40218002803b01541888dd3005e1b74015801c80ab00bc36e802b1e32015400ed33b002213942718057107200740fb87cf0af204c202bc8390c4d015601580551072000e017801d000612cc33885e726a1000e0fb80030afa1f3a02acf19005e1b7415e8043808e0aa4272402f805e0c440b29028805f40ac01a920e805700040cf8701106220e441b801d008640ac81a903302ca40a401783d70fae1b5436c82bd0e5e009c380805500ae07dc00187a90aee40c433c86f7109e00ac31e880726a23f844d385c307262e1a021c01d0db20af439780270e020c4401a9225241e0f5c021805500ae07dc33c802b26a2039c3864057896604b433883d1295501561e380fd16e1010e2f485f129964572017c5e90be2532c7f8401da06e0c44913400381fa013a000c0012006000c8c5801d055a464200ec00323160004801801d228a01540db805723324dc41df80b3071a144428a894f12b2463400383dd114a00bc14a8a2102f202048bd9109023a042c07f8071211a4344021855881670004801801d00ae000c8c58311006a001c8c6851b0ae6423486880f30ac2146c729895727de0e949a88647009d015e001918b0002400c14a917b289e0004801801d228a06dc414919704b614448c640038002400c00182e9232220c400e914526e24664000900300060ba48c88035231a1b743808311000e1bf40b888371072285c8ca9193232e466c41186f70e4a1b343eb884f15521a22001c01d228a000480181b700ae000400e9145000609ac9b840038002400c0019109003a45140db838d129e0f74059942480070004801801d228a06dc071919105d2000c287918d005e1b2414c917b00e21c3c0819371071a254497083790a622ca4022410381c646440009003003a45140db82e90006143c8c6825b1056465a001c00101c6001c13580012006038c8c882e9003a45140db9371071a253c4ac83dd114a000a059c3b70165000e000900323220ba402a81b7022a02047a6800300e250d439483b726e205e2071c001200628d475780e3062200d40e08007231a1b74025854b09ca15bc9b940e38002400c00e9145036e015e288918d04b6186200ec0012006072400090030362463401a80e323221454003802f0206423429d810b003a07ec040401d8002400c0d8918d006a038c8c88515000e040c846810b0a761c04037802f146a3abc029805721a245ec6b8934106460fb4092804f221203d4339869325de07f402281850039040e00090030362463401a80e323221454003802f040a) (ReplayFast.packedGroup 6 0x112431d83fd105e1a52011c005058e4a6424582b900be18ec011882f2199008e00281e708d60c1442580730c76174c121865b1076218c43c800d011e135417f802309e2240a039c7190569017e002929903ce0ae4245846b060a017c039808d0dc60144a0b82ef0e5901ce00282b908d6079c1ec85d3058e090c32d82ff120601cc9b0800508d60ae432d81e70d1a03b4324856d07a901ce002883b0a361a62033d4dd0009017e002865b0d5a53742714059946e18546f2404f817e1cb2024c1c91b1100ae1c08005800a013a014c02b000200a41cc402b942a0a9c064402985120a8480a4021858e0cdc1224017a6760044988400580ee00a42298017064e00ac0108005095208745798236800b00ac0f78021002e10941648017000a032c02f8385097e09a402c402b802e109400280df0a9e02740048799005613d4391402b802e153c3518485009207dc0334021802e109400280cb00be00843a685950056153c04e8073205e063c0e7813c8057005c00285950e9a032c0f780ad019a029c855402180be0e1400b80210a9e037c015808103fd00ae2a78017000a05fc11b896905a6078c02f8253041200ac1198387042d016602c8000804311944c1802080b3005c002805f070a063200bc059002d017e02f854f03ca016401480d100f6114a02fc1ef03ca082c02c80d10052114c00280a71f350166014832709322204079884d010e002411a854e805708dc01584b8805308bc2a780a500f2088c117854f014a0124014805905a607dc237805f009218142028c8502b211b2052c23b002f005c129405980b24ab203cc99d014a01e404e80bb029e031e18682d28177188c03c40a58e9201e204ec1b500f3012405380052532093a039c073001201e4051407b914e0014063407380f601cc04e81c908a501ee06a807b013a029427485b280f7027405d807b01960014274816d014e169a05dc0a500f70114274807a80e74b6405d8465125201cc19e409d80e643ec0b7814f02a205540bc84a703a2002432d936102a21a3443190fb027e51bc00f906908ca079c1d194dd1aa2003404e417982de053c03980090cb64d840a8886303ce0774a6e800d264905be9db85a500f50556004841907dd008696c9093125202ec090939b0042062c00441458dc61f5209dcd5f10ce367209bc24102da2dea08dc2e905ba40aa08ad02d06224872078c01d16f503a65b280e783360e22070c41d10be13d45ef8b9c819f0ba401a926a814f029c0678e02815f02bc7ba82e91bbd02be18882dd1bc502a6027887d12de2dac02780a913a221f416f40a9809e21f405480450d960aca054c0a90842039c3fd80af009e018443e80e106062dc2070c4f5119203840ec8bdf03b903862fe8840815f25b402740a981c2013c43e86cb01ce1094027806110fa02a42e181ef16ca060c8e1862f0c5a18cc22680af08c6517c136843f0dc21ba417f82f5281a1caa057c04f00c213443a681ef019a02bc85d40e7884a013c030887d12da1d92070c04504362be2057cb6515c202bc58740198032022a05cc0b902ca0d3490e40b9a41e0b74908402b80563e7c475804f0092153c1178f9f014501de078807704e2013a03bc02b026d018606789b280bf21cc1b3402b805602e2021c07707f9000e80a80011e9a0a24001902680570c64024802b0172002c32d80f8805702e4070804300be039c11e815508d23ea402280490056045403040e18086017c073823d02aa03a42348fa90cb6012401581150236353445694370309010e07384691f5208f40a2804902aa03a4070804300560db2070c04901c102f620880bc822b3a349d088ac81cf00ac02480e725ea3a32073c02b0172046c02f865b04020114024813b022a039c21383e1279605ba08ac0b900be196c33b8114827702e432d805f0cee011409d8115822a039a08dc65b0cee046a073c0b90056039c030413b817222fc09d8957291650d209dc02b0172017c32d8201009204ec0b7c3751e9904ee2d480b8825304ec05c40e78092112c1ba40c18a96012c9b98da280c3072c0cc405f80be018451e893b1355017e33b91bd0c42017c2198f00817303040158049009e039c1b2402b80564a6402483ff06de0112015d3d1025200ac16c81870d5a0b64024837308d60ed494c800b008a0a6c39680b9017e196c94a82cf087e19dc0bc80dd05f2221c1d4826f204e52cc278807e825300ac39680b9017e11ac32d9295059e0124005867702f24a6402282d9076a08ec03c93d106e6061c35694dd02de0374094416f89c640a4443826f204e056420588b8805711ac1da804900561cb405c80bf0cb64a54167849505b2067c0b78b35068a2c520cfc89316a105be02492990016011416c867702de218c250828f07164334169860504c505be23583b5009200ac94c800b008a0a6c16c81b905a605bc1728275033e2c5a0dcc46b076a012401582d903720d7c1c58b7a83730e2c147419f880a181436181591635061e23583b504fe0124005929906e6061c0cf802b03630a3c1af8b7a833f0124005872d0cee11ac32d929502f24a6402283b5030a06660e49026830f078402241858cb619dc0248427074204547a641798dce28f4109416d867e0d246cd4161836601120aed243006a40fa098d325299504b60ea8ae0825310cc88541258562)))) (q (q (ReplayFast.packedGroup 6 0x2743a68127026e084c417814505a6255c0a6800902150536078835113be042401a85f120c505162b5809d013620d441c80bd10c6003427a8877031a214c031812501e203a4594818306a2412c8f7828b235504de0e8813104ca0112093c72f0186009e013813081eb20e4072883501ba0e9450086e3039a532c06140e5848a0384a5540e3886607b2044c0df0111038606f814e81b7049c1cd84d0811708ec17e406380c630da02fc05f10ce0b6a030c12d032a0bf2028c235187d00fe076817a803b01441948229043a30c2009c20300ca036c0308711002613a40458335007e06041518006802713a4030871100ca036c07a885b003a078405d81d502b6080c070801301162f7c0199435271a00fc0c580d5024a013c89a923f000e065c41385cd24c5018603280db01ea216c00e81e101760184071925f09d2035402740e380ca036c07a885b003a078405d81d502b614645ef8033031620cc06a804f226a498c2e6812480c313a403280db01ea216c00e81e103aa080c070808b17be00cca1a803f01c606ac072804f0a72018407440e5800e23f492440e383aa03d400e81e100264e340709435006602ec0ad8203031620cc06a83b1009e001c072912b249a038c09b40e5800e0a240a2911881b7216c0ad82030bd2069c0a68085007600fc01e80e11cae07640b880db031207f4072919c81b744a406d834d225907f62f48189286a039414691de831317f40c480db248106260c480db8bee036a0c4c16903f905c6101814d007a076472b803b02d20214070803f10b6056c0d385f7286a17f406d81710312065c0fec5cb024a07c605e8840832f0a8c0b49269072247bc1de8c2083130a8c144911a82e305a40cb8171221a0d348884171831207c40b84197a12a0d348484189a2fe160c8c1417182e20a5c8d54171869a172c8e283bd1839036e07987010ad601dc03881710e4200b408c80bd0872036c5dc837482b7037c0ad85b700ca240446c4019805a0cb2009c013003106061a69248828b172c092402381e6008a09bc5cd0726346a011c0df031100760a7815b003a07ec011824500ca13a45ef405185062bea011c0bb01aa053c04684e918a1007605d82011066060405d815b04021b8401181fd0406395c0a7808d028a07540c580d50bda1d340288137003a13a40cb833f062609f418088f2826f07540ad8e57024a053c0468b6509d204dc0c1800724be0a8c91f418184021b8405d802303fa080c0ec8e57173a053c0468635007e0e740c0818b01aa072c2f6874d01ba0a741798e43092d080601181fd040607641d883150bfa20fa011c1fd029e023405d80d5004614646284023817603540fe820303b2053c046815b0bfa20fc01186ba83fb053c046815b03fa13a4a55406980d22be20ffc839017507f60ef80fd017507ee0259328805b1b6c016883c8357499c0b29274800b06ac002406180c2001200fc01f0009046608c800482a3054400241eb83d600120fbc2150009015e02b800482eb05d40024113822600120fac2210009017602e800483e71b2c00241ef8b6200120f2c6230009078e4b6800483c34f14002400b801600120ead3a90009073618d800482bf057c00240ef81de001209ac1350009025604a8004839726bc00241c1928e00120dec359000903d607a8004835b06b400241b9850e00120dac2cd000902c60588004834708b4002419f85aa00120cec5cf000904e609c800483374c140024199896600120c7c8c500090636a74800483174edc00241878c4e00120c2d46f000905fe86b800482f743340024179a7c600120b7d1c3000905b64da800482d326ac002415ba7ba00120aad3af0009053e9b08004827f4e74002413da566001208bd3cb0009041e2fd800481e719c400240ed8ce6001206fc6570009035643c800481a319dc00240cb8b4a0012064c5a1000902fe4388004817b21f400240bb8d320012056c6950009029e3498004814b1a44002409d8d1e001204dc68d0009023e32d8004811b1964002408185d20d34814407b80f61e343cd831120c101ee03d91f10522415203dc78905d2416203cc0050a4e19cc32c84d904a901de1d1800480e7191c002402b800a1904319863b089e191401540718b520012024c005001a218c406402b8d2a537408c40238db21b8441f401b800a006c32d802b0045006e002846b0cb64a540118071000a2774011801b0b7e048438794051042508a021c107008900aea6e895680470014235865b252a0014011801f05b2463c002807700f2010c011802b003e01cc0244079800a007c0158023084d01de002801f034501ce05e822a80d74c944dd4023800a11ac32d80232529017e63a8117191d013e0b6813716c9008e002804f000a4b3c002801f00be4e6c43c802300d6285c00288330242007c16c94e9033901ae002848b003e0ae416c865b03ce01ac1fa883f0892176c2ea81690d1a12ac324856d067101ae037817a80bf0014011801f253201140838043800a007c23580651e01008e002848b003e11ac15c81e70046010c471805f107205a40ad806b0ae20f5202fc00503ce007c235804312de026a021c0050046122c00f865b0c8218ec02185dd106a4332021c84b0892117c9cd804307fa1ab4417882109ee24c40024023800a122c00f846b0cb6079c011809b2736) (q (ReplayFast.packedGroup 6 0x16e08d8114809b004c43180710082013408087bf01d1013608f804516ca218c076822f020e02b2020c863007303b409c4037858e01344a486eb12aa108c157846702aa07dc0a9818f0ede16ec9bf806f03b5004e43180ba800300040098581001e00e42c080b88003004c2c0800f0a260002009c0e3006e003c0098203019603ea01bc5130027004c0648203001e038c01c80fa8027080c00780e3002600dc07d804109c61ab41fd4037806e038c02e40378ae215cc009800f07f61bbc4ab93e705a6038c0d3806103a6021402d80d9069a00da02dd211245643ac91791d5240648a41de824b00b60c2c13b88e711d22624041408581ce0372041c6cf0e4a1a7c4018760806f484414b91d0801f31ec00982d28003047c073824501a604cc041808501c603ec01b911d223e448c14b82a30002445438785c70dca003c89283830fb100de08f824501a6038c0d380d9023e0914069808301c603ec0428133034e042490880370b9602641bb85390a76254491490a925c202dc1bf86d70001042607180e7038a0a5c15191d1231a1c3c2e38a470dca178c90b92130b9a1e446d440fba41e487490081c52241038e0e7806081b347fc9018583223901be03780e7034a04fc0d181552772036419240d1821217c483191f505164712010c0fb00c2077420e842303ae03440918021286a047c03b80cb01d2038c133402181960082091c06103ba20e40f940d1823e0494032c30305a50186068811f00c213a403240e38b1a04b2032c065040650ca030c00900c1028608f80e700c20614050801f09a1034603b914b01a2188421980e3011e007c6a640e39f3e034445a8cb5023e039c1b9820303b2452c1898621006609ec07188b30509017e08f80e700bd047e08f818a82430234053411f8196048c090811f1165048e090811f04064f9c0f8412182da047c004812300ee04c403380cb03e618cc31a80df048a12c427681df03ba048402584bf02c60694495842c8263048c212950b03e1048e09185150315048e380811f299605aa08fc0e7023e078c05e84250031047e009842503ba17f40f840f781be019c07b40c38186080c0ec40f780ee166a05ac0710175025605e813900f100f604a803d016a03dc8a541199bca0d346ee410f811a02b2080c13b1b3503ee06f8066804b0db401240e780e2039a03ac07505d20422070c0e1088101760ef8041134900ee03b88db09ee4cec35694c1048a0c4c01d805c81d7004c12240e781aa02ea01cc07701c200e2060c14320560a9490e40a980f2021e111822f17e101e60548ae080eb3fd41a68ff880e701cc17480351eb901ce6f1834d1bb5015e1ba832f06e5014e7e281f8808f0324022403181820ad2002c0050062131407540318e0200142628075001e00c402380571bd204c40298ffb107207740b0405780a60014023870100621314007807510c620e4006815d0262071c087405382de011e0188573000a131400780df0246011c07d8858808f037c00284c5001e2164018809d0ae60014091808f0e0201c4262800f02020c5c81788db019a4cec17580470d3a450439086bd005a21442128590808f037c0478147008a00cc0738183016500c6002803102ca415a018c0350009003e04680c91215001603a8119026a00c4007808d01da03242938073000a011c0c38863028a1b743808da30a1609340bb85b9078e27a4a6582d300ae01e43a982c1060e05040ed882d17c2028c04383f9053e1e7c128866b132e2152007c119001e00c67c48f630dba0af2007c135023201d409b856b001e049c02984f301de00c49a8811d0262027441d4053a642255c00b865c806301d409393210ae615ac077820f11124d44861913d238243e49429175023e070c1248053072600c2007c1370ae601c409a811924ce43dc380814d008a053c07d916f0232499c0ad8b710be21bfc007415b83ba20c441c81ea829f15cc87b857124da01c403a813129960f14047809d0296003c93880fb109e0b8c0548ae2829b072409a4137826e04d41889260826f04d408c8075026e05340779351028904de09a8119026e053600b8144826f18c409a811900ea04dc0a2c31124e904de9a882b5066104d608c8075209a417c6f486dd026a137c27180df00224cec0bb856b029d04d636e8de900ea03b4064852700e6011c27281f5030e12d44f4411980ea0ba48268de905ba415c08c90670192049e22680ed0ad64d0a08ec0c90ad60f1407788890185046616e905701920b7482b8de90e2201d4990811901be127c32e4119a642403416e90571bd21c4403a820f09c2222426f8fcd00223fa4356839300e20d4432e8b7b1b3634bc75289c905c103d60398135008e139435886ad07861702049c07f01264144186816520b60b4c0c980f31be637d438081a70bee15ac0988119011e06840df8feb02be10840c84093a6221b749a882b500220af406f933b012603d40e183111cfa4c9489d40f581be37cc19840e581be023471b40cf819e0472013c0d5004d02060409211006a40b2035c06f0ae601aa04dcbc5047630b2013c02701ba0fec021c0130121009e04d82591402009c6288244804f027404d8863001a010c06e872f004d010e0ee804281370374431800d1072039404e812701361b94443409b9072039404d80dd01ea15cc431800d017a) (ReplayFast.packedGroup 6 0x5400382fd25ea015413c8096801700140738077000e08d4114823b008a002c1b1805517dd002e033807702f2001c6bf8005045208d45f880050476011401982d31f3e08d4610812b183203dc1818c408013001c03b8005002a357c11a8c3a800f0014005806700ee0114003803d002a022a003c00500ce01dc0058045002a000c4a6808b000a03b405380670036002c0f3857300d6084a002c015169e039c03b8005008a001c0198b71041200dc004845909322dec97a801f164206ec2038b7e803f258c0de857503950026047801f01f1001e03b8005008a001c034400581ce00ec0d3807716d6037c0028b3f04622b841128af9025207bc2688026800b055c004803b16d6010c073819d16fe079c0d3807702b22cc420282d30ed6008c04f84d101120012004c0ed007600245b5403b846200ec5704043844a2be201dc08f00ce0aca013c067004e00f40024037844e2be201ac06f222500c606f8112805f037c11c402b823e358a014c0e70e41009605f86868043039c1b9401b80560122005c11f033d001e08f800b01ce054403b819f011e019c00380e301fe05a200cc1110051005e0738018802b005434e85730315005600a80ed017a00d409c80a8802b03b405e810e802301840ee400f81da01dc101824503aa047c0018117027a003c09f92f52296030c1b9874f0afa07ec029400f83aa047c0078003022e0084078400f89d2000a006cc2f04ae312a004c86302f5001e01384d10009000e003800d00060b4c064810a8007001c1698203083a002408f800d00e2255c00180c9001e0334a0688db09ee1ab4385828100220dcc17392f5034a01d2007c00d0ae2032400382d30406108c20e811f0ae601c44ab8003001e00441b9808325ea005c00a83030121005e06f820300060054431816e802b005c0674011823e01c40818080801f03241638571023e15cc0388957001e040c1ba80570432035c06e810c801f047c1b9805d1e99003600389570006026412280af002a039c08f841d01da0094018808d0a4e0034007857d0022006c097837300b600bc03d8b7a8063000c003809901c20912006c0ed011a061c29394271156066c431800f035a003412a801a804b002401d401b802219049ae80f4802b01dc00d4011802a004426d93c88037001c0638044801f14cc05240078086003c00380770066005e01380a10009001e007800700860274431800d01aa02f4079807709ea15ac2b98027008a21dc0028265264a452c031885301b5001e07981210006010c122800f01aa013c99084f309ea001c5948266800f010c00780d500060914990804f017a001c20b943504cd001e0018427000e0dd41b989790036018a003c2452642013c003400f801e062c00785730d3a047c0c3804503ca03cc0438094801f009402180f30006061c022800f002e091405281c1009a4cac072844d111200143bc81af0a7a0d02007c025000615ac0388187008a010c0a58031006e00340078779008e049a01bc14b0086061c022856b04ca00dc06f80ef04720164a27883a806f01c41598090806301cc067807f02320acc0778090804b000c0c3802501ce013c3ee9435008603ac01b8266804b061c00180f3004a4c84018817b089900c63ee9435008620ec5e980590239009601981510086052c00e80ce800701e40188839030e047c0738c51009a080c002804f01da10740a888310e02285c39086df00be4cec1e388db000617442eb80b1043215c401284d0800750d408f80e705c600bc03e8003207a0dd41b9857104320ae498e405f806201e441c8151029600cc00ec11f01ce03c402f801c80f300c410180e71072003c00b818718a2001438085732996521c0504031907200c403c8084812336ac6d488671ac502160c3804501da02b4047814680f320e40c3803101da07fc09c80790ae61a7203cc087008900c601882d3061a0522018c839006207940428078806320e405a803102960b8a018c091107220dc418800f002e0f040388b7b029200c40498b6518a201fc002902520da1ccc39882b304961bec3eb825e806320e4042400f801e0184048400f801e005e0628017006249e4188906480630ba416e905c802f005c0798199014a02349a84017830e005a007c031001e011c067800d0192047499089570959011e6fb82e91f2d003e0238031019e003c05c85f105a603cc9f78105074a083c00280a301921132051c0b90be2033c0da80a2817341bc174928a8147028c174906d20263fb4269817281474a248e390c5227e0b440b940478062033c006800f0352259c18681b705a637dc08e883a806b047c0514031801e06cc01a8011019200c499e4035801e02ec0d980b9006a011c038800f05a617c437f906e8177032498840b980e2003c05c82d30be21bfc93940b9801e414c0db8047819200c60ad8044801f011c8b980c9008e45cc065800f22ee011c8b98ea11d460d34174917102ea3ffa007c04722e602e429080ed001e00c205cc04722e6032c7ff8ea11d4600d48b89351002e037c9d340b781c60912023c581017500c60488ea11d463ffc01a82e922e245dc01881a9008d02661018090810b02340bf40078182001a000c11f01ce0dcc02e800081070dcc249805680b3016444f831c81030174040407580ea03442f8834d05d2414202ec2610361))) (q (ReplayFast.packedGroup 4 0xa2006c003002a0044031400b803a005403140058002007c00240078196004a002c01510c604a400280068013039c048400781ce0032002c2350009000600a80e70012001c06f808f01e2002c007801b0001003e00280e7011e023404d80448017039c00280df011e01446b04001800a4bd47cf803305a6015418180cb03e6002c276800f0002038c05b90df00420062007c20301f9002e002805501be02344aa800b040620e40078cdb00423d32005cf9f002205f4000804b00690006046800104b10026002800701be023c004800b046a313400dc005003e072c0a580b301960192005c0091ade007c17e4009800a001c0478009046a08a45f88005000e0234004823b008a0d8c11a803305a619ac7cf8033109a001c06f808f05da308462089bf100a04ac2da889700163062004c007011a002400d80448013001411780088037001417e92f5000e037c0468d5f00663e7c01582d30cd616d400480ab19ca34ec7398805137a26fc466889711ae344c005c4230022059c2f94009811e30ba003c01500160bf40058015000e30bc00280e725ea006c005800900ee019c027800302f200541178045002200cc7cf82d31ada059c6b78005015619543358ce51a7639cc40282c5137a26fc48d8897069a150c31485f28037039c002800b00ee) (q (ReplayFast.packedGroup 2 0x54002800b03d2001c00480330006358c15980448007000c0c3802f00610026431803f10c60054169800d06060022006c1bd00da1e12003c0070001002e000886303e6000400588630006005c420400b80820032002c00110c6001401c88630016009400681b90006003c420400d800e0f14006400f805a) (ReplayFast.packedGroup 0 0x8863030e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36687 : (runProg 6 (evenMask 217) (s36687,get4 s36687 0) p36687).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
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
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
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
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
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
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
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
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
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
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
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
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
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
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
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
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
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
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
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
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4653 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [16] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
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
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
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
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6045 := (m.poolC false [5, 17] [12] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [12] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [60] 0 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 23] [12] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6355 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 51] [12] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6387 := (m.poolC false [17, 54] [60] 0 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6393 := (m.poolC false [17, 58] [12] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6395 := (m.poolC false [17, 58] [60] 0 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6397 := (m.poolC false [17, 63] [12] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6401 := (m.poolC false [18, 23] [12] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6407 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6473 := (m.poolC false [23, 53] [12] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6475 := (m.poolC false [23, 53] [60] 0 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6529 := (m.poolC false [27, 63] [12] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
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
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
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
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h16 h20 h44 h62 h72 h80 h84 h99 h103 h108 h124 h126
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u35 := (R u99 Z1765 99)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u97 := (R u113 (R u99 (R u65 Z1701 65) 99) 113)
  have good : Claims4 f s36687 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z2999,Z6793,(R u1 Z3 1)⟩,⟨(R Z719 u80 80),(R (R Z4113 u62 62) u126 126),Z7635,(R Z719 u80 80)⟩,⟨Z1414,Z5097,Z1414,Z1414⟩,⟨(R u44 Z2243 44),Z6038,(R u44 Z2243 44),(R u44 Z2243 44)⟩⟩,⟨⟨Z163,(R Z3314 u126 126),Z6907,Z163⟩,⟨(R Z985 u84 84),Z4551,Z7816,(R Z985 u84 84)⟩,⟨(R u29 Z1569 29),Z5292,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6238,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩⟩,⟨⟨(R u16 Z361 16),Z3538,Z7180,(R u16 Z361 16)⟩,⟨Z1147,(R Z4802 u72 72),Z1147,Z1147⟩,⟨(R u44 Z1832 44),(R (R Z5586 u62 62) u126 126),(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R u113 (R u99 Z2604 99) 113),Z6430,(R u113 (R u99 Z2604 99) 113),(R u113 (R u99 Z2604 99) 113)⟩⟩,⟨⟨Z542,Z3816,Z7493,Z542⟩,⟨(R u93 Z1293 93),Z4904,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2030,Z5774,Z2030,Z2030⟩,⟨Z2843,Z6622,Z2843,Z2843⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u124 Z3035 124),Z6814,(R u65 Z29 65)⟩,⟨(R u16 Z781 16),Z4194,Z7663,(R u16 Z781 16)⟩,⟨(R u124 Z1452 124),(R (R Z5136 u62 62) u126 126),(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u45 Z2299 45),Z6082,(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨(R u65 Z232 65),Z3353,Z6966,(R u65 Z232 65)⟩,⟨(R u20 Z1003 20),(R (R Z4703 u62 62) u126 126),(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨(R u16 Z1626 16),Z5438,(R u16 Z1626 16),(R u16 Z1626 16)⟩,⟨(R u49 Z2492 49),Z6290,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R u65 Z434 65),Z3613,Z7230,(R u65 Z434 65)⟩,⟨Z1184,(R (R (R Z4824 u62 62) u72 72) u126 126),Z1184,Z1184⟩,⟨Z1863,Z5634,Z1863,Z1863⟩,⟨(R Z2677 u84 84),Z6473,(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨Z562,Z3848,Z7516,Z562⟩,⟨Z1347,(R (R Z4964 u62 62) u126 126),Z1347,Z1347⟩,⟨(R u103 Z2058 103),Z5839,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨Z2863,Z6680,Z2863,Z2863⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u124 (R Z3103 u108 108) 124),Z6835,(R u65 Z65 65)⟩,⟨(R u16 Z797 16),Z4346,Z7691,(R u16 Z797 16)⟩,⟨(R u93 Z1491 93),(R (R Z5176 u62 62) u126 126),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2323 109),Z6126,(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨Z291,Z3420,Z7012,Z291⟩,⟨(R u93 Z1083 93),(R Z4745 u72 72),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5497 u62 62) u126 126),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 (R Z2521 u97 97) 113),Z6370,(R u113 (R Z2521 u97 97) 113),(R u113 (R Z2521 u97 97) 113)⟩⟩,⟨⟨Z488,Z3690,Z7285,Z488⟩,⟨Z1204,(R Z4848 u72 72),Z1204,Z1204⟩,⟨Z1945,Z5667,Z1945,Z1945⟩,⟨Z2764,Z6510,Z2764,Z2764⟩⟩,⟨⟨Z579,Z3884,Z7552,Z579⟩,⟨Z1374,Z5002,Z1374,Z1374⟩,⟨(R Z2133 u97 97),Z5958,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨Z2882,Z6715,Z2882,Z2882⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3263,Z6870,(R u65 Z116 65)⟩,⟨Z908,Z4450,Z7743,Z908⟩,⟨(R u93 Z1527 93),Z5242,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2364 109),Z6186,(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨(R Z326 u39 39),Z3493,Z7096,(R Z326 u39 39)⟩,⟨Z1127,(R (R (R Z4766 u62 62) u72 72) u126 126),Z1127,Z1127⟩,⟨(R Z1760 u97 97),Z5537,(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨(R u113 Z2553 113),Z6396,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z509,Z3739,Z7341,Z509⟩,⟨(R u20 Z1220 20),(R Z4871 u72 72),(R u20 Z1220 20),(R u20 Z1220 20)⟩,⟨Z1972,Z5734,Z1972,Z1972⟩,⟨(R Z2813 u39 39),Z6550,(R Z2813 u39 39),(R Z2813 u39 39)⟩⟩,⟨⟨Z618,(R Z4009 u72 72),Z7580,Z618⟩,⟨Z1394,(R (R Z5052 u62 62) u126 126),Z1394,Z1394⟩,⟨(R Z2185 u108 108),Z6000,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u113 Z2933 113),Z6752,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z3021 u60 60),Z6798,(R u1 Z12 1)⟩,⟨Z724,Z4122,Z7640,Z724⟩,⟨Z1419,Z5104,Z1419,Z1419⟩,⟨(R u44 Z2249 44),Z6048,(R u44 Z2249 44),(R u44 Z2249 44)⟩⟩,⟨⟨(R Z189 u72 72),Z3320,Z6918,(R Z189 u72 72)⟩,⟨(R u20 Z991 20),Z4587,Z7841,(R u20 Z991 20)⟩,⟨(R u93 Z1583 93),Z5303,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u44 (R u16 Z2453 16) 44),Z6254,(R u44 (R u16 Z2453 16) 44),(R u44 (R u16 Z2453 16) 44)⟩⟩,⟨⟨Z365,Z3564,Z7203,Z365⟩,⟨Z1158,(R Z4807 u72 72),Z1158,Z1158⟩,⟨(R u44 Z1836 44),(R (R Z5596 u62 62) u126 126),(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨(R u113 Z2614 113),Z6438,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z546,Z3821,Z7500,Z546⟩,⟨Z1310,Z4916,Z1310,Z1310⟩,⟨Z2044,(R (R Z5784 u62 62) u126 126),Z2044,Z2044⟩,⟨Z2847,Z6656,Z2847,Z2847⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u124 Z3080 124),Z6819,(R u1 Z36 1)⟩,⟨(R u16 Z785 16),Z4215,Z7673,(R u16 Z785 16)⟩,⟨(R u29 Z1470 29),Z5141,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2306 45),Z6090,(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨Z261,Z3373,Z6976,Z261⟩,⟨(R u20 Z1007 20),(R (R Z4729 u62 62) u126 126),(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨Z1641,Z5460,Z1641,Z1641⟩,⟨(R u49 Z2502 49),Z6351,(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨(R u65 Z447 65),Z3620,Z7238,(R u65 Z447 65)⟩,⟨Z1191,(R Z4829 u72 72),Z1191,Z1191⟩,⟨(R u109 Z1905 109),Z5643,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2713 113),Z6478,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u16 Z566 16),Z3854,Z7523,(R u16 Z566 16)⟩,⟨Z1353,(R (R Z4977 u62 62) u126 126),Z1353,Z1353⟩,⟨(R u103 Z2064 103),(R (R Z5848 u62 62) u126 126),(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨Z2867,Z6684,Z2867,Z2867⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u109 (R u93 Z3150 93) 109),Z6840,(R u65 Z69 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R Z4363 u62 62) u126 126),Z7706,(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1495 93),Z5186,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2328 109),Z6148,(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨(R Z295 u72 72),Z3430,Z7029,(R Z295 u72 72)⟩,⟨Z1107,(R Z4750 u72 72),Z1107,Z1107⟩,⟨Z1733,(R (R Z5504 u62 62) u126 126),Z1733,Z1733⟩,⟨(R u49 Z2525 49),Z6378,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z496,Z3696,Z7310,Z496⟩,⟨(R u20 Z1208 20),(R Z4853 u72 72),(R u20 Z1208 20),(R u20 Z1208 20)⟩,⟨Z1950,Z5688,Z1950,Z1950⟩,⟨(R Z2781 u126 126),Z6518,(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨(R u44 (R u16 Z583 16) 44),(R Z3973 u72 72),Z7559,(R u44 (R u16 Z583 16) 44)⟩,⟨Z1381,Z5011,Z1381,Z1381⟩,⟨(R u44 Z2150 44),Z5966,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨Z2886,Z6721,Z2886,Z2886⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3274,Z6876,(R u65 Z126 65)⟩,⟨(R Z930 u84 84),Z4490,Z7757,(R Z930 u84 84)⟩,⟨(R u93 Z1532 93),(R (R Z5256 u62 62) u126 126),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2386 45),Z6196,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨Z343,Z3501,Z7110,Z343⟩,⟨Z1134,(R Z4771 u72 72),Z1134,Z1134⟩,⟨(R u103 (R u99 Z1796 99) 103),Z5544,(R u103 (R u99 Z1796 99) 103),(R u103 (R u99 Z1796 99) 103)⟩,⟨(R u113 Z2557 113),Z6401,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z513,Z3767,Z7350,Z513⟩,⟨Z1236,(R Z4885 u72 72),Z1236,Z1236⟩,⟨Z1976,(R (R Z5745 u62 62) u126 126),Z1976,Z1976⟩,⟨Z2820,Z6558,Z2820,Z2820⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R (R Z4043 u62 62) u72 72) u126 126),Z7585,(R u109 (R u93 Z660 93) 109)⟩,⟨Z1401,Z5064,Z1401,Z1401⟩,⟨Z2189,Z6012,Z2189,Z2189⟩,⟨Z2946,Z6759,Z2946,Z2946⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u124 Z3026 124),Z6803,(R u65 Z19 65)⟩,⟨(R Z771 u80 80),Z4146,Z7646,(R Z771 u80 80)⟩,⟨(R u20 Z1430 20),Z5116,(R u20 Z1430 20),(R u20 Z1430 20)⟩,⟨(R u44 Z2257 44),Z6056,(R u44 Z2257 44),(R u44 Z2257 44)⟩⟩,⟨⟨(R (R Z193 u72 72) u84 84),Z3326,Z6949,(R (R Z193 u72 72) u84 84)⟩,⟨(R u20 Z995 20),Z4653,Z7848,(R u20 Z995 20)⟩,⟨(R u93 Z1593 93),(R (R Z5312 u62 62) u126 126),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R Z2482 u108 108),Z6270,(R Z2482 u108 108),(R Z2482 u108 108)⟩⟩,⟨⟨Z369,Z3575,Z7209,Z369⟩,⟨Z1171,(R Z4812 u72 72),Z1171,Z1171⟩,⟨(R u99 Z1847 99),Z5604,(R u99 Z1847 99),(R u99 Z1847 99)⟩,⟨Z2628,Z6450,Z2628,Z2628⟩⟩,⟨⟨Z551,Z3825,Z7506,Z551⟩,⟨Z1323,Z4927,Z1323,Z1323⟩,⟨Z2048,(R (R Z5800 u62 62) u126 126),Z2048,Z2048⟩,⟨Z2852,Z6664,Z2852,Z2852⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u124 Z3087 124),Z6825,(R u1 Z40 1)⟩,⟨(R u16 Z789 16),(R (R Z4247 u62 62) u126 126),Z7677,(R u16 Z789 16)⟩,⟨(R u29 Z1483 29),Z5147,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2315 109),Z6100,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z268,Z3385,Z6984,Z268⟩,⟨(R u20 Z1014 20),(R Z4734 u72 72),(R u20 Z1014 20),(R u20 Z1014 20)⟩,⟨Z1650,(R (R Z5471 u62 62) u126 126),Z1650,Z1650⟩,⟨(R u113 Z2508 113),Z6355,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z471,Z3637,Z7245,Z471⟩,⟨Z1196,(R (R (R Z4836 u62 62) u72 72) u126 126),Z1196,Z1196⟩,⟨Z1924,(R (R Z5652 u62 62) u126 126),Z1924,Z1924⟩,⟨Z2737,Z6486,Z2737,Z2737⟩⟩,⟨⟨(R u16 Z570 16),Z3861,Z7529,(R u16 Z570 16)⟩,⟨Z1357,Z4984,Z1357,Z1357⟩,⟨Z2073,Z5856,Z2073,Z2073⟩,⟨Z2872,Z6692,Z2872,Z2872⟩⟩⟩,⟨⟨⟨Z88,Z3233,Z6846,Z88⟩,⟨(R u113 (R u65 Z866 65) 113),Z4379,Z7718,(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1499 93),Z5211,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2334 45),Z6156,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨(R Z299 u72 72),Z3458,Z7083,(R Z299 u72 72)⟩,⟨Z1114,(R Z4755 u72 72),Z1114,Z1114⟩,⟨Z1737,(R (R Z5519 u62 62) u126 126),Z1737,Z1737⟩,⟨(R u49 Z2529 49),Z6384,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z500,Z3726,Z7318,Z500⟩,⟨(R u20 Z1212 20),(R Z4858 u72 72),(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨Z1957,Z5697,Z1957,Z1957⟩,⟨(R Z2786 u126 126),Z6529,(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨Z594,(R Z3981 u72 72),Z7568,Z594⟩,⟨Z1385,(R (R Z5027 u62 62) u126 126),Z1385,Z1385⟩,⟨Z2170,Z5980,Z2170,Z2170⟩,⟨Z2891,Z6734,Z2891,Z2891⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z130 65) 99),(R u124 Z3296 124),Z6887,(R u99 (R u65 Z130 65) 99)⟩,⟨Z934,Z4515,Z7762,Z934⟩,⟨(R u29 Z1554 29),Z5263,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2409 109),Z6212,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨(R Z347 u72 72),Z3510,Z7120,(R Z347 u72 72)⟩,⟨Z1138,(R Z4777 u72 72),Z1138,Z1138⟩,⟨(R u99 Z1801 99),Z5555,(R u99 Z1801 99),(R u99 Z1801 99)⟩,⟨(R u49 Z2576 49),Z6407,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z524,Z3794,Z7361,Z524⟩,⟨(R Z1251 u72 72),(R (R (R Z4892 u62 62) u72 72) u126 126),(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R u103 (R u99 Z2009 99) 103),Z5754,(R u103 (R u99 Z2009 99) 103),(R u103 (R u99 Z2009 99) 103)⟩,⟨(R u103 Z2829 103),Z6566,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R u16 Z682 16),Z4066,Z7606,(R u16 Z682 16)⟩,⟨Z1406,(R (R Z5071 u62 62) u126 126),Z1406,Z1406⟩,⟨(R u44 Z2199 44),Z6020,(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨(R Z2970 u60 60),Z6767,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u124 Z3031 124),Z6808,(R u65 Z24 65)⟩,⟨Z776,Z4170,Z7650,Z776⟩,⟨Z1445,(R (R Z5125 u62 62) u126 126),Z1445,Z1445⟩,⟨(R (R u44 Z2266 44) u60 60),Z6070,(R (R u44 Z2266 44) u60 60),(R (R u44 Z2266 44) u60 60)⟩⟩,⟨⟨(R u1 Z207 1),Z3335,Z6955,(R u1 Z207 1)⟩,⟨(R u20 Z999 20),(R (R Z4686 u62 62) u126 126),(R u20 Z999 20),(R u20 Z999 20)⟩,⟨Z1606,Z5427,Z1606,Z1606⟩,⟨(R (R Z2486 u80 80) u108 108),Z6278,(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩⟩,⟨⟨(R u16 Z373 16),Z3593,Z7219,(R u16 Z373 16)⟩,⟨Z1179,(R Z4817 u72 72),Z1179,Z1179⟩,⟨(R u99 Z1854 99),(R (R Z5615 u62 62) u126 126),(R u99 Z1854 99),(R u99 Z1854 99)⟩,⟨(R u124 Z2662 124),Z6462,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z558,Z3830,Z7510,Z558⟩,⟨Z1335,Z4933,Z1335,Z1335⟩,⟨(R Z2052 u39 39),Z5810,(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨Z2857,Z6672,Z2857,Z2857⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u124 Z3096 124),Z6829,(R u1 Z45 1)⟩,⟨(R u16 Z793 16),Z4322,Z7684,(R u16 Z793 16)⟩,⟨(R u93 Z1487 93),Z5160,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2319 109),Z6118,(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨Z281,Z3399,Z6995,Z281⟩,⟨(R u93 Z1070 93),(R Z4739 u72 72),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1656 u80 80),Z5477,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u113 Z2514 113),Z6360,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z482,Z3671,Z7253,Z482⟩,⟨Z1200,(R Z4840 u72 72),Z1200,Z1200⟩,⟨Z1936,Z5658,Z1936,Z1936⟩,⟨(R Z2756 u62 62),Z6494,(R Z2756 u62 62),(R Z2756 u62 62)⟩⟩,⟨⟨(R u44 Z575 44),Z3880,Z7542,(R u44 Z575 44)⟩,⟨Z1363,Z4995,Z1363,Z1363⟩,⟨(R u109 Z2115 109),(R (R Z5868 u62 62) u126 126),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2878,Z6708,Z2878,Z2878⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3258,Z6859,(R u1 Z99 1)⟩,⟨Z883,(R (R Z4415 u62 62) u126 126),Z7726,Z883⟩,⟨(R u29 Z1503 29),Z5230,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2357 109),Z6178,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨(R Z322 u39 39),Z3469,Z7089,(R Z322 u39 39)⟩,⟨Z1119,(R Z4759 u72 72),Z1119,Z1119⟩,⟨Z1755,Z5531,Z1755,Z1755⟩,⟨(R u113 Z2549 113),Z6392,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z504,Z3732,Z7332,Z504⟩,⟨Z1216,(R (R (R Z4866 u62 62) u72 72) u126 126),Z1216,Z1216⟩,⟨Z1967,(R (R Z5707 u62 62) u126 126),Z1967,Z1967⟩,⟨(R Z2808 u39 39),Z6538,(R Z2808 u39 39),(R Z2808 u39 39)⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),(R Z3991 u72 72),Z7575,(R (R Z614 u80 80) u108 108)⟩,⟨Z1390,(R (R Z5045 u62 62) u126 126),Z1390,Z1390⟩,⟨Z2180,Z5988,Z2180,Z2180⟩,⟨(R u49 Z2901 49),Z6743,(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),(R u124 Z3307 124),Z6901,(R u20 Z158 20)⟩,⟨Z979,Z4534,Z7807,Z979⟩,⟨(R u29 Z1564 29),Z5272,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6222,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩⟩,⟨⟨Z357,Z3530,Z7158,Z357⟩,⟨Z1143,(R (R (R Z4782 u62 62) u72 72) u126 126),Z1143,Z1143⟩,⟨Z1818,Z5577,Z1818,Z1818⟩,⟨(R u49 Z2588 49),Z6418,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z536,Z3810,Z7390,Z536⟩,⟨(R u93 Z1281 93),(R Z4897 u72 72),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u103 (R u99 Z2020 99) 103),Z5768,(R u103 (R u99 Z2020 99) 103),(R u103 (R u99 Z2020 99) 103)⟩,⟨Z2835,Z6610,Z2835,Z2835⟩⟩,⟨⟨Z714,Z4083,Z7625,Z714⟩,⟨Z1410,Z5090,Z1410,Z1410⟩,⟨(R u99 Z2232 99),Z6028,(R u99 Z2232 99),(R u99 Z2232 99)⟩,⟨(R u124 Z2986 124),Z6773,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3011,Z6794,(R u1 Z5 1)⟩,⟨(R Z720 u80 80),(R (R Z4114 u62 62) u126 126),Z7637,(R Z720 u80 80)⟩,⟨(R u20 Z1415 20),Z5098,(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨(R u44 Z2244 44),Z6045,(R u44 Z2244 44),(R u44 Z2244 44)⟩⟩,⟨⟨Z176,Z3317,Z6909,Z176⟩,⟨(R Z986 u84 84),Z4554,Z7833,(R Z986 u84 84)⟩,⟨(R u93 Z1580 93),Z5293,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2424 109),Z6242,(R u109 Z2424 109),(R u109 Z2424 109)⟩⟩,⟨⟨(R u16 Z362 16),Z3539,Z7183,(R u16 Z362 16)⟩,⟨Z1148,(R Z4803 u72 72),Z1148,Z1148⟩,⟨(R u44 Z1833 44),Z5587,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R u113 Z2605 113),Z6432,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z543,Z3817,Z7495,Z543⟩,⟨Z1304,Z4908,Z1304,Z1304⟩,⟨Z2041,(R (R Z5777 u62 62) u126 126),Z2041,Z2041⟩,⟨Z2844,Z6624,Z2844,Z2844⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3044,Z6815,(R u65 Z31 65)⟩,⟨(R u16 Z782 16),Z4198,Z7664,(R u16 Z782 16)⟩,⟨(R u124 Z1455 124),Z5137,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u45 Z2300 45),Z6084,(R u45 Z2300 45),(R u45 Z2300 45)⟩⟩,⟨⟨(R u65 Z233 65),Z3355,Z6971,(R u65 Z233 65)⟩,⟨(R u20 Z1004 20),Z4706,(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨Z1628,(R (R Z5441 u62 62) u126 126),Z1628,Z1628⟩,⟨(R u49 Z2495 49),Z6292,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R u65 Z440 65),Z3614,Z7232,(R u65 Z440 65)⟩,⟨Z1186,(R Z4825 u72 72),Z1186,Z1186⟩,⟨(R Z1870 u108 108),(R (R Z5636 u62 62) u126 126),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2681,Z6474,Z2681,Z2681⟩⟩,⟨⟨Z563,Z3849,Z7517,Z563⟩,⟨Z1348,Z4968,Z1348,Z1348⟩,⟨(R u103 Z2059 103),(R (R Z5841 u62 62) u126 126),(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨Z2864,Z6681,Z2864,Z2864⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u124 (R Z3104 u108 108) 124),Z6836,(R u65 Z66 65)⟩,⟨(R u16 Z799 16),Z4350,Z7692,(R u16 Z799 16)⟩,⟨(R u93 Z1492 93),(R (R Z5181 u62 62) u126 126),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2324 109),Z6130,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z292,Z3422,Z7022,Z292⟩,⟨Z1091,(R Z4746 u72 72),Z1091,Z1091⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5499,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2522,Z6371,Z2522,Z2522⟩⟩,⟨⟨Z489,Z3691,Z7307,Z489⟩,⟨Z1205,(R Z4849 u72 72),Z1205,Z1205⟩,⟨Z1946,(R (R Z5670 u62 62) u126 126),Z1946,Z1946⟩,⟨Z2772,Z6512,Z2772,Z2772⟩⟩,⟨⟨(R u44 Z580 44),Z3885,Z7553,(R u44 Z580 44)⟩,⟨Z1375,Z5007,Z1375,Z1375⟩,⟨Z2136,Z5960,Z2136,Z2136⟩,⟨Z2883,Z6717,Z2883,Z2883⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3264,Z6872,(R u65 Z117 65)⟩,⟨Z926,(R (R Z4462 u62 62) u126 126),Z7745,Z926⟩,⟨(R u93 Z1528 93),(R (R Z5245 u62 62) u126 126),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R Z2381 u126 126),Z6190,(R Z2381 u126 126),(R Z2381 u126 126)⟩⟩,⟨⟨Z340,Z3496,Z7101,Z340⟩,⟨Z1131,(R Z4767 u72 72),Z1131,Z1131⟩,⟨(R Z1761 u97 97),Z5538,(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨(R u113 Z2554 113),Z6397,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z510,Z3756,Z7342,Z510⟩,⟨Z1221,(R Z4872 u72 72),Z1221,Z1221⟩,⟨Z1973,(R (R Z5736 u62 62) u126 126),Z1973,Z1973⟩,⟨(R u103 Z2816 103),Z6552,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4013 u72 72),Z7582,(R u45 (R u29 Z628 29) 45)⟩,⟨Z1395,(R (R Z5056 u62 62) u126 126),Z1395,Z1395⟩,⟨(R Z2186 u108 108),Z6006,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u113 Z2934 113),Z6753,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z3022 u60 60),Z6800,(R u1 Z15 1)⟩,⟨(R u16 Z729 16),Z4130,Z7641,(R u16 Z729 16)⟩,⟨(R u20 Z1421 20),Z5106,(R u20 Z1421 20),(R u20 Z1421 20)⟩,⟨(R u44 Z2251 44),Z6050,(R u44 Z2251 44),(R u44 Z2251 44)⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),Z3321,Z6946,(R (R Z190 u72 72) u84 84)⟩,⟨(R u20 Z992 20),Z4593,Z7842,(R u20 Z992 20)⟩,⟨(R u93 Z1590 93),(R (R Z5305 u62 62) u126 126),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u44 (R u16 Z2454 16) 44),Z6256,(R u44 (R u16 Z2454 16) 44),(R u44 (R u16 Z2454 16) 44)⟩⟩,⟨⟨Z366,Z3566,Z7204,Z366⟩,⟨Z1167,(R Z4808 u72 72),Z1167,Z1167⟩,⟨Z1837,Z5601,Z1837,Z1837⟩,⟨(R u113 (R u99 Z2615 99) 113),Z6440,(R u113 (R u99 Z2615 99) 113),(R u113 (R u99 Z2615 99) 113)⟩⟩,⟨⟨Z547,Z3822,Z7501,Z547⟩,⟨Z1315,(R (R Z4919 u62 62) u126 126),Z1315,Z1315⟩,⟨Z2045,(R (R Z5788 u62 62) u126 126),Z2045,Z2045⟩,⟨Z2848,Z6658,Z2848,Z2848⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u124 Z3082 124),Z6821,(R u1 Z37 1)⟩,⟨(R u16 Z786 16),Z4229,Z7674,(R u16 Z786 16)⟩,⟨(R u29 Z1473 29),Z5143,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2312 45),Z6092,(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨Z262,Z3375,Z6977,Z262⟩,⟨(R u20 Z1008 20),(R (R Z4730 u62 62) u126 126),(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨Z1643,(R (R Z5462 u62 62) u126 126),Z1643,Z1643⟩,⟨(R u49 Z2505 49),Z6352,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z455,Z3632,Z7240,Z455⟩,⟨Z1192,(R Z4831 u72 72),Z1192,Z1192⟩,⟨(R u109 Z1906 109),(R (R Z5645 u62 62) u126 126),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2720 113),Z6480,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z567,Z3855,Z7525,Z567⟩,⟨Z1354,Z4979,Z1354,Z1354⟩,⟨Z2067,(R (R Z5852 u62 62) u126 126),Z2067,Z2067⟩,⟨Z2868,Z6686,Z2868,Z2868⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u109 (R u93 Z3151 93) 109),Z6842,(R u65 Z70 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4366,Z7707,(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1496 93),(R (R Z5188 u62 62) u126 126),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨Z2329,Z6150,Z2329,Z2329⟩⟩,⟨⟨(R Z296 u72 72),Z3451,Z7039,(R Z296 u72 72)⟩,⟨Z1108,(R Z4751 u72 72),Z1108,Z1108⟩,⟨Z1734,(R (R Z5508 u62 62) u126 126),Z1734,Z1734⟩,⟨(R u49 Z2526 49),Z6379,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z497,Z3718,Z7312,Z497⟩,⟨Z1209,(R Z4854 u72 72),Z1209,Z1209⟩,⟨Z1951,(R (R Z5691 u62 62) u126 126),Z1951,Z1951⟩,⟨(R Z2782 u126 126),Z6520,(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨(R u44 (R u16 Z584 16) 44),(R Z3974 u72 72),Z7560,(R u44 (R u16 Z584 16) 44)⟩,⟨Z1382,Z5014,Z1382,Z1382⟩,⟨(R u44 Z2151 44),Z5974,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z2888,Z6723,Z2888,Z2888⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z127 65) 99),Z3284,Z6877,(R u99 (R u65 Z127 65) 99)⟩,⟨(R Z931 u84 84),Z4494,Z7758,(R Z931 u84 84)⟩,⟨(R u93 Z1534 93),Z5257,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 Z2394 45),Z6202,(R u45 Z2394 45),(R u45 Z2394 45)⟩⟩,⟨⟨(R u103 Z344 103),Z3503,Z7112,(R u103 Z344 103)⟩,⟨Z1135,(R Z4772 u72 72),Z1135,Z1135⟩,⟨(R u103 (R u99 Z1797 99) 103),Z5546,(R u103 (R u99 Z1797 99) 103),(R u103 (R u99 Z1797 99) 103)⟩,⟨(R u113 Z2558 113),Z6402,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z518,Z3769,Z7352,Z518⟩,⟨Z1242,(R (R (R Z4887 u62 62) u72 72) u126 126),Z1242,Z1242⟩,⟨(R u103 (R u99 Z2004 99) 103),Z5746,(R u103 (R u99 Z2004 99) 103),(R u103 (R u99 Z2004 99) 103)⟩,⟨(R u103 Z2821 103),Z6560,(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4050,Z7587,(R u109 (R u93 Z663 93) 109)⟩,⟨Z1402,Z5066,Z1402,Z1402⟩,⟨(R u44 Z2192 44),Z6014,(R u44 Z2192 44),(R u44 Z2192 44)⟩,⟨(R (R Z2967 u60 60) u62 62),Z6762,(R (R Z2967 u60 60) u62 62),(R (R Z2967 u60 60) u62 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u124 Z3028 124),Z6805,(R u65 Z20 65)⟩,⟨(R Z772 u80 80),Z4147,Z7647,(R Z772 u80 80)⟩,⟨Z1440,Z5118,Z1440,Z1440⟩,⟨(R u44 Z2260 44),Z6058,(R u44 Z2260 44),(R u44 Z2260 44)⟩⟩,⟨⟨Z194,Z3327,Z6951,Z194⟩,⟨(R u20 Z996 20),(R (R Z4666 u62 62) u126 126),(R u20 Z996 20),(R u20 Z996 20)⟩,⟨(R u93 Z1594 93),Z5420,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R (R Z2483 u80 80) u108 108),Z6272,(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩⟩,⟨⟨(R u16 Z370 16),Z3577,Z7211,(R u16 Z370 16)⟩,⟨Z1172,(R Z4813 u72 72),Z1172,Z1172⟩,⟨(R u99 Z1848 99),(R (R Z5606 u62 62) u126 126),(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨(R u20 Z2647 20),Z6452,(R u20 Z2647 20),(R u20 Z2647 20)⟩⟩,⟨⟨Z555,Z3826,Z7507,Z555⟩,⟨Z1327,Z4928,Z1327,Z1327⟩,⟨Z2049,(R (R Z5805 u62 62) u126 126),Z2049,Z2049⟩,⟨Z2853,Z6666,Z2853,Z2853⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u124 Z3089 124),Z6826,(R u1 Z42 1)⟩,⟨(R u16 Z790 16),Z4251,Z7678,(R u16 Z790 16)⟩,⟨(R u93 Z1484 93),Z5152,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2316 109),Z6102,(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨Z269,Z3386,Z6987,Z269⟩,⟨(R u20 Z1015 20),(R Z4736 u72 72),(R u20 Z1015 20),(R u20 Z1015 20)⟩,⟨(R Z1653 u80 80),Z5474,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u113 Z2510 113),Z6356,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z478,Z3639,Z7247,Z478⟩,⟨Z1197,(R Z4837 u72 72),Z1197,Z1197⟩,⟨Z1925,Z5653,Z1925,Z1925⟩,⟨Z2746,Z6488,Z2746,Z2746⟩⟩,⟨⟨(R u44 (R u16 Z572 16) 44),Z3866,Z7530,(R u44 (R u16 Z572 16) 44)⟩,⟨Z1358,Z4986,Z1358,Z1358⟩,⟨(R Z2082 u72 72),(R (R Z5858 u62 62) u126 126),(R Z2082 u72 72),(R Z2082 u72 72)⟩,⟨Z2873,Z6694,Z2873,Z2873⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3234,Z6847,(R u1 Z89 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4402,Z7722,(R u113 (R u65 Z872 65) 113)⟩,⟨Z1500,Z5217,Z1500,Z1500⟩,⟨(R u45 Z2336 45),Z6158,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨Z300,Z3462,Z7084,Z300⟩,⟨Z1116,(R Z4756 u72 72),Z1116,Z1116⟩,⟨Z1749,Z5521,Z1749,Z1749⟩,⟨(R u49 Z2530 49),Z6386,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z501,Z3727,Z7319,Z501⟩,⟨(R u20 Z1213 20),(R Z4859 u72 72),(R u20 Z1213 20),(R u20 Z1213 20)⟩,⟨Z1962,(R (R Z5700 u62 62) u126 126),Z1962,Z1962⟩,⟨Z2787,Z6530,Z2787,Z2787⟩⟩,⟨⟨Z599,(R Z3982 u72 72),Z7570,Z599⟩,⟨Z1386,Z5037,Z1386,Z1386⟩,⟨Z2171,Z5982,Z2171,Z2171⟩,⟨Z2892,Z6735,Z2892,Z2892⟩⟩⟩,⟨⟨⟨Z141,(R u124 Z3297 124),Z6889,Z141⟩,⟨Z936,Z4518,Z7768,Z936⟩,⟨(R u29 Z1555 29),Z5264,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6214,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩⟩,⟨⟨Z354,Z3512,Z7122,Z354⟩,⟨Z1140,(R Z4778 u72 72),Z1140,Z1140⟩,⟨(R u103 (R u99 Z1808 99) 103),Z5567,(R u103 (R u99 Z1808 99) 103),(R u103 (R u99 Z1808 99) 103)⟩,⟨(R u49 Z2577 49),Z6408,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z531,Z3795,Z7376,Z531⟩,⟨(R (R Z1252 u72 72) u84 84),(R Z4893 u72 72),(R (R Z1252 u72 72) u84 84),(R (R Z1252 u72 72) u84 84)⟩,⟨(R u103 (R u99 Z2010 99) 103),Z5756,(R u103 (R u99 Z2010 99) 103),(R u103 (R u99 Z2010 99) 103)⟩,⟨(R u103 Z2830 103),Z6568,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R u16 Z683 16),Z4074,Z7618,(R u16 Z683 16)⟩,⟨Z1407,Z5072,Z1407,Z1407⟩,⟨(R Z2215 u35 35),Z6022,(R Z2215 u35 35),(R Z2215 u35 35)⟩,⟨(R (R Z2972 u60 60) u62 62),Z6768,(R (R Z2972 u60 60) u62 62),(R (R Z2972 u60 60) u62 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u124 Z3032 124),Z6810,(R u65 Z25 65)⟩,⟨(R u16 Z778 16),(R (R Z4182 u62 62) u126 126),Z7651,(R u16 Z778 16)⟩,⟨(R u124 Z1446 124),Z5129,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R (R u44 Z2267 44) u60 60),Z6072,(R (R u44 Z2267 44) u60 60),(R (R u44 Z2267 44) u60 60)⟩⟩,⟨⟨(R u65 Z221 65),Z3339,Z6959,(R u65 Z221 65)⟩,⟨(R u20 Z1000 20),(R (R Z4687 u62 62) u126 126),(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨(R u16 Z1623 16),Z5434,(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R (R Z2487 u80 80) u108 108),Z6282,(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩⟩,⟨⟨Z376,Z3594,Z7221,Z376⟩,⟨Z1180,(R Z4819 u72 72),Z1180,Z1180⟩,⟨Z1856,Z5618,Z1856,Z1856⟩,⟨(R u124 Z2665 124),Z6464,(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨Z559,Z3842,Z7511,Z559⟩,⟨Z1341,(R (R Z4935 u62 62) u126 126),Z1341,Z1341⟩,⟨(R Z2053 u39 39),(R (R Z5812 u62 62) u126 126),(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨Z2859,Z6674,Z2859,Z2859⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u124 (R Z3099 u108 108) 124),Z6831,(R u65 Z62 65)⟩,⟨(R u16 Z794 16),Z4326,Z7686,(R u16 Z794 16)⟩,⟨(R u93 Z1488 93),(R (R Z5163 u62 62) u126 126),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2320 109),Z6120,(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨Z282,Z3412,Z6996,Z282⟩,⟨(R u93 Z1076 93),(R Z4740 u72 72),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1657 u80 80),(R (R Z5479 u62 62) u126 126),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u113 Z2515 113),Z6362,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z483,Z3672,Z7270,Z483⟩,⟨Z1201,(R Z4844 u72 72),Z1201,Z1201⟩,⟨Z1937,(R (R Z5661 u62 62) u126 126),Z1937,Z1937⟩,⟨Z2757,Z6496,Z2757,Z2757⟩⟩,⟨⟨(R u16 Z576 16),Z3881,Z7543,(R u16 Z576 16)⟩,⟨Z1368,Z4996,Z1368,Z1368⟩,⟨(R u109 Z2116 109),(R (R Z5871 u62 62) u126 126),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2879,Z6712,Z2879,Z2879⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3259,Z6861,(R u1 Z100 1)⟩,⟨(R u20 Z894 20),Z4422,Z7729,(R u20 Z894 20)⟩,⟨(R u29 Z1505 29),(R (R Z5233 u62 62) u126 126),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2359 109),Z6180,(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨(R Z323 u39 39),Z3472,Z7090,(R Z323 u39 39)⟩,⟨Z1121,(R Z4761 u72 72),Z1121,Z1121⟩,⟨Z1756,Z5532,Z1756,Z1756⟩,⟨(R u113 Z2550 113),Z6393,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z506,Z3733,Z7333,Z506⟩,⟨Z1217,(R Z4867 u72 72),Z1217,Z1217⟩,⟨Z1969,(R (R Z5715 u62 62) u126 126),Z1969,Z1969⟩,⟨Z2809,Z6540,Z2809,Z2809⟩⟩,⟨⟨(R Z615 u108 108),(R Z3994 u72 72),Z7576,(R Z615 u108 108)⟩,⟨Z1391,Z5047,Z1391,Z1391⟩,⟨Z2182,Z5990,Z2182,Z2182⟩,⟨(R u113 Z2921 113),Z6748,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩,⟨⟨⟨Z159,(R u124 Z3308 124),Z6903,Z159⟩,⟨Z980,Z4539,Z7808,Z980⟩,⟨(R u29 Z1565 29),(R (R Z5275 u62 62) u126 126),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2420 109),Z6224,(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨(R u16 Z358 16),Z3531,Z7165,(R u16 Z358 16)⟩,⟨Z1144,(R Z4783 u72 72),Z1144,Z1144⟩,⟨(R u44 Z1829 44),(R (R Z5579 u62 62) u126 126),(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R u49 Z2590 49),Z6420,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z537,Z3811,Z7489,Z537⟩,⟨(R u93 Z1286 93),(R (R (R Z4899 u62 62) u72 72) u126 126),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u103 (R u99 Z2021 99) 103),Z5769,(R u103 (R u99 Z2021 99) 103),(R u103 (R u99 Z2021 99) 103)⟩,⟨Z2840,Z6612,Z2840,Z2840⟩⟩,⟨⟨Z715,Z4094,Z7629,Z715⟩,⟨Z1411,Z5091,Z1411,Z1411⟩,⟨(R u99 Z2233 99),Z6030,(R u99 Z2233 99),(R u99 Z2233 99)⟩,⟨(R u124 Z2987 124),Z6774,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3018,Z6795,(R u1 Z9 1)⟩,⟨(R Z721 u80 80),(R (R Z4115 u62 62) u126 126),Z7638,(R Z721 u80 80)⟩,⟨Z1416,(R (R Z5100 u62 62) u126 126),Z1416,Z1416⟩,⟨(R u44 Z2246 44),Z6046,(R u44 Z2246 44),(R u44 Z2246 44)⟩⟩,⟨⟨Z182,Z3318,Z6911,Z182⟩,⟨Z988,(R (R Z4582 u62 62) u126 126),Z7834,Z988⟩,⟨(R u93 Z1581 93),(R (R Z5296 u62 62) u126 126),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2435,Z6246,Z2435,Z2435⟩⟩,⟨⟨Z363,Z3540,Z7187,Z363⟩,⟨Z1154,(R Z4804 u72 72),Z1154,Z1154⟩,⟨Z1834,Z5591,Z1834,Z1834⟩,⟨(R u113 Z2612 113),Z6434,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z544,Z3818,Z7496,Z544⟩,⟨Z1307,Z4910,Z1307,Z1307⟩,⟨Z2042,(R (R Z5781 u62 62) u126 126),Z2042,Z2042⟩,⟨Z2845,Z6628,Z2845,Z2845⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),Z3051,Z6817,(R (R u65 Z34 65) u97 97)⟩,⟨(R u16 Z783 16),Z4210,Z7665,(R u16 Z783 16)⟩,⟨(R u124 Z1458 124),Z5138,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u45 Z2303 45),Z6086,(R u45 Z2303 45),(R u45 Z2303 45)⟩⟩,⟨⟨Z244,Z3359,Z6972,Z244⟩,⟨(R u20 Z1005 20),(R (R Z4714 u62 62) u126 126),(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨Z1637,(R (R Z5452 u62 62) u126 126),Z1637,Z1637⟩,⟨(R u49 Z2496 49),Z6349,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R u65 Z441 65),Z3617,Z7233,(R u65 Z441 65)⟩,⟨Z1187,(R Z4826 u72 72),Z1187,Z1187⟩,⟨(R Z1894 u39 39),Z5637,(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨(R u49 Z2682 49),Z6475,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z564,Z3850,Z7519,Z564⟩,⟨Z1349,Z4974,Z1349,Z1349⟩,⟨(R u103 Z2061 103),(R (R Z5845 u62 62) u126 126),(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨Z2865,Z6682,Z2865,Z2865⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u45 (R u29 Z3121 29) 45),Z6837,(R u65 Z67 65)⟩,⟨(R u16 Z800 16),Z4354,Z7694,(R u16 Z800 16)⟩,⟨(R u93 Z1493 93),Z5183,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2325 109),Z6132,(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨Z293,Z3424,Z7026,Z293⟩,⟨Z1095,(R Z4747 u72 72),Z1095,Z1095⟩,⟨Z1712,(R (R Z5501 u62 62) u126 126),Z1712,Z1712⟩,⟨(R u49 Z2523 49),Z6372,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z491,Z3692,Z7308,Z491⟩,⟨(R u20 Z1206 20),(R Z4850 u72 72),(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨Z1947,Z5675,Z1947,Z1947⟩,⟨Z2773,Z6514,Z2773,Z2773⟩⟩,⟨⟨(R u44 Z581 44),Z3886,Z7555,(R u44 Z581 44)⟩,⟨Z1377,Z5008,Z1377,Z1377⟩,⟨(R u44 Z2138 44),Z5962,(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨Z2884,Z6719,Z2884,Z2884⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z118 65) 99),Z3272,Z6873,(R u99 (R u65 Z118 65) 99)⟩,⟨Z927,Z4470,Z7747,Z927⟩,⟨(R u93 Z1529 93),Z5247,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 Z2383 45),Z6192,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨(R u103 Z341 103),Z3498,Z7103,(R u103 Z341 103)⟩,⟨Z1132,(R Z4769 u72 72),Z1132,Z1132⟩,⟨(R Z1762 u97 97),(R (R Z5540 u62 62) u126 126),(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨(R u113 Z2555 113),Z6398,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z511,Z3763,Z7343,Z511⟩,⟨Z1229,(R (R (R Z4874 u62 62) u72 72) u126 126),Z1229,Z1229⟩,⟨Z1974,(R (R Z5741 u62 62) u126 126),Z1974,Z1974⟩,⟨Z2817,Z6554,Z2817,Z2817⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4030 u72 72),Z7583,(R u45 (R u29 Z634 29) 45)⟩,⟨Z1396,Z5058,Z1396,Z1396⟩,⟨Z2187,Z6008,Z2187,Z2187⟩,⟨(R u113 Z2939 113),Z6756,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z3023 u60 60),Z6801,(R u1 Z16 1)⟩,⟨Z741,Z4134,Z7642,Z741⟩,⟨(R u20 Z1424 20),Z5110,(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨(R u44 Z2253 44),Z6052,(R u44 Z2253 44),(R u44 Z2253 44)⟩⟩,⟨⟨(R Z191 u84 84),Z3323,Z6947,(R Z191 u84 84)⟩,⟨(R u20 Z993 20),(R (R Z4615 u62 62) u126 126),Z7844,(R u20 Z993 20)⟩,⟨(R u93 Z1591 93),Z5306,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2469,Z6262,Z2469,Z2469⟩⟩,⟨⟨(R u16 Z367 16),Z3572,Z7205,(R u16 Z367 16)⟩,⟨Z1169,(R Z4809 u72 72),Z1169,Z1169⟩,⟨(R u44 Z1838 44),Z5602,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R u113 Z2616 113),Z6446,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z548,Z3823,Z7502,Z548⟩,⟨Z1321,Z4922,Z1321,Z1321⟩,⟨Z2046,Z5797,Z2046,Z2046⟩,⟨Z2850,Z6660,Z2850,Z2850⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u124 Z3083 124),Z6823,(R u1 Z38 1)⟩,⟨(R u16 Z787 16),Z4234,Z7675,(R u16 Z787 16)⟩,⟨(R u29 Z1474 29),Z5144,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2313 109),Z6094,(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨Z263,Z3380,Z6979,Z263⟩,⟨(R u20 Z1009 20),(R (R Z4731 u62 62) u126 126),(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨Z1645,Z5464,Z1645,Z1645⟩,⟨(R u113 Z2506 113),Z6353,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z459,Z3633,Z7242,Z459⟩,⟨Z1193,(R Z4833 u72 72),Z1193,Z1193⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5646,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2731,Z6482,Z2731,Z2731⟩⟩,⟨⟨Z568,Z3856,Z7526,Z568⟩,⟨Z1355,Z4980,Z1355,Z1355⟩,⟨Z2068,Z5853,Z2068,Z2068⟩,⟨Z2869,Z6688,Z2869,Z2869⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3211,Z6843,(R u65 Z71 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4374,Z7709,(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1497 93),(R (R Z5192 u62 62) u126 126),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2331 45),Z6152,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨(R Z297 u72 72),Z3452,Z7054,(R Z297 u72 72)⟩,⟨Z1109,(R Z4753 u72 72),Z1109,Z1109⟩,⟨Z1735,Z5514,Z1735,Z1735⟩,⟨(R u49 Z2527 49),Z6380,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z498,Z3719,Z7314,Z498⟩,⟨Z1210,(R Z4855 u72 72),Z1210,Z1210⟩,⟨Z1954,Z5694,Z1954,Z1954⟩,⟨(R Z2784 u126 126),Z6522,(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨(R u44 Z585 44),(R Z3975 u72 72),Z7565,(R u44 Z585 44)⟩,⟨Z1383,Z5016,Z1383,Z1383⟩,⟨(R u44 Z2152 44),Z5976,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨Z2889,Z6726,Z2889,Z2889⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z3290 u60 60) u62 62),Z6882,(R u65 Z128 65)⟩,⟨(R Z932 u84 84),(R (R Z4506 u62 62) u126 126),Z7759,(R Z932 u84 84)⟩,⟨(R Z1552 u126 126),Z5259,(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R u45 Z2395 45),Z6204,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨(R u103 Z345 103),Z3505,Z7113,(R u103 Z345 103)⟩,⟨Z1136,(R Z4773 u72 72),Z1136,Z1136⟩,⟨(R u103 (R u99 Z1798 99) 103),Z5550,(R u103 (R u99 Z1798 99) 103),(R u103 (R u99 Z1798 99) 103)⟩,⟨Z2574,Z6404,Z2574,Z2574⟩⟩,⟨⟨Z519,Z3771,Z7356,Z519⟩,⟨(R (R Z1248 u72 72) u84 84),(R Z4889 u72 72),(R (R Z1248 u72 72) u84 84),(R (R Z1248 u72 72) u84 84)⟩,⟨(R u103 Z2006 103),(R (R Z5748 u62 62) u126 126),(R u103 Z2006 103),(R u103 Z2006 103)⟩,⟨(R u103 Z2823 103),Z6562,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4051,Z7589,(R u109 (R u93 Z664 93) 109)⟩,⟨Z1403,Z5068,Z1403,Z1403⟩,⟨(R u44 Z2193 44),Z6016,(R u44 Z2193 44),(R u44 Z2193 44)⟩,⟨(R (R Z2968 u60 60) u62 62),Z6763,(R (R Z2968 u60 60) u62 62),(R (R Z2968 u60 60) u62 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u124 Z3029 124),Z6806,(R u65 Z21 65)⟩,⟨(R Z773 u80 80),Z4162,Z7648,(R Z773 u80 80)⟩,⟨Z1442,Z5120,Z1442,Z1442⟩,⟨(R (R u44 Z2263 44) u60 60),Z6062,(R (R u44 Z2263 44) u60 60),(R (R u44 Z2263 44) u60 60)⟩⟩,⟨⟨(R u1 Z195 1),Z3328,Z6953,(R u1 Z195 1)⟩,⟨(R u20 Z997 20),(R (R Z4667 u62 62) u126 126),(R u20 Z997 20),(R u20 Z997 20)⟩,⟨(R u93 Z1595 93),Z5422,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R (R Z2484 u80 80) u108 108),Z6274,(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩⟩,⟨⟨(R u16 Z371 16),Z3589,Z7215,(R u16 Z371 16)⟩,⟨Z1173,(R Z4814 u72 72),Z1173,Z1173⟩,⟨(R u99 Z1850 99),Z5607,(R u99 Z1850 99),(R u99 Z1850 99)⟩,⟨(R Z2649 u60 60),Z6454,(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨Z556,Z3827,Z7508,Z556⟩,⟨Z1328,Z4931,Z1328,Z1328⟩,⟨Z2050,Z5807,Z2050,Z2050⟩,⟨Z2854,Z6668,Z2854,Z2854⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u124 Z3091 124),Z6827,(R u1 Z43 1)⟩,⟨(R u16 Z791 16),Z4314,Z7679,(R u16 Z791 16)⟩,⟨(R u93 Z1485 93),(R (R Z5155 u62 62) u126 126),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2317 109),Z6114,(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z270,Z3390,Z6989,Z270⟩,⟨Z1042,(R Z4737 u72 72),Z1042,Z1042⟩,⟨Z1654,Z5475,Z1654,Z1654⟩,⟨(R u113 Z2511 113),Z6358,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z480,Z3641,Z7249,Z480⟩,⟨Z1198,(R Z4838 u72 72),Z1198,Z1198⟩,⟨Z1934,Z5654,Z1934,Z1934⟩,⟨Z2750,Z6490,Z2750,Z2750⟩⟩,⟨⟨Z573,Z3868,Z7540,Z573⟩,⟨Z1359,(R (R Z4989 u62 62) u126 126),Z1359,Z1359⟩,⟨(R u45 Z2084 45),(R (R Z5862 u62 62) u126 126),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2875,Z6696,Z2875,Z2875⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3235,Z6857,(R u1 Z90 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4406,Z7724,(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1501 29),Z5218,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2338 45),Z6160,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z308,Z3464,Z7085,Z308⟩,⟨Z1117,(R Z4757 u72 72),Z1117,Z1117⟩,⟨Z1752,Z5526,Z1752,Z1752⟩,⟨(R u49 Z2531 49),Z6387,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z502,Z3729,Z7320,Z502⟩,⟨(R u20 Z1214 20),(R Z4863 u72 72),(R u20 Z1214 20),(R u20 Z1214 20)⟩,⟨Z1963,Z5701,Z1963,Z1963⟩,⟨Z2789,Z6531,Z2789,Z2789⟩⟩,⟨⟨Z605,(R Z3983 u72 72),Z7572,Z605⟩,⟨Z1388,(R (R Z5040 u62 62) u126 126),Z1388,Z1388⟩,⟨Z2172,Z5984,Z2172,Z2172⟩,⟨Z2893,Z6736,Z2893,Z2893⟩⟩⟩,⟨⟨⟨(R u20 Z151 20),Z3299,Z6893,(R u20 Z151 20)⟩,⟨(R u20 Z941 20),Z4519,Z7803,(R u20 Z941 20)⟩,⟨(R u29 Z1556 29),(R (R Z5266 u62 62) u126 126),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2411 109),Z6216,(R u109 Z2411 109),(R u109 Z2411 109)⟩⟩,⟨⟨(R u16 Z355 16),Z3527,Z7127,(R u16 Z355 16)⟩,⟨Z1141,(R Z4779 u72 72),Z1141,Z1141⟩,⟨(R u103 (R u99 Z1809 99) 103),(R (R Z5570 u62 62) u126 126),(R u103 (R u99 Z1809 99) 103),(R u103 (R u99 Z1809 99) 103)⟩,⟨(R u49 Z2579 49),Z6410,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z533,Z3797,Z7383,Z533⟩,⟨(R (R Z1253 u72 72) u84 84),(R Z4894 u72 72),(R (R Z1253 u72 72) u84 84),(R (R Z1253 u72 72) u84 84)⟩,⟨(R u103 Z2013 103),Z5757,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u103 Z2832 103),Z6606,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R u16 Z684 16),Z4078,Z7621,(R u16 Z684 16)⟩,⟨Z1408,Z5088,Z1408,Z1408⟩,⟨(R u99 Z2229 99),Z6024,(R u99 Z2229 99),(R u99 Z2229 99)⟩,⟨(R u124 Z2975 124),Z6769,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u124 Z3033 124),Z6812,(R u65 Z26 65)⟩,⟨(R u16 Z779 16),(R (R Z4183 u62 62) u126 126),Z7661,(R u16 Z779 16)⟩,⟨(R u124 Z1449 124),Z5131,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R (R u44 Z2268 44) u60 60),Z6078,(R (R u44 Z2268 44) u60 60),(R (R u44 Z2268 44) u60 60)⟩⟩,⟨⟨(R u65 Z226 65),Z3351,Z6960,(R u65 Z226 65)⟩,⟨(R u20 Z1001 20),Z4689,(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨Z1624,Z5436,Z1624,Z1624⟩,⟨(R u49 Z2490 49),Z6284,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z406,Z3595,Z7227,Z406⟩,⟨Z1181,(R Z4821 u72 72),Z1181,Z1181⟩,⟨Z1857,Z5620,Z1857,Z1857⟩,⟨(R u124 Z2668 124),Z6470,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z560,Z3843,Z7512,Z560⟩,⟨Z1342,Z4960,Z1342,Z1342⟩,⟨(R Z2055 u39 39),(R (R Z5816 u62 62) u126 126),(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨Z2860,Z6676,Z2860,Z2860⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u124 (R Z3101 u108 108) 124),Z6833,(R u65 Z63 65)⟩,⟨(R u16 Z795 16),Z4334,Z7687,(R u16 Z795 16)⟩,⟨(R u93 Z1489 93),Z5173,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2321 109),Z6122,(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨Z283,Z3413,Z7010,Z283⟩,⟨(R u93 Z1077 93),(R Z4741 u72 72),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1658 u80 80),Z5488,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u113 Z2517 113),Z6364,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z485,Z3679,Z7278,Z485⟩,⟨(R u20 Z1202 20),(R Z4845 u72 72),(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨Z1940,Z5662,Z1940,Z1940⟩,⟨(R Z2759 u62 62),Z6502,(R Z2759 u62 62),(R Z2759 u62 62)⟩⟩,⟨⟨(R u16 Z577 16),Z3882,Z7544,(R u16 Z577 16)⟩,⟨Z1369,Z4997,Z1369,Z1369⟩,⟨(R u109 Z2121 109),Z5954,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2880,Z6713,Z2880,Z2880⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3260,Z6862,(R u1 Z102 1)⟩,⟨(R u20 Z895 20),Z4426,Z7731,(R u20 Z895 20)⟩,⟨(R u29 Z1506 29),Z5236,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2360 109),Z6182,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨(R Z324 u39 39),Z3475,Z7091,(R Z324 u39 39)⟩,⟨Z1122,(R Z4763 u72 72),Z1122,Z1122⟩,⟨Z1757,Z5533,Z1757,Z1757⟩,⟨(R u113 Z2551 113),Z6394,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z507,Z3735,Z7335,Z507⟩,⟨(R u20 Z1218 20),(R Z4869 u72 72),(R u20 Z1218 20),(R u20 Z1218 20)⟩,⟨Z1970,Z5718,Z1970,Z1970⟩,⟨(R Z2810 u39 39),Z6546,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),(R Z3998 u72 72),Z7577,(R (R Z616 u80 80) u108 108)⟩,⟨Z1392,(R (R Z5049 u62 62) u126 126),Z1392,Z1392⟩,⟨(R Z2183 u108 108),Z5992,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u113 Z2927 113),Z6750,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),(R u124 Z3309 124),Z6905,(R u20 Z160 20)⟩,⟨(R Z983 u84 84),(R (R Z4546 u62 62) u126 126),Z7810,(R Z983 u84 84)⟩,⟨(R u29 Z1566 29),Z5280,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 Z2421 109),Z6226,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z359,Z3534,Z7169,Z359⟩,⟨Z1145,(R Z4799 u72 72),Z1145,Z1145⟩,⟨Z1830,Z5580,Z1830,Z1830⟩,⟨(R u113 Z2602 113),Z6426,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z539,Z3813,Z7490,Z539⟩,⟨(R u93 Z1287 93),(R Z4900 u72 72),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u103 (R u99 Z2022 99) 103),Z5770,(R u103 (R u99 Z2022 99) 103),(R u103 (R u99 Z2022 99) 103)⟩,⟨Z2841,Z6616,Z2841,Z2841⟩⟩,⟨⟨Z716,Z4102,Z7631,Z716⟩,⟨Z1412,Z5093,Z1412,Z1412⟩,⟨(R u99 Z2235 99),Z6034,(R u99 Z2235 99),(R u99 Z2235 99)⟩,⟨(R u124 Z2988 124),Z6777,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z3020 u60 60),Z6796,(R u1 Z11 1)⟩,⟨Z722,Z4119,Z7639,Z722⟩,⟨(R u20 Z1418 20),Z5103,(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨(R u44 Z2247 44),Z6047,(R u44 Z2247 44),(R u44 Z2247 44)⟩⟩,⟨⟨(R (R Z188 u72 72) u84 84),Z3319,Z6913,(R (R Z188 u72 72) u84 84)⟩,⟨(R u20 Z990 20),(R (R Z4583 u62 62) u126 126),Z7835,(R u20 Z990 20)⟩,⟨(R u93 Z1582 93),(R (R Z5301 u62 62) u126 126),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u44 Z2452 44),Z6250,(R u44 Z2452 44),(R u44 Z2452 44)⟩⟩,⟨⟨(R u16 Z364 16),Z3542,Z7202,(R u16 Z364 16)⟩,⟨Z1155,(R Z4806 u72 72),Z1155,Z1155⟩,⟨(R u44 Z1835 44),Z5593,(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨(R u113 (R u99 Z2613 99) 113),Z6436,(R u113 (R u99 Z2613 99) 113),(R u113 (R u99 Z2613 99) 113)⟩⟩,⟨⟨Z545,Z3820,Z7498,Z545⟩,⟨Z1309,Z4911,Z1309,Z1309⟩,⟨Z2043,Z5782,Z2043,Z2043⟩,⟨Z2846,Z6654,Z2846,Z2846⟩⟩⟩,⟨⟨⟨Z35,(R u124 Z3079 124),Z6818,Z35⟩,⟨(R u16 Z784 16),Z4211,Z7666,(R u16 Z784 16)⟩,⟨(R Z1460 u84 84),Z5139,(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨(R u45 Z2305 45),Z6088,(R u45 Z2305 45),(R u45 Z2305 45)⟩⟩,⟨⟨Z247,Z3372,Z6974,Z247⟩,⟨(R u20 Z1006 20),(R (R Z4715 u62 62) u126 126),(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨Z1639,Z5459,Z1639,Z1639⟩,⟨(R u49 Z2499 49),Z6350,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨(R u65 Z446 65),Z3619,Z7237,(R u65 Z446 65)⟩,⟨Z1190,(R Z4827 u72 72),Z1190,Z1190⟩,⟨(R u109 (R u103 Z1899 103) 109),(R (R Z5641 u62 62) u126 126),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u113 Z2708 113),Z6476,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z565,Z3852,Z7521,Z565⟩,⟨Z1350,Z4975,Z1350,Z1350⟩,⟨(R u103 Z2062 103),Z5846,(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨Z2866,Z6683,Z2866,Z2866⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u109 (R u93 Z3147 93) 109),Z6838,(R u65 Z68 65)⟩,⟨(R u16 Z802 16),(R (R Z4362 u62 62) u126 126),Z7696,(R u16 Z802 16)⟩,⟨(R u93 Z1494 93),(R (R Z5185 u62 62) u126 126),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2326 109),Z6146,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨(R Z294 u72 72),Z3427,Z7027,(R Z294 u72 72)⟩,⟨Z1098,(R (R (R Z4749 u62 62) u72 72) u126 126),Z1098,Z1098⟩,⟨Z1723,Z5502,Z1723,Z1723⟩,⟨(R u49 Z2524 49),Z6377,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z492,Z3694,Z7309,Z492⟩,⟨(R u20 Z1207 20),(R Z4852 u72 72),(R u20 Z1207 20),(R u20 Z1207 20)⟩,⟨Z1948,(R (R Z5678 u62 62) u126 126),Z1948,Z1948⟩,⟨Z2776,Z6516,Z2776,Z2776⟩⟩,⟨⟨(R u16 Z582 16),Z3892,Z7556,(R u16 Z582 16)⟩,⟨Z1380,(R (R Z5010 u62 62) u126 126),Z1380,Z1380⟩,⟨(R u44 Z2147 44),Z5964,(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨Z2885,Z6720,Z2885,Z2885⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3273,Z6875,(R u65 Z125 65)⟩,⟨Z928,Z4475,Z7754,Z928⟩,⟨(R u93 Z1531 93),Z5253,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2385 45),Z6194,(R u45 Z2385 45),(R u45 Z2385 45)⟩⟩,⟨⟨(R u103 Z342 103),Z3500,Z7106,(R u103 Z342 103)⟩,⟨Z1133,(R Z4770 u72 72),Z1133,Z1133⟩,⟨(R Z1763 u97 97),Z5541,(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨(R u113 Z2556 113),Z6400,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z512,Z3765,Z7348,Z512⟩,⟨Z1231,(R Z4875 u72 72),Z1231,Z1231⟩,⟨Z1975,Z5743,Z1975,Z1975⟩,⟨(R u103 Z2819 103),Z6556,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R (R Z4042 u62 62) u72 72) u126 126),Z7584,(R u109 (R u93 Z654 93) 109)⟩,⟨Z1400,Z5062,Z1400,Z1400⟩,⟨(R Z2188 u108 108),Z6010,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z2942,Z6758,Z2942,Z2942⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z3024 u60 60),Z6802,(R u1 Z18 1)⟩,⟨Z750,Z4142,Z7644,Z750⟩,⟨(R u20 Z1427 20),(R (R Z5113 u62 62) u126 126),(R u20 Z1427 20),(R u20 Z1427 20)⟩,⟨(R u44 Z2255 44),Z6054,(R u44 Z2255 44),(R u44 Z2255 44)⟩⟩,⟨⟨(R (R Z192 u72 72) u84 84),Z3324,Z6948,(R (R Z192 u72 72) u84 84)⟩,⟨(R u20 Z994 20),Z4649,Z7846,(R u20 Z994 20)⟩,⟨(R u93 Z1592 93),(R (R Z5308 u62 62) u126 126),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨Z2475,Z6264,Z2475,Z2475⟩⟩,⟨⟨(R u16 Z368 16),Z3574,Z7207,(R u16 Z368 16)⟩,⟨Z1170,(R (R (R Z4811 u62 62) u72 72) u126 126),Z1170,Z1170⟩,⟨(R u99 Z1845 99),Z5603,(R u99 Z1845 99),(R u99 Z1845 99)⟩,⟨(R u113 (R u99 Z2617 99) 113),Z6448,(R u113 (R u99 Z2617 99) 113),(R u113 (R u99 Z2617 99) 113)⟩⟩,⟨⟨Z550,Z3824,Z7504,Z550⟩,⟨Z1322,Z4926,Z1322,Z1322⟩,⟨Z2047,Z5798,Z2047,Z2047⟩,⟨Z2851,Z6662,Z2851,Z2851⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u124 Z3085 124),Z6824,(R u1 Z39 1)⟩,⟨(R u16 Z788 16),(R (R Z4246 u62 62) u126 126),Z7676,(R u16 Z788 16)⟩,⟨(R u29 Z1477 29),(R (R Z5146 u62 62) u126 126),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2314 109),Z6098,(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z267,Z3382,Z6982,Z267⟩,⟨(R u20 Z1012 20),(R Z4733 u72 72),(R u20 Z1012 20),(R u20 Z1012 20)⟩,⟨Z1647,Z5466,Z1647,Z1647⟩,⟨(R u113 Z2507 113),Z6354,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z466,Z3635,Z7243,Z466⟩,⟨Z1195,(R Z4834 u72 72),Z1195,Z1195⟩,⟨(R u109 (R u103 Z1912 103) 109),(R (R Z5648 u62 62) u126 126),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2734,Z6484,Z2734,Z2734⟩⟩,⟨⟨(R u44 Z569 44),Z3857,Z7527,(R u44 Z569 44)⟩,⟨Z1356,Z4981,Z1356,Z1356⟩,⟨Z2070,(R (R Z5855 u62 62) u126 126),Z2070,Z2070⟩,⟨Z2871,Z6690,Z2871,Z2871⟩⟩⟩,⟨⟨⟨Z87,Z3216,Z6845,Z87⟩,⟨(R u49 (R u1 Z850 1) 49),Z4378,Z7711,(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1498 93),Z5208,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2333 45),Z6154,(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z298,Z3455,Z7082,Z298⟩,⟨Z1111,(R Z4754 u72 72),Z1111,Z1111⟩,⟨Z1736,Z5516,Z1736,Z1736⟩,⟨(R u49 Z2528 49),Z6382,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z499,Z3725,Z7316,Z499⟩,⟨Z1211,(R (R (R Z4857 u62 62) u72 72) u126 126),Z1211,Z1211⟩,⟨Z1956,(R (R Z5696 u62 62) u126 126),Z1956,Z1956⟩,⟨(R Z2785 u126 126),Z6524,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z593,(R Z3978 u72 72),Z7567,Z593⟩,⟨Z1384,(R (R Z5019 u62 62) u126 126),Z1384,Z1384⟩,⟨Z2156,Z5978,Z2156,Z2156⟩,⟨Z2890,Z6730,Z2890,Z2890⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z129 65) 99),(R u124 Z3295 124),Z6883,(R u99 (R u65 Z129 65) 99)⟩,⟨(R Z933 u84 84),Z4514,Z7761,(R Z933 u84 84)⟩,⟨Z1553,Z5261,Z1553,Z1553⟩,⟨(R u45 Z2398 45),Z6210,(R u45 Z2398 45),(R u45 Z2398 45)⟩⟩,⟨⟨(R u103 Z346 103),Z3508,Z7117,(R u103 Z346 103)⟩,⟨Z1137,(R Z4775 u72 72),Z1137,Z1137⟩,⟨(R u99 Z1800 99),Z5552,(R u99 Z1800 99),(R u99 Z1800 99)⟩,⟨Z2575,Z6406,Z2575,Z2575⟩⟩,⟨⟨Z522,Z3793,Z7357,Z522⟩,⟨(R (R Z1250 u72 72) u84 84),(R Z4890 u72 72),(R (R Z1250 u72 72) u84 84),(R (R Z1250 u72 72) u84 84)⟩,⟨(R u103 (R u99 Z2008 99) 103),(R (R Z5752 u62 62) u126 126),(R u103 (R u99 Z2008 99) 103),(R u103 (R u99 Z2008 99) 103)⟩,⟨(R u103 Z2827 103),Z6564,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨Z671,Z4054,Z7591,Z671⟩,⟨Z1404,Z5069,Z1404,Z1404⟩,⟨(R u44 Z2196 44),Z6018,(R u44 Z2196 44),(R u44 Z2196 44)⟩,⟨(R (R Z2969 u60 60) u62 62),Z6766,(R (R Z2969 u60 60) u62 62),(R (R Z2969 u60 60) u62 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u124 Z3030 124),Z6807,(R u65 Z22 65)⟩,⟨(R Z774 u80 80),Z4165,Z7649,(R Z774 u80 80)⟩,⟨(R u124 Z1443 124),Z5122,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R (R u44 Z2265 44) u60 60),Z6064,(R (R u44 Z2265 44) u60 60),(R (R u44 Z2265 44) u60 60)⟩⟩,⟨⟨(R u1 Z206 1),Z3333,Z6954,(R u1 Z206 1)⟩,⟨(R u20 Z998 20),Z4674,(R u20 Z998 20),(R u20 Z998 20)⟩,⟨Z1604,Z5426,Z1604,Z1604⟩,⟨(R Z2485 u80 80),Z6276,(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨Z372,Z3591,Z7216,Z372⟩,⟨Z1175,(R Z4815 u72 72),Z1175,Z1175⟩,⟨(R u99 Z1851 99),Z5610,(R u99 Z1851 99),(R u99 Z1851 99)⟩,⟨(R u124 Z2659 124),Z6456,(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨Z557,Z3829,Z7509,Z557⟩,⟨Z1329,Z4932,Z1329,Z1329⟩,⟨(R Z2051 u39 39),(R (R Z5809 u62 62) u126 126),(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨Z2856,Z6670,Z2856,Z2856⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u124 Z3093 124),Z6828,(R u1 Z44 1)⟩,⟨(R u16 Z792 16),Z4318,Z7680,(R u16 Z792 16)⟩,⟨(R u93 Z1486 93),Z5158,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2318 109),Z6116,(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨Z273,Z3395,Z6991,Z273⟩,⟨(R u29 Z1044 29),(R Z4738 u72 72),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1655 u80 80),Z5476,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2512 113),Z6359,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z481,Z3661,Z7251,Z481⟩,⟨Z1199,(R Z4839 u72 72),Z1199,Z1199⟩,⟨Z1935,Z5656,Z1935,Z1935⟩,⟨(R Z2755 u62 62),Z6492,(R Z2755 u62 62),(R Z2755 u62 62)⟩⟩,⟨⟨(R u44 Z574 44),Z3875,Z7541,(R u44 Z574 44)⟩,⟨Z1360,Z4991,Z1360,Z1360⟩,⟨(R u109 Z2110 109),(R (R Z5864 u62 62) u126 126),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2877,Z6700,Z2877,Z2877⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3237,Z6858,(R u1 Z91 1)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z4414 u62 62) u126 126),Z7725,(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1502 29),(R (R Z5220 u62 62) u126 126),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2356 109),Z6170,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z321,Z3465,Z7087,Z321⟩,⟨Z1118,(R Z4758 u72 72),Z1118,Z1118⟩,⟨Z1753,(R (R Z5530 u62 62) u126 126),Z1753,Z1753⟩,⟨(R u49 Z2532 49),Z6388,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z503,Z3730,Z7326,Z503⟩,⟨Z1215,(R Z4864 u72 72),Z1215,Z1215⟩,⟨Z1966,(R (R Z5703 u62 62) u126 126),Z1966,Z1966⟩,⟨Z2796,Z6532,Z2796,Z2796⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),(R Z3990 u72 72),Z7573,(R (R Z613 u80 80) u108 108)⟩,⟨Z1389,Z5043,Z1389,Z1389⟩,⟨Z2179,Z5986,Z2179,Z2179⟩,⟨(R u49 Z2895 49),Z6740,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩⟩,⟨⟨⟨(R u20 Z153 20),Z3300,Z6896,(R u20 Z153 20)⟩,⟨Z962,Z4526,Z7804,Z962⟩,⟨(R u29 Z1557 29),Z5267,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 Z2412 109),Z6218,(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨Z356,Z3528,Z7132,Z356⟩,⟨Z1142,(R Z4780 u72 72),Z1142,Z1142⟩,⟨(R u99 (R Z1815 u97 97) 99),(R (R Z5575 u62 62) u126 126),(R u99 (R Z1815 u97 97) 99),(R u99 (R Z1815 u97 97) 99)⟩,⟨(R u49 Z2586 49),Z6412,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z534,Z3799,Z7387,Z534⟩,⟨(R u29 Z1255 29),(R (R (R Z4896 u62 62) u72 72) u126 126),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u103 (R u99 Z2016 99) 103),(R (R Z5759 u62 62) u126 126),(R u103 (R u99 Z2016 99) 103),(R u103 (R u99 Z2016 99) 103)⟩,⟨(R u103 Z2833 103),Z6608,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨Z696,Z4079,Z7622,Z696⟩,⟨Z1409,Z5089,Z1409,Z1409⟩,⟨(R u99 Z2230 99),Z6026,(R u99 Z2230 99),(R u99 Z2230 99)⟩,⟨(R u124 Z2976 124),Z6771,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u124 Z3034 124),Z6813,(R u65 Z28 65)⟩,⟨(R u16 Z780 16),Z4187,Z7662,(R u16 Z780 16)⟩,⟨Z1451,Z5133,Z1451,Z1451⟩,⟨(R u45 Z2297 45),Z6080,(R u45 Z2297 45),(R u45 Z2297 45)⟩⟩,⟨⟨(R u65 Z227 65),Z3352,Z6963,(R u65 Z227 65)⟩,⟨(R u20 Z1002 20),(R (R Z4702 u62 62) u126 126),(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨(R u16 Z1625 16),Z5437,(R u16 Z1625 16),(R u16 Z1625 16)⟩,⟨(R u49 Z2491 49),Z6286,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R u1 Z408 1),Z3596,Z7228,(R u1 Z408 1)⟩,⟨Z1182,(R Z4822 u72 72),Z1182,Z1182⟩,⟨Z1860,(R (R Z5623 u62 62) u126 126),Z1860,Z1860⟩,⟨(R u124 Z2671 124),Z6472,(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨Z561,Z3847,Z7514,Z561⟩,⟨Z1344,Z4961,Z1344,Z1344⟩,⟨(R u103 Z2057 103),Z5838,(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨Z2862,Z6678,Z2862,Z2862⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u124 (R Z3102 u108 108) 124),Z6834,(R u65 Z64 65)⟩,⟨(R u16 Z796 16),Z4345,Z7689,(R u16 Z796 16)⟩,⟨(R u93 Z1490 93),Z5174,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2322 109),Z6124,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z290,Z3417,Z7011,Z290⟩,⟨(R u93 Z1082 93),(R Z4742 u72 72),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5492 u62 62) u126 126),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2519 113),Z6369,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z486,Z3689,Z7282,Z486⟩,⟨Z1203,(R (R (R Z4847 u62 62) u72 72) u126 126),Z1203,Z1203⟩,⟨Z1943,Z5666,Z1943,Z1943⟩,⟨Z2763,Z6504,Z2763,Z2763⟩⟩,⟨⟨(R u44 (R u16 Z578 16) 44),Z3883,Z7545,(R u44 (R u16 Z578 16) 44)⟩,⟨Z1370,(R (R Z5000 u62 62) u126 126),Z1370,Z1370⟩,⟨(R u109 Z2122 109),Z5956,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2881,Z6714,Z2881,Z2881⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3261,Z6869,(R u65 Z115 65)⟩,⟨(R u20 Z897 20),Z4442,Z7742,(R u20 Z897 20)⟩,⟨(R u29 Z1508 29),Z5240,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2362 109),Z6184,(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨(R Z325 u39 39),Z3489,Z7093,(R Z325 u39 39)⟩,⟨Z1124,(R Z4764 u72 72),Z1124,Z1124⟩,⟨(R Z1759 u97 97),Z5535,(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u113 Z2552 113),Z6395,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z508,Z3737,Z7340,Z508⟩,⟨(R u20 Z1219 20),(R Z4870 u72 72),(R u20 Z1219 20),(R u20 Z1219 20)⟩,⟨Z1971,(R (R Z5723 u62 62) u126 126),Z1971,Z1971⟩,⟨(R Z2812 u39 39),Z6548,(R Z2812 u39 39),(R Z2812 u39 39)⟩⟩,⟨⟨(R (R Z617 u80 80) u108 108),(R Z4006 u72 72),Z7578,(R (R Z617 u80 80) u108 108)⟩,⟨Z1393,Z5050,Z1393,Z1393⟩,⟨(R Z2184 u108 108),Z5998,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u113 Z2928 113),Z6751,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),Z3310,Z6906,(R u20 Z161 20)⟩,⟨(R Z984 u84 84),(R (R Z4547 u62 62) u126 126),Z7811,(R Z984 u84 84)⟩,⟨(R u29 Z1568 29),(R (R Z5283 u62 62) u126 126),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z6232,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩⟩,⟨⟨Z360,Z3536,Z7174,Z360⟩,⟨Z1146,(R Z4800 u72 72),Z1146,Z1146⟩,⟨Z1831,(R (R Z5582 u62 62) u126 126),Z1831,Z1831⟩,⟨(R u113 Z2603 113),Z6428,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z541,Z3814,Z7491,Z541⟩,⟨(R u93 Z1292 93),(R (R (R Z4903 u62 62) u72 72) u126 126),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u103 Z2027 103),(R (R Z5772 u62 62) u126 126),(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨Z2842,Z6620,Z2842,Z2842⟩⟩,⟨⟨(R Z718 u80 80),Z4103,Z7633,(R Z718 u80 80)⟩,⟨Z1413,Z5096,Z1413,Z1413⟩,⟨(R Z2238 u108 108),Z6036,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R Z2997 u126 126),Z6778,(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36687 ok36687)

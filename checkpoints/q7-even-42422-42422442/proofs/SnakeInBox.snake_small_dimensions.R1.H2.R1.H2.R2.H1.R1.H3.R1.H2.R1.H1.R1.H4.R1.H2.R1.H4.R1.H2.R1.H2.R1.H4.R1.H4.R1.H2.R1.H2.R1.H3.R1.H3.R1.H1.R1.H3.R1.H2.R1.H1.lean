import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1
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
private def s28546 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3522847) (lf 9076770958549554233392) (lf 57349)) (node (lf 3154485291) (lf 136352327295040) (lf 3154485291) (lf 3154485291)) (node (lf 48933703852103) (lf 783720901618548780) (lf 48933703852103) (lf 48933703852103)) (node (lf 7852597349) (lf 16846028880) (lf 7852597349) (lf 7852597349))) (node (node (lf 13624270987) (lf 3391835) (lf 13624270987) (lf 13624270987)) (node (lf 8781505959233624260750) (lf 94568469331996) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 5436465229) (lf 1117010367412355124) (lf 5436465229) (lf 5436465229)) (node (lf 68726792233005) (lf 6051171644292049518604) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 117108525670547) (lf 14228414548) (lf 117108525670547) (lf 117108525670547)) (node (lf 31339772796967) (lf 131953475846196) (lf 31339772796967) (lf 31339772796967)) (node (lf 135804250415255) (lf 1008923972731666518) (lf 135804250415255) (lf 135804250415255)) (node (lf 1085498367919390896) (lf 6789077437138304417806) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 15033958558) (lf 136350045593630) (lf 15033958558) (lf 15033958558)) (node (lf 4362575901) (lf 16913465468) (lf 4362575901) (lf 4362575901)) (node (lf 8389369941) (lf 972862741193359374) (lf 8389369941) (lf 8389369941)) (node (lf 1121531563521933496) (lf 91269531746326) (lf 1121531563521933496) (lf 1121531563521933496)))) (node (node (node (lf 1335443) (lf 3408175) (lf 127557308317776) (lf 1335443)) (node (lf 59926672416781) (lf 109964250038344) (lf 59926672416781) (lf 59926672416781)) (node (lf 119311039013001) (lf 94566456344620) (lf 119311039013001) (lf 119311039013001)) (node (lf 7449927751) (lf 1071971070926241872) (lf 7449927751) (lf 7449927751))) (node (node (lf 918820095354028164) (lf 3342697) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 132504104607919) (lf 95668115193886) (lf 132504104607919) (lf 132504104607919)) (node (lf 123709085556937) (lf 1080963974583681078) (lf 123709085556937) (lf 123709085556937)) (node (lf 139104127393965) (lf 7674512144379207122956) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 118208171532423) (lf 1335422) (lf 118208171532423) (lf 118208171532423)) (node (lf 135801968320663) (lf 116561118134336) (lf 135801968320663) (lf 135801968320663)) (node (lf 53332287348809) (lf 1130504670667014152) (lf 53332287348809) (lf 53332287348809)) (node (lf 136905641320629) (lf 6789194530728616263694) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 15369281669) (lf 954857684640227372) (lf 15369281669) (lf 15369281669)) (node (lf 16980091053) (lf 8265042150715703230492) (lf 16980091053) (lf 16980091053)) (node (lf 1826911) (lf 738675561106538518) (lf 1826911) (lf 1826911)) (node (lf 1139548161054572732) (lf 7969885235038023893014) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 1105927) (lf 3473723) (lf 9002947965552190685254) (lf 1105927)) (node (lf 8707655931444491223180) (lf 16643637315) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 12249124504285802504266) (lf 8264961095818015064110) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 62129454243913) (lf 6789041405042750504968) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 95667109314694) (lf 3539325) (lf 95667109314694) (lf 95667109314694)) (node (lf 8929043885775664726162) (lf 105564659515436) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 8929188018558074372242) (lf 1117015865775882304) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 131957436268718) (lf 8707610877302113878028) (lf 131957436268718) (lf 131957436268718))) (node (node (lf 10478020865789331144716) (lf 918820090991370268) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 12953526453) (lf 116561923440716) (lf 12953526453) (lf 12953526453)) (node (lf 1117012018962530504) (lf 1130493675819008012) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 9298262528114529304756) (lf 7674737325460087685134) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 15503515783) (lf 1080959579020197934) (lf 15503515783) (lf 15503515783)) (node (lf 12819292335) (lf 6420241643651337650206) (lf 12819292335) (lf 12819292335)) (node (lf 6510321745) (lf 1130537657895387172) (lf 6510321745) (lf 6510321745)) (node (lf 3195139) (lf 114360215797796) (lf 3195139) (lf 3195139)))) (node (node (node (lf 11208351879) (lf 3539277) (lf 11208351879) (lf 11208351879)) (node (lf 91277957943850287122137102) (lf 123156242088032) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 8707854109071898132620) (lf 8265096203806836424750) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16712016101) (lf 108860778528776) (lf 16712016101) (lf 16712016101))) (node (node (lf 1225023082331226120) (lf 12080930868) (lf 1225023082331226120) (lf 1225023082331226120)) (node (lf 134702322573477) (lf 11677581358) (lf 134702322573477) (lf 134702322573477)) (node (lf 48934106587207) (lf 136353133084748) (lf 48934106587207) (lf 48934106587207)) (node (lf 7584161873) (lf 127552744914956) (lf 7584161873) (lf 7584161873))) (node (node (lf 10551960982613777399830) (lf 89620667678748) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1548443) (lf 131955623329876) (lf 1548443) (lf 1548443)) (node (lf 1827027) (lf 1130533258238197772) (lf 1827027) (lf 1827027)) (node (lf 1117028513516142806) (lf 9076545763175022510100) (lf 1117028513516142806) (lf 1117028513516142806))) (node (node (lf 11879620745) (lf 136352529563702) (lf 11879620745) (lf 11879620745)) (node (lf 1663171) (lf 1117009266424315934) (lf 1663171) (lf 1663171)) (node (lf 1925349) (lf 936845489918836784) (lf 1925349) (lf 1925349)) (node (lf 3457297) (lf 101166881374256) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 1106053) (lf 3162407) (lf 127555697705016) (lf 1106053)) (node (lf 11611234443) (lf 105564056043584) (lf 11611234443) (lf 11611234443)) (node (lf 48933166964745) (lf 7822284272944942678060) (lf 48933166964745) (lf 48933166964745)) (node (lf 15906709733) (lf 15838961772) (lf 15906709733) (lf 15906709733))) (node (node (lf 3020136461) (lf 3375457) (lf 3020136461) (lf 3020136461)) (node (lf 62125695688749) (lf 105563585773596) (lf 62125695688749) (lf 62125695688749)) (node (lf 6510223439) (lf 1116998272918487094) (lf 6510223439) (lf 6510223439)) (node (lf 139104127639757) (lf 78074720927756) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 810733704834072708) (lf 15033720928) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 30239992635415) (lf 105565330604086) (lf 30239992635415) (lf 30239992635415)) (node (lf 135804653068487) (lf 1117024664016519264) (lf 135804653068487) (lf 135804653068487)) (node (lf 7986913395) (lf 8559964868217642598414) (lf 7986913395) (lf 7986913395))) (node (node (lf 1351843) (lf 1135014319085289502) (lf 1351843) (lf 1351843)) (node (lf 8389107765) (lf 8264852999531353325596) (lf 8389107765) (lf 8389107765)) (node (lf 8389369885) (lf 1130534357884059662) (lf 8389369885) (lf 8389369885)) (node (lf 1121530463204868280) (lf 7305703369191469744150) (lf 1121530463204868280) (lf 1121530463204868280)))) (node (node (node (lf 872488965) (lf 3178801) (lf 135253889826896) (lf 872488965)) (node (lf 90673421184014633310388236) (lf 1008918477656555596) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 972891882211819656) (lf 8855446056262632734764) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 6912794663) (lf 1130538761970434152) (lf 6912794663) (lf 6912794663))) (node (node (lf 918828892453707908) (lf 3162487) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 16174817457) (lf 109961766567966) (lf 16174817457) (lf 16174817457)) (node (lf 123159329734856) (lf 7896107289032050409536) (lf 123159329734856) (lf 123159329734856)) (node (lf 9298226494919463764140) (lf 9002677717688710758412) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 963870386419851410) (lf 711654507528044572) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 9076626847213796245654) (lf 16644571200) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 123709622509781) (lf 1130512367248523272) (lf 123709622509781) (lf 123709622509781)) (node (lf 139104933028069) (lf 9076590795872761413646) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 8412526040113556504708) (lf 1080971124496269356) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 4362592303) (lf 1117004868243521564) (lf 4362592303) (lf 4362592303)) (node (lf 6510338079) (lf 16845553686) (lf 6510338079) (lf 6510338079)) (node (lf 115457101795695841518534718) (lf 9076734915458884042774) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 4764803079) (lf 3375425) (lf 8781623070961850581072) (lf 4764803079)) (node (lf 1433647) (lf 8456355907) (lf 1433647) (lf 1433647)) (node (lf 12249124504285601153036) (lf 819750798149206062) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 1621353597059760200) (lf 81372987424776) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 3288457229) (lf 3441023) (lf 3288457229) (lf 3288457229)) (node (lf 29140480991253) (lf 116559775957036) (lf 29140480991253) (lf 29140480991253)) (node (lf 12544200349672429731860) (lf 109959619133512) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 62129856946281) (lf 7674638245168773726220) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 85837127663780156267462668) (lf 954848888547205148) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1116998273120780468) (lf 16644669516) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 761931) (lf 1130500272888872972) (lf 761931) (lf 761931)) (node (lf 69826975162423) (lf 8781587005880947834894) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 8486322024707295297670) (lf 95668451393582) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 4362543153) (lf 8264925058224903012382) (lf 4362543153) (lf 4362543153)) (node (lf 15101321433) (lf 1130512369261789222) (lf 15101321433) (lf 15101321433)) (node (lf 3326211) (lf 135250937036836) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1122313) (lf 3539279) (lf 1122313) (lf 1122313)) (node (lf 131404458762415) (lf 1135039060579942512) (lf 131404458762415) (lf 131404458762415)) (node (lf 61028331806791) (lf 8855446057362144362542) (lf 61028331806791) (lf 61028331806791)) (node (lf 16712016073) (lf 129751499767816) (lf 16712016073) (lf 16712016073))) (node (node (lf 12013707411) (lf 12886237248) (lf 12013707411) (lf 12013707411)) (node (lf 134702859493557) (lf 131953073193006) (lf 134702859493557) (lf 134702859493557)) (node (lf 65426780905495) (lf 1080987063388209230) (lf 65426780905495) (lf 65426780905495)) (node (lf 111225344864161882050265136) (lf 7969885229540465754124) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 12819095703) (lf 864777994370547742) (lf 12819095703) (lf 12819095703)) (node (lf 1564827) (lf 123159664394326) (lf 1564827) (lf 1564827)) (node (lf 1728715) (lf 698139315632504846) (lf 1728715) (lf 1728715)) (node (lf 1112522164304265398) (lf 108861583835156) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 15637717129) (lf 918839888039215168) (lf 15637717129) (lf 15637717129)) (node (lf 47833655336967) (lf 8855446048566051340318) (lf 47833655336967) (lf 47833655336967)) (node (lf 1925351) (lf 1130533260654116912) (lf 1925351) (lf 1925351)) (node (lf 3277079) (lf 108863462883376) (lf 3277079) (lf 3277079))))) (node (node (node (node (lf 1597573) (lf 3309863) (lf 8781587028970692018232) (lf 1597573)) (node (lf 8633859947400709554314) (lf 109964249645128) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 57729796874249) (lf 1116998272247398444) (lf 57729796874249) (lf 57729796874249)) (node (lf 15906676901) (lf 16846340214) (lf 15906676901) (lf 15906676901))) (node (node (lf 95118293049483) (lf 3514795) (lf 95118293049483) (lf 95118293049483)) (node (lf 7583703085) (lf 116558702215196) (lf 7583703085) (lf 7583703085)) (node (lf 62128917192781) (lf 1008906378532208694) (lf 62128917192781) (lf 62128917192781)) (node (lf 132507057823949) (lf 8559928838321111941132) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 954862087519248516) (lf 16107044931) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 93694038668630720082395158) (lf 123157516910646) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 8191327264458147414166) (lf 1135030259856408672) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16577880275) (lf 90169483231246) (lf 16577880275) (lf 16577880275))) (node (node (lf 1351717) (lf 878297596391964716) (lf 1351717) (lf 1351717)) (node (lf 12953559221) (lf 9297933718055750565916) (lf 12953559221) (lf 12953559221)) (node (lf 15101304989) (lf 1130493676355878932) (lf 15101304989) (lf 15101304989)) (node (lf 2056435) (lf 7305739397988488773654) (lf 2056435) (lf 2056435)))) (node (node (node (lf 2483200005) (lf 3359031) (lf 130857453863016) (lf 2483200005)) (node (lf 130303739125901) (lf 136353133387852) (lf 130303739125901) (lf 130303739125901)) (node (lf 1044953874766045320) (lf 1117024660526858284) (lf 1044953874766045320) (lf 1044953874766045320)) (node (lf 16577847527) (lf 5239505895649074839560) (lf 16577847527) (lf 16577847527))) (node (node (lf 5301854223) (lf 3449251) (lf 5301854223) (lf 5301854223)) (node (lf 3691405331) (lf 123155906297886) (lf 3691405331) (lf 3691405331)) (node (lf 1080987069898653896) (lf 1008911876090347584) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 62129856700463) (lf 90169349013516) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 237595) (lf 878296495806578716) (lf 237595) (lf 237595)) (node (lf 35737953558581) (lf 116561655005256) (lf 35737953558581) (lf 35737953558581)) (node (lf 136904298930391) (lf 1130533257969762312) (lf 136904298930391) (lf 136904298930391)) (node (lf 136905641205941) (lf 7969822180245194080270) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 10847144912193109418018) (lf 1135014320024813612) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 4228309023) (lf 8265096193911231774748) (lf 4228309023) (lf 4228309023)) (node (lf 8523604047) (lf 1130534358420930582) (lf 8523604047) (lf 8523604047)) (node (lf 8523751521) (lf 9076545771971115532324) (lf 8523751521) (lf 8523751521)))) (node (node (node (lf 2617434119) (lf 3547567) (lf 9003056057440805912656) (lf 2617434119)) (node (lf 61026184060967) (lf 116556688949315) (lf 61026184060967) (lf 61026184060967)) (node (lf 130305886871693) (lf 8855301942174068244526) (lf 130305886871693) (lf 130305886871693)) (node (lf 132506789404873) (lf 90169080578056) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 5436219407) (lf 10940022812) (lf 5436219407) (lf 5436219407)) (node (lf 64325255864341) (lf 16644407340) (lf 64325255864341) (lf 64325255864341)) (node (lf 134705007239381) (lf 136353132691532) (lf 134705007239381) (lf 134705007239381)) (node (lf 7584211049) (lf 9002803818478277361676) (lf 7584211049) (lf 7584211049))) (node (node (lf 12684861581) (lf 1080949679992627228) (lf 12684861581) (lf 12684861581)) (node (lf 1007677) (lf 14362001486) (lf 1007677) (lf 1007677)) (node (lf 1007711) (lf 10403020812) (lf 1007711) (lf 1007711)) (node (lf 13798700558169410289718) (lf 8781713106670514438158) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 15637733541) (lf 1080962874132160564) (lf 15637733541) (lf 15637733541)) (node (lf 12953559225) (lf 8264961087021922041886) (lf 12953559225) (lf 12953559225)) (node (lf 15101305041) (lf 1130531060959739942) (lf 15101305041) (lf 15101305041)) (node (lf 3547567) (lf 108862791794726) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13490004101) (lf 3424597) (lf 13490004101) (lf 13490004101)) (node (lf 131403384971407) (lf 138555109433468) (lf 131403384971407) (lf 131403384971407)) (node (lf 100949364644900102929465414) (lf 1135043457217167406) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 15906726059) (lf 7674737322161552801800) (lf 15906726059) (lf 15906726059))) (node (node (lf 14161436819) (lf 13422362691) (lf 14161436819) (lf 14161436819)) (node (lf 134702859460773) (lf 100067638165556) (lf 134702859460773) (lf 134702859460773)) (node (lf 103367511405016791359471638) (lf 138555109113934) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 132507192074449) (lf 8707800028486463782924) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 8191210140077751713934) (lf 86866653634590) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 2056371) (lf 14362329174) (lf 2056371) (lf 2056371)) (node (lf 1663131) (lf 792718756098211854) (lf 1663131) (lf 1663131)) (node (lf 136905775456473) (lf 129752305074196) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 15637880969) (lf 107215269249088) (lf 15637880969) (lf 15637880969)) (node (lf 127007083520135) (lf 136350046076958) (lf 127007083520135) (lf 127007083520135)) (node (lf 1990891) (lf 1130512370469748792) (lf 1990891) (lf 1990891)) (node (lf 3473693) (lf 129754184122416) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 1597575) (lf 3457325) (lf 129755660517446) (lf 1597575)) (node (lf 24741897609229) (lf 136352864206915) (lf 24741897609229) (lf 24741897609229)) (node (lf 114912455614601) (lf 9298059827641410191404) (lf 114912455614601) (lf 114912455614601)) (node (lf 7449944167) (lf 1130533262130511942) (lf 7449944167) (lf 7449944167))) (node (node (lf 112710479093893) (lf 3211625) (lf 112710479093893) (lf 112710479093893)) (node (lf 106114751783085) (lf 16644276252) (lf 106114751783085) (lf 106114751783085)) (node (lf 6510223433) (lf 8855446061760190873654) (lf 6510223433) (lf 6510223433)) (node (lf 132507057627309) (lf 6493920523659648335884) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 10256777044238822162438) (lf 2031811) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 101717107957927) (lf 12214845494) (lf 101717107957927) (lf 101717107957927)) (node (lf 9076798001593970114710) (lf 1130485978969063432) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2007157) (lf 6789149494732342476814) (lf 2007157) (lf 2007157))) (node (node (lf 12148121765) (lf 918828892922937388) (lf 12148121765) (lf 12148121765)) (node (lf 12685058221) (lf 9297969746852769595420) (lf 12685058221) (lf 12685058221)) (node (lf 16980353229) (lf 16845537300) (lf 16980353229) (lf 16980353229)) (node (lf 114852565098911132447113276) (lf 127553416003606) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 10000375941) (lf 3211577) (lf 135255768875116) (lf 10000375941)) (node (lf 103915460010125) (lf 112161125810252) (lf 103915460010125) (lf 103915460010125)) (node (lf 13758980235) (lf 136350985601068) (lf 13758980235) (lf 13758980235)) (node (lf 16577781927) (lf 7674476113383164837896) (lf 16577781927) (lf 16577781927))) (node (node (lf 96217938911371) (lf 3416479) (lf 96217938911371) (lf 96217938911371)) (node (lf 16308936883) (lf 10604232734) (lf 16308936883) (lf 16308936883)) (node (lf 16309199059) (lf 8265105220901695832128) (lf 16309199059) (lf 16309199059)) (node (lf 132507192058031) (lf 91268860657676) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1302683) (lf 864776894858919964) (lf 1302683) (lf 1302683)) (node (lf 136901614297269) (lf 16644636744) (lf 136901614297269) (lf 136901614297269)) (node (lf 136903762026697) (lf 698139315498287116) (lf 136903762026697) (lf 136903762026697)) (node (lf 9298276040563618513108) (lf 118756785979406) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 11745419399) (lf 900827139535339566) (lf 11745419399) (lf 11745419399)) (node (lf 8523341855) (lf 9298167905236374257692) (lf 8523341855) (lf 8523341855)) (node (lf 15101321375) (lf 1130500274499485732) (lf 15101321375) (lf 15101321375)) (node (lf 8389533761) (lf 8560081973902582349860) (lf 8389533761) (lf 8389533761)))) (node (node (node (lf 10134560903) (lf 3375437) (lf 10134560903) (lf 10134560903)) (node (lf 61026049777679) (lf 136354475565152) (lf 61026049777679) (lf 61026049777679)) (node (lf 130306960629901) (lf 918829989951537198) (lf 130306960629901) (lf 130306960629901)) (node (lf 136905372803301) (lf 96766150443016) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 5436219401) (lf 11544059948) (lf 5436219401) (lf 5436219401)) (node (lf 93091568025196665124454420) (lf 100067235512366) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 9003002018649834406036) (lf 1117010369022967884) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 7584210993) (lf 8560117989505461846028) (lf 7584210993) (lf 7584210993))) (node (node (lf 8117414155484147122316) (lf 136352529350684) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 94905178124558540946620442) (lf 16912449614) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1810643) (lf 1130517865075179532) (lf 1810643) (lf 1810643)) (node (lf 136905775440087) (lf 9002686729286012026900) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 12416508041) (lf 878307492667850806) (lf 12416508041) (lf 12416508041)) (node (lf 581699) (lf 963857187447881758) (lf 581699) (lf 581699)) (node (lf 942181) (lf 11812429872) (lf 942181) (lf 942181)) (node (lf 3358987) (lf 129753513033766) (lf 3358987) (lf 3358987)))) (node (node (node (lf 9597722763) (lf 3408215) (lf 9597722763) (lf 9597722763)) (node (lf 8781505959783715651750) (lf 138549404876924) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1712209) (lf 8265060178308352278580) (lf 1712209) (lf 1712209)) (node (lf 68727060930637) (lf 8560226073697495678984) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 29139004465157) (lf 13691805772) (lf 29139004465157) (lf 29139004465157)) (node (lf 9002857885867424759956) (lf 12080234548) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 119311441748119) (lf 1135043459767304276) (lf 119311441748119) (lf 119311441748119)) (node (lf 132507057660081) (lf 8781316789903305113614) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 15101075613) (lf 1008913529518686238) (lf 15101075613) (lf 15101075613)) (node (lf 9224227824150015983770) (lf 15033417824) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 6510321741) (lf 891797947900542990) (lf 6510321741) (lf 6510321741)) (node (lf 136905641238713) (lf 90170020102166) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1044936279761125512) (lf 1080969474624847936) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 1035937878814244998) (lf 7895990184446622285868) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1990819) (lf 1130538758749208632) (lf 1990819) (lf 1990819)) (node (lf 3408159) (lf 7674737344151785357360) (lf 3408159) (lf 3408159)))))) (node (node (node (node (node (lf 155653) (lf 3178789) (lf 108863999754296) (lf 155653)) (node (lf 3020251147) (lf 136352529645632) (lf 3020251147) (lf 3020251147)) (node (lf 57729796874311) (lf 9297969755648862617644) (lf 57729796874311) (lf 57729796874311)) (node (lf 7047258149) (lf 14496784472) (lf 7047258149) (lf 7047258149))) (node (node (lf 7453250302387237781643) (lf 3473755) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1450033) (lf 95667980976156) (lf 1450033) (lf 1450033)) (node (lf 53331750412361) (lf 8855446060660679245876) (lf 53331750412361) (lf 53331750412361)) (node (lf 139104396091627) (lf 6124958620587021942796) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 99516339626117) (lf 14227767363) (lf 99516339626117) (lf 99516339626117)) (node (lf 31339772698647) (lf 16644472884) (lf 31339772698647) (lf 31339772698647)) (node (lf 135804116164807) (lf 1080981566769725526) (lf 135804116164807) (lf 135804116164807)) (node (lf 1085498367650955440) (lf 82472901722126) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 15033958556) (lf 136352529367070) (lf 15033958556) (lf 15033958556)) (node (lf 8389140541) (lf 2031742) (lf 8389140541) (lf 8389140541)) (node (lf 6241820701) (lf 1130531059349127182) (lf 6241820701) (lf 6241820701)) (node (lf 1121531563521802424) (lf 7305658333195195957270) (lf 1121531563521802424) (lf 1121531563521802424)))) (node (node (node (lf 1597587) (lf 3457327) (lf 129756331606096) (lf 1597587)) (node (lf 59926403915789) (lf 112155421147203) (lf 59926403915789) (lf 59926403915789)) (node (lf 128107132035209) (lf 9298113870836938735660) (lf 128107132035209) (lf 128107132035209)) (node (lf 7449927719) (lf 1130534362313244752) (lf 7449927719) (lf 7449927719))) (node (node (lf 918828891447050372) (lf 3285391) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 12953460909) (lf 98966650126366) (lf 12953460909) (lf 12953460909)) (node (lf 132505178579145) (lf 1135043457754038326) (lf 132505178579145) (lf 132505178579145)) (node (lf 9298240007368016167116) (lf 7969660049559096819724) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 118209782210711) (lf 1032259) (lf 118209782210711) (lf 118209782210711)) (node (lf 7010591510958326464662) (lf 117660629778496) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 53332287332425) (lf 10402988040) (lf 53332287332425) (lf 53332287332425)) (node (lf 139104664576213) (lf 96766553096206) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 99517413499013) (lf 1008900885470511148) (lf 99517413499013) (lf 99517413499013)) (node (lf 16980091037) (lf 7822338307344378200092) (lf 16980091037) (lf 16980091037)) (node (lf 6510338135) (lf 1130494776001740822) (lf 6510338135) (lf 6510338135)) (node (lf 1139548160517701820) (lf 8560181045397803286550) (lf 1139548160517701820) (lf 1139548160517701820)))) (node (node (node (lf 1006706695) (lf 3506491) (lf 8560262136579375169606) (lf 1006706695)) (node (lf 8707709976289488486540) (lf 16644595790) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 12249052440094493458444) (lf 8855256906177794457646) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 13282160193960349040712) (lf 78074452492296) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 95668115988618) (lf 3359103) (lf 95668115988618) (lf 95668115988618)) (node (lf 1482805) (lf 109962706092076) (lf 1482805) (lf 1482805)) (node (lf 1744981) (lf 1135043458425126976) (lf 1744981) (lf 1744981)) (node (lf 131957436235950) (lf 6789194529629104635916) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 10478164980977407000588) (lf 918841536836894748) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 136902151184565) (lf 117661435084876) (lf 136902151184565) (lf 136902151184565)) (node (lf 1117015867454570696) (lf 747682759690207244) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 9298276040562678857908) (lf 7969885230639977381902) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 100617059360903) (lf 136351120121902) (lf 100617059360903) (lf 100617059360903)) (node (lf 12819292319) (lf 7895981169550786134046) (lf 12819292319) (lf 12819292319)) (node (lf 6510288977) (lf 1130538757407031332) (lf 6510288977) (lf 6510288977)) (node (lf 3219847) (lf 118758262374436) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13355835527) (lf 3359055) (lf 13355835527) (lf 13355835527)) (node (lf 131403519221931) (lf 123158389571680) (lf 131403519221931) (lf 131403519221931)) (node (lf 1062970472097464460) (lf 1117009267498057774) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 136905372803273) (lf 114358336749576) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 1225023082331209736) (lf 12080144436) (lf 1225023082331209736) (lf 1225023082331209736)) (node (lf 134702322573461) (lf 116559910174766) (lf 134702322573461) (lf 134702322573461)) (node (lf 65426915254343) (lf 1135023662652096590) (lf 65426915254343) (lf 65426915254343)) (node (lf 7584161841) (lf 129751768203276) (lf 7584161841) (lf 7584161841))) (node (node (lf 10551960982613777399822) (lf 85770363232284) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 2056381) (lf 16644735060) (lf 2056381) (lf 2056381)) (node (lf 1827019) (lf 1071941932861472780) (lf 1827019) (lf 1827019)) (node (lf 1117028513516142774) (lf 96766955749396) (lf 1117028513516142774) (lf 1117028513516142774))) (node (node (lf 15637815461) (lf 1135014320695902262) (lf 15637815461) (lf 15637815461)) (node (lf 1728707) (lf 8855401012569777553438) (lf 1728707) (lf 1728707)) (node (lf 1990885) (lf 972874286937866288) (lf 1990885) (lf 1990885)) (node (lf 3490065) (lf 7305739412282139934768) (lf 3490065) (lf 3490065))))) (node (node (node (node (lf 1138821) (lf 3211559) (lf 129754720993336) (lf 1138821)) (node (lf 15772000427) (lf 107215269642304) (lf 15772000427) (lf 15772000427)) (node (lf 57729259986953) (lf 7896071249239915102252) (lf 57729259986953) (lf 57729259986953)) (node (lf 16443580645) (lf 16846258284) (lf 16443580645) (lf 16443580645))) (node (node (lf 5167620109) (lf 3408225) (lf 5167620109) (lf 5167620109)) (node (lf 4362477615) (lf 109961632350236) (lf 4362477615) (lf 4362477615)) (node (lf 7583965263) (lf 9298059833138968330294) (lf 7583965263) (lf 7583965263)) (node (lf 139104127639725) (lf 7305550241306580729868) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 954848892909928580) (lf 15033172035) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 65424633258023) (lf 112162400469046) (lf 65424633258023) (lf 65424633258023)) (node (lf 122609976533143) (lf 1080987064327864416) (lf 122609976533143) (lf 122609976533143)) (node (lf 16577896691) (lf 8707538820807587446798) (lf 16577896691) (lf 16577896691))) (node (node (lf 1368227) (lf 89620801896478) (lf 1368227) (lf 1368227)) (node (lf 4094009373) (lf 7379472334386467536924) (lf 4094009373) (lf 4094009373)) (node (lf 15101305045) (lf 1130538755930636302) (lf 15101305045) (lf 15101305045)) (node (lf 1024123) (lf 7969786155846221561878) (lf 1024123) (lf 1024123)))) (node (node (node (lf 1409359877) (lf 3244337) (lf 127557845188696) (lf 1409359877)) (node (lf 90673421238059478307651596) (lf 1080976071694614604) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1044949476249747592) (lf 1117015864433705004) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 16040927463) (lf 1130534364192292972) (lf 16040927463) (lf 16040927463))) (node (node (lf 1171471) (lf 3252619) (lf 1171471) (lf 1171471)) (node (lf 1080969475564880044) (lf 112160789856286) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 131955422757064) (lf 7822338327135587500096) (lf 131955422757064) (lf 131955422757064)) (node (lf 1957999) (lf 6124994649384040972300) (lf 1957999) (lf 1957999))) (node (node (lf 963870385950048390) (lf 878288799225069596) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 9076653869361651826838) (lf 138551351017536) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 119311441764553) (lf 936833943771676680) (lf 119311441764553) (lf 119311441764553)) (node (lf 139104933028053) (lf 101164599672846) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 1368103) (lf 136350985904172) (lf 1368103) (lf 1368103)) (node (lf 4362592287) (lf 9298077833243826683932) (lf 4362592287) (lf 4362592287)) (node (lf 6376054863) (lf 1130512368188047382) (lf 6376054863) (lf 6376054863)) (node (lf 8523849841) (lf 6494001601647080685604) (lf 8523849841) (lf 8523849841)))) (node (node (node (lf 1543626759) (lf 3408193) (lf 9076770976141740277840) (lf 1543626759)) (node (lf 26941189349415) (lf 13087260750) (lf 26941189349415) (lf 26941189349415)) (node (lf 12249124504285802504204) (lf 7379562416274619760686) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 1621357445551800392) (lf 6124994647185017716744) (lf 1621357445551800392) (lf 1621357445551800392))) (node (node (lf 5435940877) (lf 3473791) (lf 5435940877) (lf 5435940877)) (node (lf 64324987412517) (lf 117659287601196) (lf 64324987412517) (lf 64324987412517)) (node (lf 102762974726248130400632852) (lf 1135017065716875336) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 7584211053) (lf 8560081960708442816524) (lf 7584211053) (lf 7584211053))) (node (node (lf 10537312397) (lf 1008895937198424092) (lf 10537312397) (lf 10537312397)) (node (lf 499763) (lf 138552156323916) (lf 499763) (lf 499763)) (node (lf 1007709) (lf 828747552983023628) (lf 1007709) (lf 1007709)) (node (lf 69826975031351) (lf 8560262105793049591822) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 11879637157) (lf 107214061682734) (lf 11879637157) (lf 11879637157)) (node (lf 11806208975238779568176) (lf 9297942726354516951070) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 15101321425) (lf 936839992360697894) (lf 15101321425) (lf 15101321425)) (node (lf 3449251) (lf 7969885242734605287460) (lf 3449251) (lf 3449251)))) (node (node (node (lf 4899020807) (lf 3178833) (lf 4899020807) (lf 4899020807)) (node (lf 131403519221903) (lf 131952335110256) (lf 131403519221903) (lf 131403519221903)) (node (lf 44535523106831) (lf 1117015864567922734) (lf 44535523106831) (lf 44535523106831)) (node (lf 9150666052579048063176) (lf 130851011411976) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 14161191059) (lf 12885450816) (lf 14161191059) (lf 14161191059)) (node (lf 101716973625493) (lf 16644423726) (lf 101716973625493) (lf 101716973625493)) (node (lf 103367511432038939215151174) (lf 136354475016270) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 132507192107241) (lf 8560181039900245147660) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 14966579351) (lf 900806791725080606) (lf 14966579351) (lf 14966579351)) (node (lf 2056383) (lf 131955757547606) (lf 2056383) (lf 2056383)) (node (lf 2056403) (lf 698140415144149006) (lf 2056403) (lf 2056403)) (node (lf 136905775554793) (lf 114359142055956) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 12416589961) (lf 918839882200670272) (lf 12416589961) (lf 12416589961)) (node (lf 98531217785703672605851654) (lf 1117015863494180894) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1990887) (lf 1130538758212337712) (lf 1990887) (lf 1990887)) (node (lf 3375389) (lf 114361021104176) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 1138823) (lf 3326247) (lf 114362497499206) (lf 1138823)) (node (lf 1417261) (lf 954873077803057219) (lf 1417261) (lf 1417261)) (node (lf 57730333745161) (lf 7527172396562072010796) (lf 57730333745161) (lf 57730333745161)) (node (lf 16443547813) (lf 936857584546742342) (lf 16443547813) (lf 16443547813))) (node (node (lf 112710479093899) (lf 3309923) (lf 112710479093899) (lf 112710479093899)) (node (lf 7583834161) (lf 117658213859356) (lf 7583834161) (lf 7583834161)) (node (lf 6510223437) (lf 1080963973643878454) (lf 6510223437) (lf 6510223437)) (node (lf 132507057823917) (lf 8707502790911056789516) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 1237015) (lf 16107724912) (lf 1237015) (lf 1237015)) (node (lf 93696104730989123407855654) (lf 131953610063926) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 9076798002144061571222) (lf 138555109130364) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16577880243) (lf 8560027918612425900046) (lf 16577880243) (lf 16577880243))) (node (node (lf 10773348927599370608674) (lf 810742501865848876) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 12953559213) (lf 8264925057125391384604) (lf 12953559213) (lf 12953559213)) (node (lf 14832804045) (lf 747682760227078164) (lf 14832804045) (lf 14832804045)) (node (lf 2056427) (lf 108861718052886) (lf 2056427) (lf 2056427)))) (node (node (node (lf 9463472261) (lf 3408183) (lf 134155988795496) (lf 9463472261)) (node (lf 97318390243469) (lf 136353133649996) (lf 97318390243469) (lf 97318390243469)) (node (lf 1663051) (lf 9298239971626505338924) (lf 1663051) (lf 1663051)) (node (lf 16040911047) (lf 5460866824533992112136) (lf 16040911047) (lf 16040911047))) (node (node (lf 5301985295) (lf 3187075) (lf 5301985295) (lf 5301985295)) (node (lf 7717969971) (lf 131951999451166) (lf 7717969971) (lf 7717969971)) (node (lf 1728595) (lf 136352327385152) (lf 1728595) (lf 1728595)) (node (lf 61030076637231) (lf 7305649320498383061004) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 253979) (lf 783715955829489692) (lf 253979) (lf 253979)) (node (lf 171527639580724) (lf 117661166649416) (lf 171527639580724) (lf 171527639580724)) (node (lf 136903762043081) (lf 1130534357481406472) (lf 136903762043081) (lf 136903762043081)) (node (lf 136905641074869) (lf 8781478919489890746382) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 10847144907794593103878) (lf 94568939765804) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 8523341879) (lf 9298113862040845713436) (lf 8523341879) (lf 8523341879)) (node (lf 6375989279) (lf 1130538756467507222) (lf 6375989279) (lf 6375989279)) (node (lf 8523751489) (lf 6789194542823244169252) (lf 8523751489) (lf 8523751489)))) (node (node (node (lf 4764917767) (lf 3162439) (lf 8781713142954398154832) (lf 4764917767)) (node (lf 61026184060943) (lf 117656200593475) (lf 61026184060943) (lf 61026184060943)) (node (lf 130306960662733) (lf 1116998272381616174) (lf 130306960662733) (lf 130306960662733)) (node (lf 16175145191) (lf 91268592222216) (lf 16175145191) (lf 16175145191))) (node (node (lf 3288440841) (lf 10469531676) (lf 3288440841) (lf 3288440841)) (node (lf 64324987297813) (lf 138550008840236) (lf 64324987297813) (lf 64324987297813)) (node (lf 134704738771093) (lf 8265096220299510841420) (lf 134704738771093) (lf 134704738771093)) (node (lf 62129856913489) (lf 9076590794773249785868) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 14832345229) (lf 1080971123422527516) (lf 14832345229) (lf 14832345229)) (node (lf 516139) (lf 15033172046) (lf 516139) (lf 516139)) (node (lf 680011) (lf 16845471756) (lf 680011) (lf 680011)) (node (lf 13798732086115580952630) (lf 6051207677487115059220) (lf 13798732086115580952630) (lf 13798732086115580952630))) (node (node (lf 12416589991) (lf 136351522775092) (lf 12416589991) (lf 12416589991)) (node (lf 12953559217) (lf 864777995108745246) (lf 12953559217) (lf 12953559217)) (node (lf 15101272273) (lf 1130533259983028262) (lf 15101272273) (lf 15101272273)) (node (lf 3178761) (lf 114360350015526) (lf 3178761) (lf 3178761)))) (node (node (node (lf 109960357789828) (lf 3473749) (lf 109960357789828) (lf 109960357789828)) (node (lf 105015105872015) (lf 138555109695612) (lf 105015105872015) (lf 105015105872015)) (node (lf 100948774286038799349235726) (lf 136351119818798) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16040943819) (lf 7969885227341442498568) (lf 16040943819) (lf 16040943819))) (node (node (lf 7748434236364146507923) (lf 13423370312) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 134702322458773) (lf 105565196386356) (lf 134702322458773) (lf 134702322458773)) (node (lf 103367511432038939215052822) (lf 16644030542) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 132507191877809) (lf 8781587004781436207116) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 12953313437) (lf 107212987547678) (lf 12953313437) (lf 12953313437)) (node (lf 1400987) (lf 131956428636256) (lf 1400987) (lf 1400987)) (node (lf 9224371956932425629850) (lf 1130504671069667342) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 136905775456441) (lf 8560262109091584475156) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 828759099600830600) (lf 954868679756505152) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 127008023044231) (lf 7084333445201925619756) (lf 127008023044231) (lf 127008023044231)) (node (lf 1925315) (lf 1130531062167699512) (lf 1925315) (lf 1925315)) (node (lf 3490077) (lf 130853695766576) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1204363) (lf 3506477) (lf 134153707094086) (lf 1204363)) (node (lf 59926403964965) (lf 1135017065582231619) (lf 59926403964965) (lf 59926403964965)) (node (lf 128107668906183) (lf 7896125292435443646508) (lf 128107668906183) (lf 128107668906183)) (node (lf 7986815079) (lf 1071965573368102982) (lf 7986815079) (lf 7986815079))) (node (node (lf 112711552835717) (lf 3228009) (lf 112711552835717) (lf 112711552835717)) (node (lf 132503030849709) (lf 138548935098396) (lf 132503030849709) (lf 132503030849709)) (node (lf 7583965257) (lf 1117015865104793654) (lf 7583965257) (lf 7583965257)) (node (lf 139104127590605) (lf 6789068428839538032652) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 100615985488019) (lf 16912769148) (lf 100615985488019) (lf 100615985488019)) (node (lf 105015777091751) (lf 109964048269376) (lf 105015777091751) (lf 105015777091751)) (node (lf 1777753) (lf 1130494775062216712) (lf 1777753) (lf 1777753)) (node (lf 68727329169461) (lf 91268994875406) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 11611185285) (lf 918828887084392492) (lf 11611185285) (lf 11611185285)) (node (lf 12685058205) (lf 810733703289798684) (lf 12685058205) (lf 12685058205)) (node (lf 14832738461) (lf 1071941933398343700) (lf 14832738461) (lf 14832738461)) (node (lf 139104664527037) (lf 129752439291926) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 11074117765) (lf 3277113) (lf 7969930297422576746566) (lf 11074117765)) (node (lf 130303739076749) (lf 112163273293900) (lf 130303739076749) (lf 130303739076749)) (node (lf 1053954476615417994) (lf 1135001672554086444) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 15503777959) (lf 7969624018563054534664) (lf 15503777959) (lf 15503777959))) (node (node (lf 96217938911367) (lf 3441021) (lf 96217938911367) (lf 96217938911367)) (node (lf 12282388627) (lf 95669054717996) (lf 12282388627) (lf 12282388627)) (node (lf 14295916691) (lf 8855401031261475225664) (lf 14295916691) (lf 14295916691)) (node (lf 131957436268774) (lf 7305658327697637818380) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 1269907) (lf 878307490923020316) (lf 1269907) (lf 1269907)) (node (lf 12953526455) (lf 138551887888456) (lf 12953526455) (lf 12953526455)) (node (lf 136904298930377) (lf 1130484879725854732) (lf 136904298930377) (lf 136904298930377)) (node (lf 9298276040563618513076) (lf 127552879132686) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 15503581351) (lf 107214061289518) (lf 15503581351) (lf 15503581351)) (node (lf 12953575607) (lf 1008892086894460956) (lf 12953575607) (lf 12953575607)) (node (lf 14967038111) (lf 1130504672546062372) (lf 14967038111) (lf 14967038111)) (node (lf 8389402689) (lf 9002803831672416895012) (lf 8389402689) (lf 8389402689)))) (node (node (node (lf 11208302727) (lf 3391821) (lf 11208302727) (lf 11208302727)) (node (lf 91276186993368266130636814) (lf 136354475827296) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 1062970472298815690) (lf 1008901980485697582) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 132506789388489) (lf 7674638242969750470664) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 1225005487863463944) (lf 11543273516) (lf 1225005487863463944) (lf 1225005487863463944)) (node (lf 93091568025198314593222676) (lf 105564793733166) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1098997070630109332) (lf 963882478899740748) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 7584194665) (lf 108861046964236) (lf 7584194665) (lf 7584194665))) (node (node (lf 1302559) (lf 1134996726765027356) (lf 1302559) (lf 1302559)) (node (lf 1564861) (lf 1032270) (lf 1564861) (lf 1564861)) (node (lf 1810635) (lf 972862741059141644) (lf 1810635) (lf 1810635)) (node (lf 136905775440055) (lf 9076473705580984451092) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 15637880999) (lf 900827140072210486) (lf 15637880999) (lf 15637880999)) (node (lf 614467) (lf 1008893184392675358) (lf 614467) (lf 614467)) (node (lf 942183) (lf 16845766704) (lf 942183) (lf 942183)) (node (lf 3244303) (lf 130853024677926) (lf 3244303) (lf 3244303)))) (node (node (node (lf 11476770955) (lf 3424599) (lf 11476770955) (lf 11476770955)) (node (lf 8781442908838841073806) (lf 138546921832515) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 44535523156041) (lf 1008905279020580916) (lf 44535523156041) (lf 44535523156041)) (node (lf 68727060930605) (lf 8560262102494514708488) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 46732801187861) (lf 1335374) (lf 46732801187861) (lf 46732801187861)) (node (lf 9002839869819446395028) (lf 116560312827956) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 122610110881991) (lf 136353669955668) (lf 122610110881991) (lf 122610110881991)) (node (lf 132506789224625) (lf 6051207674188580175886) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 12886196380) (lf 1080950779504255006) (lf 12886196380) (lf 12886196380)) (node (lf 1548349) (lf 16644964464) (lf 1548349) (lf 1548349)) (node (lf 8389402717) (lf 1130512367651176462) (lf 8389402717) (lf 8389402717)) (node (lf 136905641107641) (lf 7305649325995941199894) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 1044936280432230536) (lf 1080969471201927232) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 8486466154191170060422) (lf 8264925065921484406828) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 8929278100447367282850) (lf 13288824902) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3440927) (lf 7969885249331675054128) (lf 3440927) (lf 3440927)))))) (node (node (node (node (node (lf 286727) (lf 3195173) (lf 114361557975096) (lf 286727)) (node (lf 7181017131) (lf 1135012670153392192) (lf 7181017131) (lf 7181017131)) (node (lf 44535120453641) (lf 810742499382820908) (lf 44535120453641) (lf 44535120453641)) (node (lf 7315693605) (lf 16846094424) (lf 7315693605) (lf 7315693605))) (node (node (lf 1155085) (lf 3539291) (lf 1155085) (lf 1155085)) (node (lf 35737416622125) (lf 98966515908636) (lf 35737416622125) (lf 35737416622125)) (node (lf 5436465225) (lf 1117015864970575924) (lf 5436465225) (lf 5436465225)) (node (lf 132507057873101) (lf 6493893502061884063756) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 117108525670533) (lf 14362001475) (lf 117108525670533) (lf 117108525670533)) (node (lf 65424767508519) (lf 138550545711156) (lf 65424767508519) (lf 65424767508519)) (node (lf 118211661586583) (lf 1135043459901522006) (lf 118211661586583) (lf 118211661586583)) (node (lf 1085497268139327664) (lf 7305586271203111387150) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 303139) (lf 1134996726899245086) (lf 303139) (lf 303139)) (node (lf 4094074925) (lf 16912466044) (lf 4094074925) (lf 4094074925)) (node (lf 8389369933) (lf 1071934784021946382) (lf 8389369933) (lf 8389369933)) (node (lf 9187586568371679461560) (lf 6789194535126662774806) (lf 9187586568371679461560) (lf 9187586568371679461560)))) (node (node (node (lf 7158066364012550996100) (lf 3506479) (lf 130855843250256) (lf 7158066364012550996100)) (node (lf 90671650296583557193433100) (lf 112163272900684) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 128107668906121) (lf 1117010366875484204) (lf 128107668906121) (lf 128107668906121)) (node (lf 7986798663) (lf 1130533264412213352) (lf 7986798663) (lf 7986798663))) (node (node (lf 918828892453707914) (lf 3457393) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 16174686381) (lf 100066161770526) (lf 16174686381) (lf 16174686381)) (node (lf 132506252353741) (lf 136351656689718) (lf 132506252353741) (lf 132506252353741)) (node (lf 9298240007368016167084) (lf 8707529812508821061644) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 819742003734659206) (lf 1597566) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 9076653869361651925158) (lf 123158187999296) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1549287205854937160) (lf 16845438984) (lf 1549287205854937160) (lf 1549287205854937160)) (node (lf 139104664576181) (lf 7674638246268285353998) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 125906229502117) (lf 1008913530458210348) (lf 125906229502117) (lf 125906229502117)) (node (lf 1564735) (lf 7896125283639350624284) (lf 1564735) (lf 1564735)) (node (lf 6510338127) (lf 792718756635082774) (lf 6510338127) (lf 6510338127)) (node (lf 9335178535360133824700) (lf 8707754997987748134934) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 1543577607) (lf 3522875) (lf 8781623065464292442182) (lf 1543577607)) (node (lf 8707709974640019669132) (lf 138546787237955) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 12249124497688531386380) (lf 1116992774823395374) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 1621357445551800420) (lf 7674485120582419595272) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 95668115988614) (lf 3383707) (lf 95668115988614) (lf 95668115988614)) (node (lf 31339638579237) (lf 112161729380396) (lf 31339638579237) (lf 31339638579237)) (node (lf 64327403610133) (lf 136352327778368) (lf 64327403610133) (lf 64327403610133)) (node (lf 131407344877742) (lf 96766418878476) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 10478164998020038606868) (lf 85767142006812) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 16711622837) (lf 123158993305676) (lf 16711622837) (lf 16711622837)) (node (lf 1117015867454554312) (lf 792718755963994124) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 2023543) (lf 8560181040999756775438) (lf 2023543) (lf 2023543))) (node (node (lf 127005875364007) (lf 136352529498158) (lf 127005875364007) (lf 127005875364007)) (node (lf 12819226783) (lf 7084333437505344225310) (lf 12819226783) (lf 12819226783)) (node (lf 12986944728738600517712) (lf 1130500274633703462) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3285391) (lf 127554355527716) (lf 3285391) (lf 3285391)))) (node (node (node (lf 13355901063) (lf 3408207) (lf 13355901063) (lf 13355901063)) (node (lf 97318524477583) (lf 136355549569136) (lf 97318524477583) (lf 97318524477583)) (node (lf 1062970472298815628) (lf 1117010367009701934) (lf 1062970472298815628) (lf 1062970472298815628)) (node (lf 16712081641) (lf 118756383326216) (lf 16712081641) (lf 16712081641))) (node (node (lf 1543675923) (lf 12215148598) (lf 1543675923) (lf 1543675923)) (node (lf 103916265447589) (lf 117659421818926) (lf 103916265447589) (lf 103916265447589)) (node (lf 48934106488855) (lf 136353803845710) (lf 48934106488855) (lf 48934106488855)) (node (lf 62129454063665) (lf 130851279847436) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 86441664369572064459407374) (lf 107212853723164) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1564851) (lf 138552693194836) (lf 1564851) (lf 1564851)) (node (lf 2056415) (lf 1130534357749841932) (lf 2056415) (lf 2056415)) (node (lf 1117028513516011702) (lf 7305703368091958116372) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 12416491657) (lf 107214598553654) (lf 12416491657) (lf 12416491657)) (node (lf 1630279) (lf 1117010365935960094) (lf 1630279) (lf 1630279)) (node (lf 1876163) (lf 1044931880975925296) (lf 1876163) (lf 1876163)) (node (lf 3522833) (lf 7674674293757002055728) (lf 3522833) (lf 3522833))))) (node (node (node (node (lf 1204357) (lf 3227943) (lf 7674737348549831868472) (lf 1204357)) (node (lf 11745452171) (lf 918844288233209928) (lf 11745452171) (lf 11745452171)) (node (lf 57730333810761) (lf 8265006130714777223212) (lf 57730333810761) (lf 57730333810761)) (node (lf 15638241445) (lf 16846274670) (lf 15638241445) (lf 15638241445))) (node (node (lf 5167751181) (lf 3473761) (lf 5167751181) (lf 5167751181)) (node (lf 7583703087) (lf 112160655638556) (lf 7583703087) (lf 7583703087)) (node (lf 62127843418185) (lf 900819989488533558) (lf 62127843418185) (lf 62127843418185)) (node (lf 130307900154029) (lf 7674485122781442850828) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 954862087519248530) (lf 15033983072) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 65424633258007) (lf 12214452278) (lf 65424633258007) (lf 65424633258007)) (node (lf 135804116066455) (lf 1135043460572610656) (lf 135804116066455) (lf 135804116066455)) (node (lf 16443662547) (lf 8781325797102559870990) (lf 16443662547) (lf 16443662547))) (node (node (lf 1400995) (lf 86869874860062) (lf 1400995) (lf 1400995)) (node (lf 8389107757) (lf 7895981168451274506268) (lf 8389107757) (lf 8389107757)) (node (lf 15101305037) (lf 698140415546802196) (lf 15101305037) (lf 15101305037)) (node (lf 1040507) (lf 9076590800270807924758) (lf 1040507) (lf 1040507)))) (node (node (node (lf 2483101701) (lf 3391797) (lf 129756868477016) (lf 2483101701)) (node (lf 90673421238057828838834188) (lf 1080976068271767619) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1044953874296258696) (lf 9298167914032467279916) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 16577798375) (lf 1130538762373087342) (lf 16577798375) (lf 16577798375))) (node (node (lf 5301723143) (lf 3277175) (lf 5301723143) (lf 5301723143)) (node (lf 1466419) (lf 10603839518) (lf 1466419) (lf 1466419)) (node (lf 131956429430988) (lf 8265060184905422045248) (lf 131956429430988) (lf 131956429430988)) (node (lf 69826572574799) (lf 6493929530858903093260) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 963870386419851398) (lf 774708756574732316) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 9076653868811560468630) (lf 12885934144) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 136903762043093) (lf 972862740790706184) (lf 136903762043093) (lf 136903762043093)) (node (lf 139104933028021) (lf 7305739393590442262542) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 30239724199943) (lf 136352529481772) (lf 30239724199943) (lf 30239724199943)) (node (lf 8523358271) (lf 136349911466012) (lf 8523358271) (lf 8523358271)) (node (lf 8523604055) (lf 1130522263792844822) (lf 8523604055) (lf 8523604055)) (node (lf 8523849825) (lf 91270471270436) (lf 8523849825) (lf 8523849825)))) (node (node (node (lf 2617368583) (lf 3473729) (lf 8707908152260916215888) (lf 2617368583)) (node (lf 61026184060971) (lf 1080980466318344259) (lf 61026184060971) (lf 61026184060971)) (node (lf 130306155323595) (lf 864786791201767470) (lf 130306155323595) (lf 130306155323595)) (node (lf 1621357445551784008) (lf 82472499068936) (lf 1621357445551784008) (lf 1621357445551784008))) (node (node (lf 3288457225) (lf 3506559) (lf 3288457225) (lf 3288457225)) (node (lf 31339638464533) (lf 123156845821996) (lf 31339638464533) (lf 31339638464533)) (node (lf 134704738771155) (lf 963882476215320652) (lf 134704738771155) (lf 134704738771155)) (node (lf 62129856946257) (lf 8707655913298387664908) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 12684861589) (lf 1008892084880957468) (lf 12684861589) (lf 12684861589)) (node (lf 499755) (lf 13691240524) (lf 499755) (lf 499755)) (node (lf 778323) (lf 1130504670935449612) (lf 778323) (lf 778323)) (node (lf 13798732086116386390070) (lf 8781623034677966864398) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 12416508069) (lf 954862082686738484) (lf 12416508069) (lf 12416508069)) (node (lf 12953575609) (lf 783713205037154334) (lf 12953575609) (lf 12953575609)) (node (lf 123709890961617) (lf 1130517866820010022) (lf 123709890961617) (lf 123709890961617)) (node (lf 3482023) (lf 96768163708966) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1188989884648439812) (lf 3375445) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 96218744414351) (lf 131949851967555) (lf 96218744414351) (lf 96218744414351)) (node (lf 61028331806735) (lf 9298167915131978907694) (lf 61028331806735) (lf 61028331806735)) (node (lf 16040960235) (lf 134149546344456) (lf 16040960235) (lf 16040960235))) (node (node (lf 12013723795) (lf 13087801408) (lf 12013723795) (lf 12013723795)) (node (lf 134702591025317) (lf 138550143057966) (lf 134702591025317) (lf 134702591025317)) (node (lf 103366625961301253300994070) (lf 1135039055815114830) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 132507192107217) (lf 8707754992490189996044) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 12819095695) (lf 900827138461597726) (lf 12819095695) (lf 12819095695)) (node (lf 1466539) (lf 16644751446) (lf 1466539) (lf 1466539)) (node (lf 1728667) (lf 675618017685717006) (lf 1728667) (lf 1728667)) (node (lf 136905775554777) (lf 118757188632596) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 15637881009) (lf 918841539252813888) (lf 15637881009) (lf 15637881009)) (node (lf 98531217821732469624815622) (lf 1008893186406088734) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1892547) (lf 12349300792) (lf 1892547) (lf 1892547)) (node (lf 3391773) (lf 118759067680816) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 1204359) (lf 3375405) (lf 118760544075846) (lf 1204359)) (node (lf 26941055131685) (lf 963880284506996808) (lf 26941055131685) (lf 26941055131685)) (node (lf 119311039013063) (lf 900814488709169196) (lf 119311039013063) (lf 119311039013063)) (node (lf 1099008067021611172) (lf 1130517868967493702) (lf 1099008067021611172) (lf 1099008067021611172))) (node (node (lf 112711552835723) (lf 3342691) (lf 112711552835723) (lf 112711552835723)) (node (lf 11216124835161333678124) (lf 123155772080156) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 7583965261) (lf 100064014483510) (lf 7583965261) (lf 7583965261)) (node (lf 139104396091597) (lf 6051198665889813790732) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 47830836371475) (lf 2031779) (lf 47830836371475) (lf 47830836371475)) (node (lf 93696104730989123407855638) (lf 16644489270) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9076770979996205891734) (lf 698134917183275016) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16309182643) (lf 8781388847497343172622) (lf 16309182643) (lf 16309182643))) (node (node (lf 10773348923200854310916) (lf 864785697394393132) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 12953559197) (lf 9297942725255005323292) (lf 12953559197) (lf 12953559197)) (node (lf 16980353237) (lf 1130494775867523092) (lf 16980353237) (lf 16980353237)) (node (lf 2072701) (lf 114359276273686) (lf 2072701) (lf 2072701)))) (node (node (node (lf 10000343173) (lf 3424567) (lf 135255500439656) (lf 10000343173)) (node (lf 130304007577765) (lf 1135019264605519939) (lf 130304007577765) (lf 130304007577765)) (node (lf 5302231115) (lf 1080958477025542188) (lf 5302231115) (lf 5302231115)) (node (lf 16040911015) (lf 6493884492663606050824) (lf 16040911015) (lf 16040911015))) (node (node (lf 43433863667727) (lf 3219847) (lf 43433863667727) (lf 43433863667727)) (node (lf 12282405043) (lf 16644292638) (lf 12282405043) (lf 12282405043)) (node (lf 5839167571) (lf 7896161332227578953792) (lf 5839167571) (lf 5839167571)) (node (lf 69826438094895) (lf 8560027917512914272268) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 221195) (lf 810737553593761820) (lf 221195) (lf 221195)) (node (lf 171528109367350) (lf 123158724870216) (lf 171528109367350) (lf 171528109367350)) (node (lf 123709622493385) (lf 1130538755527983112) (lf 123709622493385) (lf 123709622493385)) (node (lf 139104664461525) (lf 108861181181966) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 10847144912192639614982) (lf 94566456254508) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 4228243487) (lf 963856090620674076) (lf 4228243487) (lf 4228243487)) (node (lf 8523603999) (lf 747687708499165220) (lf 8523603999) (lf 8523603999)) (node (lf 8523620417) (lf 96768029491236) (lf 8523620417) (lf 8523620417)))) (node (node (node (lf 4765048839) (lf 3293511) (lf 9076870055333542608976) (lf 4765048839)) (node (lf 61026049810471) (lf 1080987066810892384) (lf 61026049810471) (lf 61026049810471)) (node (lf 121510062301325) (lf 7822338317239982850094) (lf 121510062301325) (lf 121510062301325)) (node (lf 136904835915977) (lf 7305658325498614562824) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 5435924489) (lf 10940039198) (lf 5435924489) (lf 5435924489)) (node (lf 93089501971846011145191444) (lf 11543756844) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1098999269854716114) (lf 1117009269511323724) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 62129856913457) (lf 7305739392490930634764) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 14832607389) (lf 136350381867036) (lf 14832607389) (lf 14832607389)) (node (lf 1007679) (lf 16107044942) (lf 1007679) (lf 1007679)) (node (lf 104576584825608356753915930) (lf 891797947766325260) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 136905775538391) (lf 6124994653782087483412) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 11879637129) (lf 1135006073083625524) (lf 11879637129) (lf 11879637129)) (node (lf 12953526449) (lf 7896125284738862252062) (lf 12953526449) (lf 12953526449)) (node (lf 1013431976714764496) (lf 1130534359494672422) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3293449) (lf 118758396592166) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1006739467) (lf 3539285) (lf 1006739467) (lf 1006739467)) (node (lf 131403384938639) (lf 16644333694) (lf 131403384938639) (lf 131403384938639)) (node (lf 100949364644900102929465358) (lf 1135002772065714222) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 9224444023324234301610) (lf 8560181037701221892104) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1220629) (lf 13691543628) (lf 1220629) (lf 1220629)) (node (lf 6936804533563976614036) (lf 109963242962996) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 103367511432038389123694614) (lf 1117015867118059604) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 132507057856721) (lf 8560262104693537964044) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 15100797085) (lf 954849988058832926) (lf 15100797085) (lf 15100797085)) (node (lf 2056363) (lf 16644833376) (lf 2056363) (lf 2056363)) (node (lf 1810525) (lf 10403037198) (lf 1810525) (lf 1810525)) (node (lf 136905775325369) (lf 8781695095570539806740) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1044936280432230564) (lf 1008911880586788928) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 1035945575462789314) (lf 7379481350381815316524) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1925283) (lf 1130534360702631992) (lf 1925283) (lf 1925283)) (node (lf 3522845) (lf 134152230699056) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1335435) (lf 3522861) (lf 135253218738246) (lf 1335435)) (node (lf 26941055082509) (lf 1135017070347386952) (lf 26941055082509) (lf 26941055082509)) (node (lf 119310502125705) (lf 1117004869317263404) (lf 119310502125705) (lf 119310502125705)) (node (lf 7047274567) (lf 1130534361642156102) (lf 7047274567) (lf 7047274567))) (node (node (lf 112711552966797) (lf 3260777) (lf 112711552966797) (lf 112711552966797)) (node (lf 12953460911) (lf 10470015004) (lf 12953460911) (lf 12953460911)) (node (lf 7584096337) (lf 9298167919530025418806) (lf 7584096337) (lf 7584096337)) (node (lf 139104127590573) (lf 81373255860236) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 118208171532435) (lf 16912449603) (lf 118208171532435) (lf 118208171532435)) (node (lf 101717107859607) (lf 112163071557696) (lf 101717107859607) (lf 101717107859607)) (node (lf 53332287348821) (lf 792718755695558664) (lf 53332287348821) (lf 53332287348821)) (node (lf 139104933028083) (lf 7305658328797149446158) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 15369347237) (lf 918841537910636588) (lf 15369347237) (lf 15369347237)) (node (lf 16980091061) (lf 7896071240443822080028) (lf 16980091061) (lf 16980091061)) (node (lf 16980353181) (lf 1130537656821645332) (lf 16980353181) (lf 16980353181)) (node (lf 1139548161054703836) (lf 135249997512726) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 11074183301) (lf 3359035) (lf 8560226107782356140102) (lf 11074183301)) (node (lf 6936768500368374268044) (lf 116553870327875) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1679437) (lf 8264952088618760306734) (lf 1679437) (lf 1679437)) (node (lf 9076870068535266164902) (lf 6124958618387998687240) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 783713206178758790) (lf 3473789) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 16308953267) (lf 98967589650476) (lf 16308953267) (lf 16308953267)) (node (lf 16309215443) (lf 1117010368217661504) (lf 16309215443) (lf 16309215443)) (node (lf 1080995317913796782) (lf 7674593209172499939340) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 1269899) (lf 900805692213452828) (lf 1269899) (lf 1269899)) (node (lf 136902151184567) (lf 13422805064) (lf 136902151184567) (lf 136902151184567)) (node (lf 1008925627905638600) (lf 698140415009931276) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 9298276040563618382004) (lf 129751902421006) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 12282290311) (lf 1008901984982138926) (lf 12282290311) (lf 12282290311)) (node (lf 12953575599) (lf 1135043456009207836) (lf 12953575599) (lf 12953575599)) (node (lf 123160269340830) (lf 1130512369127571492) (lf 123160269340830) (lf 123160269340830)) (node (lf 7584096321) (lf 101166076067876) (lf 7584096321) (lf 7584096321)))) (node (node (node (lf 13355786375) (lf 3457357) (lf 13355786375) (lf 13355786375)) (node (lf 91277957943850287122169894) (lf 1135030262339436640) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 990906280989769868) (lf 1135002771931119662) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 16175145189) (lf 101164197019656) (lf 16175145189) (lf 16175145189))) (node (node (lf 1225023080049508360) (lf 13087637548) (lf 1225023080049508360) (lf 1225023080049508360)) (node (lf 101716973740197) (lf 109962840309806) (lf 101716973740197) (lf 101716973740197)) (node (lf 1098999269854716052) (lf 8855446073854818779212) (lf 1098999269854716052) (lf 1098999269854716052)) (node (lf 62129722695729) (lf 114358605185036) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 10551816850382935736334) (lf 1134992876326379548) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1548467) (lf 117661971955796) (lf 1548467) (lf 1548467)) (node (lf 2056413) (lf 1044920335097200652) (lf 2056413) (lf 2056413)) (node (lf 136905775308983) (lf 6125057704176870785044) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 15637733513) (lf 963877534855512118) (lf 15637733513) (lf 15637733513)) (node (lf 680003) (lf 1134993975838097438) (lf 680003) (lf 680003)) (node (lf 106994141370981130044981282) (lf 891809493645049904) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3375377) (lf 7969885243834116915238) (lf 3375377) (lf 3375377)))) (node (node (node (lf 13624254603) (lf 3277145) (lf 13624254603) (lf 13624254603)) (node (lf 8781505959783715651726) (lf 138551552360572) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 53331750412365) (lf 1135006070466002996) (lf 53331750412365) (lf 53331750412365)) (node (lf 62129722466349) (lf 5460875833932270125068) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 10182981059645083369476) (lf 639043) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 9002857885867424645268) (lf 117659824472116) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 135804250415303) (lf 1135023662786642004) (lf 135804250415303) (lf 135804250415303)) (node (lf 1085498367919587536) (lf 6124994650483552600078) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 15033680028) (lf 1080971123556745246) (lf 15033680028) (lf 15033680028)) (node (lf 4362575925) (lf 138554572243056) (lf 4362575925) (lf 4362575925)) (node (lf 6510321693) (lf 936833944174329870) (lf 6510321693) (lf 6510321693)) (node (lf 136904835801273) (lf 9002749780780306956310) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 1044936280432214152) (lf 1080971125838446656) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 1035945575395639430) (lf 8855220876281263800364) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1876069) (lf 16845946950) (lf 1876069) (lf 1876069)) (node (lf 3473695) (lf 8707800048277673082928) (lf 3473695) (lf 3473695)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3260709) (lf 118759604551736) (lf 77978150488493595035746308)) (node (lf 11745468587) (lf 1135012667535679552) (lf 11745468587) (lf 11745468587)) (node (lf 57730333745223) (lf 7379562415175108132908) (lf 57730333745223) (lf 57730333745223)) (node (lf 7852564517) (lf 16846225512) (lf 7852564517) (lf 7852564517))) (node (node (lf 3020005381) (lf 3318163) (lf 3020005381) (lf 3020005381)) (node (lf 3288719405) (lf 100066027552796) (lf 3288719405) (lf 3288719405)) (node (lf 62128917192783) (lf 1008905281033994292) (lf 62128917192783) (lf 62128917192783)) (node (lf 132507057873069) (lf 6789041407241773760524) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 117110136348821) (lf 15033172003) (lf 117110136348821) (lf 117110136348821)) (node (lf 65424767508503) (lf 12080627764) (lf 65424767508503) (lf 65424767508503)) (node (lf 135804116164759) (lf 136353804173398) (lf 135804116164759) (lf 135804116164759)) (node (lf 1990771) (lf 7674521152677973508110) (lf 1990771) (lf 1990771))) (node (node (lf 319523) (lf 1134993975838007326) (lf 319523) (lf 319523)) (node (lf 4094074909) (lf 7895918118056491204636) (lf 4094074909) (lf 4094074909)) (node (lf 6241755165) (lf 1071941932995690510) (lf 6241755165) (lf 6241755165)) (node (lf 1121531562716496056) (lf 96767089967126) (lf 1121531562716496056) (lf 1121531562716496056)))) (node (node (node (lf 1089541) (lf 3522863) (lf 134154378182736) (lf 1089541)) (node (lf 90673421238059478307651620) (lf 954875276826345539) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1044953874766045382) (lf 963864886713696300) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 7986798631) (lf 1130534363923857512) (lf 7986798631) (lf 7986798631))) (node (node (lf 7527046286980775231620) (lf 3482023) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 132504104607917) (lf 105563719991326) (lf 132504104607917) (lf 132504104607917)) (node (lf 132506252353737) (lf 1135007170112225334) (lf 132506252353737) (lf 132506252353737)) (node (lf 8855504637150434525356) (lf 8781316788803793485836) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 963857191810515078) (lf 734173611149213724) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 9076653869361651925142) (lf 131954281152576) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1549291054346977352) (lf 891797947497889800) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 134706483601589) (lf 8781442890692871716878) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 125906229436549) (lf 1080958479508570156) (lf 125906229436549) (lf 125906229436549)) (node (lf 4362592311) (lf 8265060165114212745244) (lf 4362592311) (lf 4362592311)) (node (lf 8523620447) (lf 1130504671606538262) (lf 8523620447) (lf 8523620447)) (node (lf 8523800687) (lf 8781541974282720559126) (lf 8523800687) (lf 8523800687)))) (node (node (node (lf 2617319431) (lf 3350935) (lf 8560262142076933308496) (lf 2617319431)) (node (lf 8707709976289488437388) (lf 138551552344142) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 100344827939109294114947084) (lf 9297978763947629002798) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 13282160193960349040712) (lf 7969633025762309292040) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 1006739465) (lf 3408255) (lf 1006739465) (lf 1006739465)) (node (lf 31339638579221) (lf 11543363628) (lf 31339638579221) (lf 31339638579221)) (node (lf 12544308438262711230546) (lf 1135017065582280776) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 1974385) (lf 7305703363693911605260) (lf 1974385) (lf 1974385))) (node (node (lf 10478164998020038606860) (lf 107212853329948) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 16711688377) (lf 131955086458956) (lf 16711688377) (lf 16711688377)) (node (lf 778333) (lf 792710508485935116) (lf 778333) (lf 778333)) (node (lf 69826975260727) (lf 7969930266636251168782) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 127005338427527) (lf 1135002774548742190) (lf 127005338427527) (lf 127005338427527)) (node (lf 1581121) (lf 7895990176750040891422) (lf 1581121) (lf 1581121)) (node (lf 123710025179345) (lf 16845684774) (lf 123710025179345) (lf 123710025179345)) (node (lf 3293443) (lf 130852890460196) (lf 3293443) (lf 3293443)))) (node (node (node (lf 13356032135) (lf 3457359) (lf 13356032135) (lf 13356032135)) (node (lf 131403519221927) (lf 1135039058432458864) (lf 131403519221927) (lf 131403519221927)) (node (lf 61028331806795) (lf 963865986225324078) (lf 61028331806795) (lf 61028331806795)) (node (lf 16175145161) (lf 127552476479496) (lf 16175145161) (lf 16175145161))) (node (node (lf 10134659219) (lf 12214362166) (lf 10134659219) (lf 10134659219)) (node (lf 103916265447573) (lf 123156980039726) (lf 103916265447573) (lf 103916265447573)) (node (lf 65426915254295) (lf 117656200593486) (lf 65426915254295) (lf 65426915254295)) (node (lf 7583965233) (lf 7674737324360576057356) (lf 7583965233) (lf 7583965233))) (node (node (lf 10671546511) (lf 864780749256523806) (lf 10671546511) (lf 10671546511)) (node (lf 1564843) (lf 14228111444) (lf 1564843) (lf 1564843)) (node (lf 1826971) (lf 1130538755796418572) (lf 1826971) (lf 1826971)) (node (lf 1117028512710705334) (lf 8781442893991406600212) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 15637880997) (lf 900827140743299136) (lf 15637880997) (lf 15637880997)) (node (lf 47834058006599) (lf 963857190132301854) (lf 47834058006599) (lf 47834058006599)) (node (lf 1876131) (lf 1130531061630828592) (lf 1876131) (lf 1876131)) (node (lf 3277077) (lf 8707691961886615994416) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 1335429) (lf 3260711) (lf 8781541992974418231352) (lf 1335429)) (node (lf 15772016811) (lf 109956397858883) (lf 15772016811) (lf 15772016811)) (node (lf 48933703852041) (lf 8855301941074556616748) (lf 48933703852041) (lf 48933703852041)) (node (lf 16443613413) (lf 16846323828) (lf 16443613413) (lf 16443613413))) (node (node (lf 42334217805837) (lf 3490145) (lf 42334217805837) (lf 42334217805837)) (node (lf 4362477613) (lf 10469621788) (lf 4362477613) (lf 4362477613)) (node (lf 5436448841) (lf 8265060179407863906358) (lf 5436448841) (lf 5436448841)) (node (lf 139104396091621) (lf 7969633027961332547596) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 954862087049461892) (lf 16107462768) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 65424633159703) (lf 117659958689846) (lf 65424633159703) (lf 65424633159703)) (node (lf 9076798002144061571270) (lf 136354475262048) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16443662515) (lf 6493992582353198022670) (lf 16443662515) (lf 16443662515))) (node (node (lf 1466531) (lf 107212987940894) (lf 1466531) (lf 1466531)) (node (lf 8389107741) (lf 1116987276057215004) (lf 8389107741) (lf 8389107741)) (node (lf 16980386013) (lf 1130485979774369812) (lf 16980386013) (lf 16980386013)) (node (lf 2072827) (lf 101165136543766) (lf 2072827) (lf 2072827)))) (node (node (node (lf 2483134469) (lf 3424565) (lf 129757942218856) (lf 2483134469)) (node (lf 90673421238059478307602444) (lf 1080976073842098252) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 8560262142083443769480) (lf 1008900882987483180) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15638257863) (lf 1130538762775740532) (lf 15638257863) (lf 15638257863))) (node (node (lf 3154370575) (lf 3342711) (lf 3154370575) (lf 3154370575)) (node (lf 3691421747) (lf 117658348077086) (lf 3691421747) (lf 3691421747)) (node (lf 131956429430984) (lf 963875879145553984) (lf 131956429430984) (lf 131956429430984)) (node (lf 69826572574767) (lf 6125057699778824273932) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 7896026205551422750854) (lf 774704902311346204) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1515577) (lf 13422411848) (lf 1515577) (lf 1515577)) (node (lf 123709622509769) (lf 1130531058946473992) (lf 123709622509769) (lf 123709622509769)) (node (lf 136905641205973) (lf 7674674275065304383502) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 10846928735012479320070) (lf 1135001675037114412) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 4228309039) (lf 1134992876326469660) (lf 4228309039) (lf 4228309039)) (node (lf 6376054815) (lf 1130531059885998102) (lf 6376054815) (lf 6376054815)) (node (lf 8523849793) (lf 9002758795676143108132) (lf 8523849793) (lf 8523849793)))) (node (node (node (lf 4764852231) (lf 3506497) (lf 8781695128555888640080) (lf 4764852231)) (node (lf 26941189316623) (lf 136353670520916) (lf 26941189316623) (lf 26941189316623)) (node (lf 114912724082829) (lf 7896071250339426730030) (lf 114912724082829) (lf 114912724082829)) (node (lf 136905372803303) (lf 7305586267904576503816) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 5435940873) (lf 3539327) (lf 5435940873) (lf 5435940873)) (node (lf 64325255864357) (lf 131952938975276) (lf 64325255864357) (lf 64325255864357)) (node (lf 134704470319253) (lf 1008918473160114252) (lf 134704470319253) (lf 134704470319253)) (node (lf 62129856946225) (lf 8781442889593360089100) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 14832345237) (lf 1080953531236483100) (lf 14832345237) (lf 14832345237)) (node (lf 499739) (lf 14227767374) (lf 499739) (lf 499739)) (node (lf 778315) (lf 9395462156) (lf 778315) (lf 778315)) (node (lf 13798732086116386258998) (lf 8781695092272004923406) (lf 13798732086116386258998) (lf 13798732086116386258998))) (node (node (lf 11208532105) (lf 1008905283517022260) (lf 11208532105) (lf 11208532105)) (node (lf 12953575601) (lf 1116991674238009374) (lf 12953575601) (lf 12953575601)) (node (lf 15101305049) (lf 1130522264866586662) (lf 15101305049) (lf 15101305049)) (node (lf 3514795) (lf 7674638259462424887334) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13490004103) (lf 3391829) (lf 13490004103) (lf 13490004103)) (node (lf 131403384971431) (lf 131954482593904) (lf 131403384971431) (lf 131403384971431)) (node (lf 61028197523471) (lf 1008901982499110958) (lf 61028197523471) (lf 61028197523471)) (node (lf 15906726091) (lf 135249057988616) (lf 15906726091) (lf 15906726091))) (node (node (lf 14161207443) (lf 13423108168) (lf 14161207443) (lf 14161207443)) (node (lf 134702591025301) (lf 11677974574) (lf 134702591025301) (lf 134702591025301)) (node (lf 103367511432038939215151126) (lf 131949851967566) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 132507192107185) (lf 8560226075896518934540) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 14966579343) (lf 918821190502998046) (lf 14966579343) (lf 14966579343)) (node (lf 1466523) (lf 138552827412566) (lf 1466523) (lf 1466523)) (node (lf 2056395) (lf 1130494775464869902) (lf 2056395) (lf 2056395)) (node (lf 136905775554745) (lf 127553281785876) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 15637815433) (lf 105564055650368) (lf 15637815433) (lf 15637815433)) (node (lf 127008023060679) (lf 1135043456143425566) (lf 127008023060679) (lf 127008023060679)) (node (lf 1892515) (lf 16845832248) (lf 1892515) (lf 1892515)) (node (lf 3440925) (lf 127555160834096) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 1335431) (lf 3391789) (lf 127556637229126) (lf 1335431)) (node (lf 59926672416811) (lf 1080973874818842696) (lf 59926672416811) (lf 59926672416811)) (node (lf 128107132035271) (lf 1117002670293975084) (lf 128107132035271) (lf 128107132035271)) (node (lf 1892455) (lf 1130531063107223622) (lf 1892455) (lf 1892455))) (node (node (lf 95118293049477) (lf 3178857) (lf 95118293049477) (lf 95118293049477)) (node (lf 11879702701) (lf 131951865233436) (lf 11879702701) (lf 11879702701)) (node (lf 62128917192777) (lf 1117010367546572854) (lf 62128917192777) (lf 62128917192777)) (node (lf 139104396091565) (lf 6124985642184786214924) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 47832447049751) (lf 2031683) (lf 47832447049751) (lf 47832447049751)) (node (lf 93696104730988573316399126) (lf 138550679928886) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 9076798002144061472918) (lf 698136016694919176) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 9224480056519836713138) (lf 6494001589552452780046) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10773348927598900822020) (lf 900827139401121836) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 16980123837) (lf 783712105525526556) (lf 16980123837) (lf 16980123837)) (node (lf 14832803997) (lf 1130504671472320532) (lf 14832803997) (lf 14832803997)) (node (lf 8389566573) (lf 118757322850326) (lf 8389566573) (lf 8389566573)))) (node (node (node (lf 11074084997) (lf 3178809) (lf 134156257230956) (lf 11074084997)) (node (lf 130304007577741) (lf 1135019269370642508) (lf 130304007577741) (lf 130304007577741)) (node (lf 15772262603) (lf 1135043457082949676) (lf 15772262603) (lf 15772262603)) (node (lf 16577781959) (lf 76974940848136) (lf 16577781959) (lf 16577781959))) (node (node (lf 81605370723245044522893318) (lf 3391869) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 12148170899) (lf 138549069316126) (lf 12148170899) (lf 12148170899)) (node (lf 14430150867) (lf 1117009268706017344) (lf 14430150867) (lf 14430150867)) (node (lf 132507192090799) (lf 9002749775282748817420) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1286299) (lf 864780749122306076) (lf 1286299) (lf 1286299)) (node (lf 106115288719541) (lf 131954818023496) (lf 106115288719541) (lf 106115288719541)) (node (lf 136904298930389) (lf 698136016963354636) (lf 136904298930389) (lf 136904298930389)) (node (lf 139104664330421) (lf 114358739402766) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 12282355879) (lf 864786796906020910) (lf 12282355879) (lf 12282355879)) (node (lf 8523341871) (lf 1117015863359963164) (lf 8523341871) (lf 8523341871)) (node (lf 15101321431) (lf 1130494776941264932) (lf 15101321431) (lf 15101321431)) (node (lf 8389533793) (lf 7305703376888051138596) (lf 8389533793) (lf 8389533793)))) (node (node (node (lf 9597689991) (lf 3342663) (lf 9597689991) (lf 9597689991)) (node (lf 61027123585063) (lf 1080987068958376032) (lf 61027123585063) (lf 61027123585063)) (node (lf 130306155323533) (lf 8265060175009817395246) (lf 130306155323533) (lf 130306155323533)) (node (lf 16712016103) (lf 6789194527430081380360) (lf 16712016103) (lf 16712016103))) (node (node (lf 5436219405) (lf 10603749406) (lf 5436219405) (lf 5436219405)) (node (lf 93091568025198314593337364) (lf 98967723868206) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 990910679573217428) (lf 954875279644983372) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 7584211025) (lf 7674674273965792755724) (lf 7584211025) (lf 7584211025))) (node (node (lf 121506572181645) (lf 136349911375900) (lf 121506572181645) (lf 121506572181645)) (node (lf 417835) (lf 2031694) (lf 417835) (lf 417835)) (node (lf 1827037) (lf 936833944040112140) (lf 1827037) (lf 1827037)) (node (lf 136905775538359) (lf 82473304375316) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 15637815463) (lf 98966986276916) (lf 15637815463) (lf 15637815463)) (node (lf 869299194305118384) (lf 1117004868377739294) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 843877) (lf 1130538757541249062) (lf 843877) (lf 843877)) (node (lf 3326217) (lf 127554489745446) (lf 3326217) (lf 3326217)))) (node (node (node (lf 80396297311661228071944203) (lf 3359063) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 7010555477762724118670) (lf 16644595838) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 100949364644900102929432590) (lf 8264961099116549947444) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1941613) (lf 7969930263337716285448) (lf 1941613) (lf 1941613))) (node (node (lf 29139004465171) (lf 13690830915) (lf 29139004465171) (lf 29139004465171)) (node (lf 9002857885867424759972) (lf 112162266251316) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 119311441748167) (lf 1008922873220038740) (lf 119311441748167) (lf 119311441748167)) (node (lf 132507057856689) (lf 8707908114877520871436) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 15101075615) (lf 963857187447791646) (lf 15101075615) (lf 15101075615)) (node (lf 2056347) (lf 138553498501216) (lf 2056347) (lf 2056347)) (node (lf 6510321749) (lf 16845488142) (lf 6510321749) (lf 6510321749)) (node (lf 136905641238745) (lf 6125057705276382412822) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 1044931881714614408) (lf 1008913531800387648) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 963880284776317062) (lf 783720898397323308) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1990851) (lf 1130537659237564472) (lf 1990851) (lf 1990851)) (node (lf 3359007) (lf 135251742343216) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1597579) (lf 3359023) (lf 118761215164496) (lf 1597579)) (node (lf 59926672416805) (lf 109959619084355) (lf 59926672416805) (lf 59926672416805)) (node (lf 128107668971721) (lf 1135001672419491884) (lf 128107668971721) (lf 128107668971721)) (node (lf 7047274535) (lf 1130538759688732742) (lf 7047274535) (lf 7047274535))) (node (node (lf 774704907278172292) (lf 3309929) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 16174686383) (lf 94568603549726) (lf 16174686383) (lf 16174686383)) (node (lf 101553901350691461298487368) (lf 1008906380545622070) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 130307497500845) (lf 7305577262904345001996) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 100615985488007) (lf 16913031292) (lf 100615985488007) (lf 100615985488007)) (node (lf 100617327796375) (lf 12885540928) (lf 100617327796375) (lf 100617327796375)) (node (lf 48934106603593) (lf 1130500272620437512) (lf 48934106603593) (lf 48934106603593)) (node (lf 136905641320661) (lf 7674593210272011567118) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 12148056197) (lf 107213927071788) (lf 12148056197) (lf 12148056197)) (node (lf 12684992669) (lf 1116998271173656604) (lf 12684992669) (lf 12684992669)) (node (lf 9298167940976408625308) (lf 1130538756333289492) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 1139548161054703804) (lf 7674737329858134196246) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 738671712145571973) (lf 3391803) (lf 8781587036667273412678) (lf 738671712145571973)) (node (lf 8707709976289488486564) (lf 131954482479182) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 59928820162573) (lf 7379517380278345973806) (lf 59928820162573) (lf 59928820162573)) (node (lf 1908841) (lf 6493893499862860808200) (lf 1908841) (lf 1908841))) (node (node (lf 86871016292486) (lf 3506557) (lf 86871016292486) (lf 86871016292486)) (node (lf 16308920467) (lf 100067101294636) (lf 16308920467) (lf 16308920467)) (node (lf 14430134419) (lf 963875881829974080) (lf 14430134419) (lf 14430134419)) (node (lf 1080995317913796782) (lf 7969741114352389636108) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 1286173) (lf 918823944650850332) (lf 1286173) (lf 1286173)) (node (lf 16711622839) (lf 13690847308) (lf 16711622839) (lf 16711622839)) (node (lf 1117015867454570708) (lf 738675560435449868) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 9150688575524852891828) (lf 130851414065166) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 15503646887) (lf 1008913530592428078) (lf 15503646887) (lf 15503646887)) (node (lf 12953575583) (lf 136349911859228) (lf 12953575583) (lf 12953575583)) (node (lf 1843297) (lf 1130533259848810532) (lf 1843297) (lf 1843297)) (node (lf 3187075) (lf 108862657576996) (lf 3187075) (lf 3187075)))) (node (node (node (lf 10134610055) (lf 3490125) (lf 10134610055) (lf 10134610055)) (node (lf 91277957943850287122169870) (lf 1135030264486920288) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1062963875027697804) (lf 95665967972398) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 136904835899593) (lf 7674674271766769500168) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 1225023082331226124) (lf 11678277678) (lf 1225023082331226124) (lf 1225023082331226124)) (node (lf 134702591025331) (lf 112161863598126) (lf 134702591025331) (lf 134702591025331)) (node (lf 1761367) (lf 1008918475173527628) (lf 1761367) (lf 1761367)) (node (lf 7584194609) (lf 118756651761676) (lf 7584194609) (lf 7584194609))) (node (node (lf 10551960965571011592206) (lf 1135014318951071772) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1548459) (lf 123159530176596) (lf 1548459) (lf 1548459)) (node (lf 1810587) (lf 1130531059214909452) (lf 1810587) (lf 1810587)) (node (lf 135805995245751) (lf 9002758786880050085908) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 12416589989) (lf 1080971125167358006) (lf 12416589989) (lf 12416589989)) (node (lf 1630403) (lf 86869874950174) (lf 1630403) (lf 1630403)) (node (lf 1892581) (lf 1130512369932877872) (lf 1892581) (lf 1892581)) (node (lf 3408145) (lf 8781587019075087368230) (lf 3408145) (lf 3408145)))) (node (node (node (lf 11476787339) (lf 3359067) (lf 11476787339) (lf 11476787339)) (node (lf 8781505959783715618958) (lf 86871887822876) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 62127843434573) (lf 98964502855732) (lf 62127843434573) (lf 62127843434573)) (node (lf 68726792429613) (lf 5534662810227242549260) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 99516339626131) (lf 1597518) (lf 99516339626131) (lf 99516339626131)) (node (lf 1499191) (lf 123157382692916) (lf 1499191) (lf 1499191)) (node (lf 119311441649815) (lf 8855446079352376918102) (lf 119311441649815) (lf 119311441649815)) (node (lf 1085498367919587504) (lf 6493929531958414721038) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 123158188507292) (lf 136350381883422) (lf 123158188507292) (lf 123158188507292)) (node (lf 4362575917) (lf 16107159664) (lf 4362575917) (lf 4362575917)) (node (lf 6241820749) (lf 1130517865209397262) (lf 6241820749) (lf 6241820749)) (node (lf 1121531563521933528) (lf 9076536757075279380502) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 1400875) (lf 136352328081472) (lf 1400875) (lf 1400875)) (node (lf 1646665) (lf 9297942734051098345516) (lf 1646665) (lf 1646665)) (node (lf 7315726437) (lf 13959913552) (lf 7315726437) (lf 7315726437)) (node (lf 3490079) (lf 8781587024572645507120) (lf 3490079) (lf 3490079)))))))
set_option maxRecDepth 524288 in
private def p28546 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c3e187c080d719cc21d404380ca0f7c286863707f9001630181948003055402280c50092011c7c180d31f12010c782826503ae3e8c0b68fa70c6a072c7bd86030002001406a8f9f0de61afc3368fa50446065440287c3113201ac36d864c82db055402280c50092011c7c180d31f12075c7d1861902aa01140628049008e3e0c0698f8900863c1413281d71f4603547cf8f2b00d6001400081cb03a63dec7c886030c92226444e87c30f8a201441d8195066a084c11183c705561be47d240c582aa03540228f9502aa01140238f81063a0554022804310ce099c0628efb1e19031643380410c76010c0228155063a099c0e981cb03ae42dc1ef8f2b01aa01ac02483fd21c20314060841502da05bc005801b1e063e3c2858f989e071d143ae8aeb16ae2e0c3c685b1076e11dc83587a88a17137c78d8f791f3a3d5c30d850b059a0cca77dc6f30d81099e13282671e190c764338f0303a6072c0eb81551e5601ac0228043000a000418e8f091df63c0430c86030c92226444e87c30f8a201441d8195066a084c11183c705561be4785431d90ce074c0aa80451f1e010478180c10036002c31d90e1082a0f7c1fe88670396075c0aa8045063a3e6278dc3270a260ad425b810e863b137c0aa806b008a3e5c30c8f1b1ef2180c87b86490586227418e810e9e373d5c87f8f789e0706dc0aa80d31e05219e0aa80d3008a3e1a0aac15510ce011c0248fd090cf0554024804310ce3cd26e5c6390f0d219e020886691531864368864a90cf43c40db90d28f7f0e540be450b906e20ec3df87c5115222743a885d90c91055606980d5008e010c020815510ce3f3c78f850b1b8b059c093887d803602fa285cdcd1b961414285816721e243942b9829d030216440bd486790ce011c02181551e35219e0aa80d3008e01040b390f121de427405f90e50036049c285850d0a0a21f4433857290fb37146e88dd704d637543d386d1053e2dfa433c16721e2055406980470ba206040be859b095a0a847e64839857a0de218fc2b5064909ce0b3831f01790556139815501aa010c8788f3684e706dc1394525916a20e2139c27302aa0354021804121f642da18fc01b024d0c7626187c510fa1492139c0d50086034c0aa8f2521e206dc0aa80d301aa010c02090dc82ab18ec1ef804107fa143427f815501aa01140248043008243bc13990b7063a048c3c38b5715d62ad409985b302be1ff4453886708ee1ad45c142739e5606dc14e829f16262c24136c7b31631055606980431e4618ec1ef80d3008601040b390f121ca436c1fe826d04e6142c2828ddb0ae61744869831f02aa05f2881c89d2203228c41d43f787be0fda795c0d3008a01247958f9305fe01140238f811e0701140218041216e3c0c7c350fd896e15ca795cf2b0092010c87e8f34a1ff0b3487b50fd85fe010486950f7800a000430c860321ed3cae023804300823cac17f90b721e23c6a795c2ff008e010c0208f2b21a63c6a795c2ff01a6035402180411e56437487dc2651e6d43768698f249e570bfc02080d30086434c79181d71e760bfc020863b008601ac06990d31e46074c0e5829f053a099c1ef8005000243741fe84df1e723cfc7958f110c32180c3248899113a1f0c3e2880510fa065c293833121f32cb43d88b269b0f36246c38572a1ef19240cb90f5916a2262879c167024a006c05e48b5916a2012878c167018505560aa8378a1bb174c20a90dc87ef13fc20a83f6a1df105c876c62f21c143ae3d98ad4a1d300f4179810ea1a7059c8694083827a020a873c8a310f9439604080bea1c70f7c1fb50e187be0fe286fc6330c7609e2867c3df219d437614f84ae98671ec43d68c32a1b742746b850d986be09f2097c01b025d43161de83d68fef43143fb50d788e643563e687fca1a702fc00d8124a0d741ac43350d18cda1aea781c2651e05433e31d83f8a19b062c0e450cb87220f5a864c0e70249431e5538175151143164628888820304140808024a187164c26b50c196fe1edc5c250bf87be0ff285ec17702f229fa85dc3df0c760ff285cc7b716b142de0c5863b039142968528ab8a16b0d1c5c14863918a218a3f3c8a30fcd42ce2c6845ca163163c1ce90af8f1e1e8a43bc8c510ed42b63f1888a8f9b1f34433487b9116205e45c88168f971f2c43d50ab853a0f5a854cab9214f2cb4852c1731539428e14e83932105428641788b10fdd427e1a386690f0d427609c813d017d426e33686a4a13311342b95097840e09e284ac62d0cd5424e103869f033a08fa848c5df0ec5423e2f585f10d7542362ef85e10d75422e82e88bea11318c43b148a58f9a2292843c36d050142160c6818f06f1420e1038242a1030d7c13c507f80be02fa83ec7cd0fc2037a3f6c84b0fc722e43f647cf8f9e1f8a83dc199073208f2416c8b9105941e61f083e30ae541de2278572a0eb0e342c4905aa0e712d427750718cf608aa837c20707320de2836c1310b120512413c8030d8722cc40446c18d8217a436140c38186004c06247d18fa2209a835c8a7119541a612f88cb1047229c411481f918a207a833c4b709b122de45c88b6a0cb2124831c8c50fed418646687ff91221ffa461c8c51185417e1cc823ea0bb1f3c3f9505b826202240a3905981be3bce3f688b90fbd1b3e7788ec90d9e3bca82bc43708b5) (ReplayFast.packedGroup 6 0x224e02f90d291230e34838488f860a4522443c77b221922161ec910e830b01548a54005830a00123e0c78f0f8102a623e80a8910742f48634145826205120aec13302b9058e09981628f331e2c3cc4193830a064a0cbc185032d051e0988146829304c40a44141826205020a1c13102850596099816482c304cc0b0415f8266057a0d7c187035d0fb61ec83ec8367061c0d941b1830e06c23d4c78d0f51214614b90929003214440047f590a21fd23f2c8510fc9217e448888e908f224442f47c9908e1f223ebc8470fad001e443800690ab221c42a485d914e21723f0c8a70fc120be458882e907f22e441f47c791721f1a42dc8b910b52106462884080ef231403b4831918a20c2440c8a31159177644a85dc90ff224c2ee4555910a1552421c8830aa9210643f8554907f22042aa435990860d623ecc84106b11f1e41f835880ef1f6403b40078f8e001a3e4c7c9000d461e314805508d60faa8c2c63307e9449e02a9126a26b102489a42fd87be0bf27c7c7911f1d0656302819489f30f8c27c4f2b80aa3caa77dc0311df501ae1f0806a82db1e3c0b6450b8b66142a1fbc06507ed03ce09d80f28e2f1e4438b4211831a084221dc3e10875056609b8158835306240d446758f2619d23d0c78f0f411e7e3c7879e8f3b1e3c3ce43fb87be0fea160c18f058113061f184c082e304e40b847a58f1e1e928adc63722b545ae1b683670649091e3858768836b187c0c3916b03690906120835f048d460e02e8072a3030174870510387921b8c19a91030c9945fe0a581090036027a8bec05d22f718cc870432b883a0f7c27e832a8fe71fcc1ac88911085204e4238812a2f30f140c05177806a20da8bac31906f145ce02b8072a2e3002c0604df7830e094436a8df6a2df22cc323516d9ef645ae45986489b8b01646e2412d8c6e04b2437c8b910dd45a63f683caa2c70f648b140ef900a15cc07784c0a2cf1804324514f830e06d289fc1870c3e44fa890c187229e09648905165805601b28b1c4e507d9145e0c38516a2c3187c891515f8dc6192a892d12510dd457611883788dbb17fc36e86468a071424281441b80ca106a8adc3df00ca14341fd47e980a21fa28acc7b31625452602386272291455e2918b62a2ab0c143e18f7aa2a7059c093483d918a20f41ac5123830e448a8a8c09d021545162729144a29f188423783eaa28b0f648a2514d873a0bd28a2c629228a452e1819126a2933dec38491318ea244c440944dd89a6151226dc4db0ab213728a3c03500e5189602a8624a28b44541f6482986da09da404c8291011450e1af8276a28300cc039412f825e02f289fc3030369443617784d30e7d189631291151ef7061c7bd411981ca046220dc62f07be106c886513d82ce02fa88ad11510a9140e2818572a27709240605139829600e4050513782de02fa89ac0490c4944ce3878378a263211c457512f80f20302896c187008e3dee3138f7aa25719b435346bf8dd618ac35f47538fc61fe23a7c20f06f1176e3a985db0e9d44a60c38627061e06d2893c1870c5206d2892c8b911161712891c24f0365448642a9115036518961ec862509c60fb288fc6db0c8922864508812a22b221c408464390aa4454321511d8ac6116a88dc5ff0c9144663188769222f17c43625115910e227a28bc2510365145628a85610a2d433e03390cea22712dc2894003808a0464001806ca20f0c3c88348a1908e2284322511189ca2cca887c62509d20fb23eac8870fa90cae31b805d07f50ca6194836506551d9e01987668f8b06143e25107830e441a455c187060a06d4459864a8fb722ac3ed510d89fe0fea885c00d00120492884c009024d1f4e0c381b30fa601b2883c61f00a206d21fac3df07e91fa60c380e5060606d408c880f07f3228c3f442fd80c60fe217dc2fd06ba0bea096c4fd07e904a6096801502511d0e07381088e7b1d0c2f1873c917b22f440cc8a7103144168828b5509022d1a882c49509162cfa40ec851103943fe30e8648a1f7080412f50f780f2027a878c3c10645437624590dca1df1ec455c50dd81661ac47a44ccf8916127424a8ccea1b702345d34195830a00bc1118194a16f041c17c476780f2028a3b2c7650bd61d9a467c48b16a507260c58639039111161de8444908b233c1ac8851108920d645888349f9f08fc123820901413e9e38d8b5e9f4b17ac3a04f9d80f202827c8c13d026e02827c7c4b90e2d3e2603c80be9f03063410480249ef70c140da4f57802e17ea795c62907d70f641f54f1f87b201541f64f1b831618d42fd47d38d861f4a27cc0ef09f21302785c1e5047920ae455882a9bef191c0d988b38d86225a414c8b3105121ae433886a90a7214c45987d290fb005443e4d9d840e09da45dcdf7059a3672438c4c7117622c44384f038bf61e4438885729df700bc74e48679166214a41dc185032920de02c8072900b1e4438685728f8b0b343018031032d1f0e1998809116620da3e0c7370f4102a621a857908850296052800b01511e8e24980de8e6b164c22e450b82660ed405a816289df198c251870488971cd439185fa888b081c14c827c87fb11142a4844a863b13bc133c7cb0ff509965b98b770f562de20e9cb7316ee1ee4592416d8b321e8a0aac78f0f421e8c385860f0bf5044615086fe821b04340068110818b)) (q (ReplayFast.packedGroup 6 0x49c609b813902fd49be38e87a0a4db0d841b483d69c070ce417c4d3f9bf610247014029805a00a469f5237807a48da4ecc30507922762935d09d1ae949a606c80d31aad231602a88c4800300a4000526780920fb2932c66d1e35498e0458b42a4c304dc09c80d524ae378292fd2550f41497639587a0a4b717a43545259826e04e492bc5d302f9495630587770cd5494e0698d22a4a3199c215443f9bfe10fc6a8524f81162662185c2010f1a08ac8da88151186207c3d4830b04b91f062ca839d0f8149360478146a4971a1434885faa4930f8c1ef8510a48f11f42bc808f028e471491852458746167490e90af0e3a48ba1f7c6630eb20fbc35c9243837618f2920c7930ce615ca91fc18d031609da91ec11d0242009291dc5a70f1a04c42be883e8a8b145428c84b70a8948e625b852b09ad48de179827ea46b083413e523387c2116a918c579088d48be34786830bf548b62d185a7197d48ae2f585df0e7d48a634a8462a44f15f4912409981320562117c5690ac6144a114c22f069a08a2910c29f244148961c58089028d44ae376912aa447165c395921ca44306dc13d521f8cde10ea90ec3a30f4147e62ce91f8a4370dfc142921a84ff184c0d4427b84fe0d9c13d521b840208aa90cc677215d485e34a845aa42b06dc1945213816a484635a825ea41f163c85750698d6a41a43d4520d8e360b5a905c397215d05962da83b90e9605923e8c25f0fa211d2904c38b239a1c6c3fa88c123f9418610a82d482cb045c3d4906102c9481e902825e99971e343c58ccaa40b1ffc4125203903e097a900c6130c221e928ffc201051208aa8fec68123f716143cc51f9874642ba8fbc66503f9111e21a844690ff1cb43d041c3838643c2003c00710fd47d634986870bf547a61d091e8a3e7158c23041bd837a0c8a8f8c3a123df163c3d051ed886a11028f5c8350ff547a62c791de90eb1fd443a51e78b6602d40b251e583320bda8f1c4b70a21478621a8474a3bf1a5c85750c980ca43228eed0d508e9476e3ec882304b921163c6874b055e21128ecc63707e9475e2d9811707ce435c0b251d586ce08fa2a7c54f088d211642287a8a3a70ef413e51d1899a15ca165c2af107908b6165822ca39f471422151cd870a15fc04791cb81f605228e4d1c502911f463e88868a38f111c8e2c85d0fe1470e31b9180917f211c45f51c1887615ca8dfc85d088d467e0db82769f071f342394e5580ca438a3d1c08d015e0a1c0b187a31c9f1f843fe4e4b9f06393c02a80531c95393e7c18e5500a2393a7c1c045008e01247c14853808e1024314806d10a60fb289dd19f059e1492073c0e7007244ea8dec62903653f260308fc8825f059c02f812e8003000403651bb84be208c3ec51b980c645ea8b6c4df05fe45b28dbcb7b17021eac5c151b5907a205411551b386f246c638782c0a35f2d5423e8b72a35b21e427551ab8dc6175a87fc40b21fd46662f885e10e7d186630186190daa463c8cc44fb89f613dc2b95155a2aa065a369c45520ed0bae175810887d71864369846907d544f602f913ca35312d48d3c447234b217442151a38c0e466228bc6230a2d467e167919ea343019487644178c5e105a8cfc607032d19d621b8674a33b0ad419345258a4a0cca8aad15501f9105e20b82fca33716fc0c15171a2e201ca1f5c64307d54666017821d1075465e0288303229d46563718644a327155c28951918732420a8c7c8b51132191a8c6c14b02f9461e02b9140a2ff00dc039516386ce090a0dac303036945563f38806a277134c08744658036043a135c26b225d117e22f855b08c942ee31480550d8644ec0d94fc984ea3ede31a90cc9e23014c8b1464b8c963c427d5c71d0bf5192e32581dd1f5508c6118807b8ce201ea7d5cfc1217645541ff8fb71f923eac7e0516187760f5a8afc8190fb13f26027846b0c3a0fac43388971f6a1b942eb4fbd857a3e3a7dbd0bb1f923ef47db513f841e17ea873c4e70ea142ee0ea864a9f93192c02d90ba80f701ec1084fbd81a23f027dcc5b90ba93de62df817c9e27163c3ce4527a1ce149a787c051227d192e8aa864b0cd207bc3338fc122be3c3c7e086e716f5192e7e08f790c963c4a7d6c58b09ad3c4e7898fab81a23ee2325cf7922aa3f041ff8f111f563ed488786e50d86192a7bccfc51e223de48aa8fc11f5a3f240f58fbc9f93012c1ff917f227d3de67888f7922aa0ffc7e48fc51f5a3f047df918710ce45827e4c1eb22aa0ffc7e48fbca3170bfc0da4fc99f823f247e251898b1a116a7e4cfad009a462418280431f91462630f914f22ff1b0c8b0c89722c13eae0688faaa2db453c88a83eca2ab3c448a28fc122aa11ac7df5155a2aa2cba8b0c6e10bad45568aa8f10a127424c7e05155a2aa3f040f7915f81a23ed28aacfc1228a424a795c3031e55452e15b80f2a29315842ea464d90021552325c8970baf19342eb864aa28b017487151218872020a7bfc303060a3dfa849d0931f7d444630e83eaa21f01348b0510d8c3e06ca879c63307f53cae7959115224d434e3c4870b0f0d424e2018fc4a0e318ec1fd40efa0f203ba455c61f11551f4e02387d2a0b70e2c82d4df7807245fa462c61f1bed22e630f915e9163187c8b646218c424482456c04722a9229e2049110914701548a2489580be43ca139c05f04e5) (ReplayFast.packedGroup 6 0x4c22988c0b10b660382987c8190ff9481e3579206a61b0e74975530b8d2e47f2984c08502814c1e3d98d08a60b18c43b453038e8a4c0635587a8a5ff1cb490e52fd8cee08aa97cc48b25f14bee2408ce8a5f34a8497bc0b120f945be24a857f22dd4bd60618f209a2b49a468a921a8aa31a5c8fc415da0c602bc0ae855102c54bce0589258a5e31d4c87a52ef833e0bd2976c48b01bd4bae34a816ca5d31a6411f52e7870243d2972c1b706494b8e1d592a0a5c319a43c452df8cca1bfa8f9c19105f5155e2ab91f2a5bb0d9417a52db8f26082c1bc41a58732069439882f682bb04cc831881f02ba20f296ccbdb1a714aae2da92aa84c3208c13052c9a59231a295dc09d25754b5e5c480af172541f683e87fca5871f3c40d506f890a0f9c23948bf8cca0a940cc81f48d670ab441e4623876a058a233c13b056e41ba159c0bb25850ac645f929c835b040c04c407781021182003c0b3075e0804143838d0f1604c42c4808920b64a3c3f587f1103e20f43f0881904b6097c15882b301b608ac1128623035a1acc233867f005a01dc00352d5815e0ed494d52d3a4364b4640c87f0934b26942fd8201137d4ae695c87f8a59f1ce417c52cd90ba111a85bc39b216d4a762c2868125394b2e336823ea59302bc5f4515180724542963c085236144fe1b6835f06e644fa962cb69022e2ac2961c0b900494b0615c8716934b268c4d285faa57f295452b85faa57b1cc43c052038a160ed49034309a4061faa0aec25b0612057295dc59b02b14ae63f1928ea56f06e405d827a9a7b157c2b88d3d08c144fe842913f06f14ad61d592b381620382958c6630e054abe15c8378a55b0f7c21352ab815e058a669c11702b92ec65d890f519a54aa663580af17d52f6e5ed8c5b01622f225edc0af01662f6a832d06507954a9e00d812aa54b209c0cb47118e2217ea951c431084e017485f407f80fe0842950c0b10b66058a16ec2dd06f14a7e0838158a53b0234223c481088d12e625c84d4a50f1a04943529b8b5e058a94cc39f013a090a94bc117252b16bc0b052938ad2116a948c20d233d4a3e2c49224a51b081c82f508b8b12422c912528b8bf64a240e28324a5131d5c3ad85faa50f0234115528588f201a40714847908e206a941c25f103e2122940c19903f949fe1cc829b034a49f6103823ea48f1adc35c85faa3af0ec48eb47a3876a1e8a840c3bd21010fae20183ea9a57187c69552318716491a701c7331c05393e14d8e4ea0e7168c8394ddd8c0e377268ec4791a3948a623e9230a3cb1664914515387324792891c05f22a504d6026912280ef04d403b5253871649328fec39d24a546c61c791b0a37b01548de4e1b871a47f2096c3df02592216029888485c7184470d40e985c603a2907c397241d48762ce921ca0e3019c838524d8b0e49328b4c58722d24932082c10502b1380e15a81071c0543c60db90f0a4f71d5c3ad924aa4f3163425285d4a4d30dfc14783caa4c7160c91250f58b0e43d226cc73309b1498672785fb0f220ae48374e4f83761ae484b431d863a0582070c1631c9e038292cc29120b54206150908107ad41ce28e9072a33f0f048cf5257886a15fc2aa52538e5a1e7a8d8c589028d45be06f87dd0fbe418c42d854f02c54556350816ca21b16fc0c050f58116051a7abc3a7050a08041e583591e170c0412d4e1b807608ec0d443518b66435c0af434f86a20d3c42140e981d246c2709c0472219378e3368de18c661aea6eec2d3032d35d6299878687d701541f54d71a2de06ca6adcd711a46378493581391f1237849358ddd1c1237646ad8d749bc301bc0148ddd00e637747048d5b00ae35d46ec4ddd801200cc935462180aa18826bacdff01a235d26d2c46f1c2536060308f889afb00647ab4d799bf610146ff4d71805235e46b8909d1bb203346ba4d719c1235c40048f909af303646ec4005a1ea00126b8c4571bfd35ae004909c823302c42b6404b809604626adc4571f21355637b86090d4d352e30382d322a935161b98361026e04f405080a5007608fa6a1c033014134f62b881370abe116c0524d398b6a058a695c5ff0c8d34762b6846d08d6386a68bc3cb1a2b20644264bd997b2345406380cb1a55345668a80cf1aad2f6668b8d3701aa35f22b6c5710ace157c2b68d7d1b0e11a46bc48a7826e04e40bd48a38ef61e82175c137027205f2014c8a717b200a406480cd1a2900a65ec88a724d6002468e8d151a6e49a4031806100be35546a18d3d0052352c92c8d5b0812228a014c137027200a417592571ab50bae2728852805304ec09b802b00520bac69c4d1d97b2494c4534bd9914e49ac02c805d00ae34746a2925917b235540648d789a8b351469b80d71af9351606480d11aad347669e80c91ad52f66453926b00ae347409b813902f60da41b084e507ae49ac02c85670ada01742888bd89a3b356c0648d8097b30da4935805706e6016c13b88a706c22b941438f0b1595229e93583730ace0da42b681391a8a229c6b880c7019634746f0805900b6017492c8da504ee37746f1851109ca2f1e9308bc701662f62930c0af15c9229e02b806300be347406a8de11b4a377409b85670ada04e40be92611bc6144427288a715261284931526b9aa23764064926aa4ef0f244f35275811602c469b5273811628ba35fc66d0d7d))) (q (q (ReplayFast.packedGroup 6 0x71c91a826f0bee4af62f2936684df38d499a818122f2071c1cd82f9246a01ec07f8103216e04dc17b818905661ae413785e30cb22eee95e8bbb0f1109be35c82f703121d3c2fd8665267a34343c4820d04de14f49b08024a46b4d8c1cd82f703120be407f810300f60acc91a827b037200920e3ce3500f61cc439081c726cf4d949b19246a6cb27d43d78a60838f4cd471a818100f60e6c8bc81370e9e38fc0e3936393ee114e3d78a62838f3f9c3908731073617ec32786ff0e061aa422b8453035a056407f82b3246a09ec0e38024a2f338d48bc807a9fcf06340c582789f673f9c7d982231d854d8603781fa9b0309f46c08278a6bf1844352534b837609ea99ace3503054c4e3a587a8a55f0ad4398872125151d3e3c9874ea1fb047c08d80249c6b01ec68ac3912189343e1d892a09a1b1e449574cc1873a21fa615c59321f9036e6878d0c80f74d840c09313266a04dc71f839d0f1e036c61582b5078601ec1bc40d59c6a035406380cf1d9101ee2ce839d23f2487403d934a98574d8c615935f0d9a4d8498993350b3a0e7406d832f23f2487433b82ef02b2021468a8cc098574d7c615536381b60d1463553618682036a86dc08921b506b62cd839b03594d7e1a280daa3e705cc5924d0fa3e6343a989cb77266a4d7c0b9931316494d7e06d834103014cd606d83410305424638590910e714c5625f8572a5df0e6c08192eea2df19f48b752d98cd201ca8b7c08d22dd4b5e1e19314a16f1ccc85b50678e66165c8334ba785ea184c17c40db81b62e9c954d21d0e5a2dd2908c7af16ed2e9e5bc8ba716ed481e1db80b30d6a16c424084350fa147ce3d78cc0974f2e9c3d78b24917b0e3411588bd0f3106f61e181bca1973184955506984020c0267ac0af19e9419e083906699eb481c9554ce99a160c246744c618ffe0d6262bc5b120d130b646687a897f707d40fe805b21992e9e06d8ba715cd2ec633184a30df92e9e71f8173159a0a1c71f8acd16f22ac410080af16a61ad490140db81b62a525c4c3d7077e05f206dcbb1174e0e7406d87c10f3e1e8433b859917112ec671f8bfb176231a40448ba7073a036c3e0879f0f42318433b859924c6315c3f88495179321741fe4bb1974e0e7406d87c10f3e4bac33b8bc917132e241c58089050e08045d88bd1a5a208aa5e4c0db174e0e743d085750f3e19dc97587c11c7e2fec62b808917621fc442e844718b52ee60d58324974f2a540c18ae7072204c406d8e3f17a230b45dc838b050e080467a82ad17922e9c6168201075e20f43c68d1097930e2c3f5881502822f241124cf587160bdc17c819101ea33d25e8cae70722036c1c78b8901120a1c100928f0fe22064112819105ee0ad45e850678a5a419a67ad32b02812f46098878b071e2e240448201251e1fac3f88819044a064417b82ad0d9a20f25e4c0f523e52eee3b48501172716ec0b847378cc61e2206dc0db03050c261db80b32421036e54a8b9301b60efc39b83911c7e2b9c99a8acd02ba08041438b5f16f22dcc93183b70d5e0c225d3c2b519392e4e13282a917252e862dd812302e12e4e0be83bf21952e2671f8acc8d9b0ebc1db8c9e86031ac4901425f8cee05b206dd35f17261cdc39683911c7e4d6c06d8beb176e02bc1008287071602241808d0b19ee160c931905b0fd61fc440f881904be1b341154301a5561fe43f1926319e9036e97580db02bb0aa41eb40dba6b60804143815d17762e2496b8ba7255602343fe87e11046037c06d825b091e01a40d582a903f6199c5d0415d877602949ad8201050e04c41c5808926c24aa45d887eb103e096c0ae8bed17a21e34180883c82bb418c0ae92ab193d2ec61c5926317612e4e9af873718c22e4c93187eb20c62f2463783b925b14d861e78ec2a6bf1cb4615ce3f18554d763328704a6574b441124f0b8ff21ff43e388231e15396e3fa8e5a98db4cac636535b876a0edc5f65359a40a096a5dccc2d01122ee29aac7f1103208a2983c7eb076e418c9554e3f9c7e4d5490e8e3f26b61cb49ac93071a1d4d6e8c68e3f0e5a33029acce3f0aa24d529abc4810166037a9aad18d03050c7625a85af06394d4e1038297047d4d46360863ca69f48740c1518d87320a8c1a083d703320d04151839906ca0d9c1df918ca69b1a5c8aed1d507ad0b7e3c783990b3a48748fc82ef05be45740ac534b85de05629a4c3bd05320f5a0d1c39903464c629a3c5ed0be61aea9a2c72d243a05f29a1c3bf07ad4d062dd812102e14cfe34b86fea677022c0a15339871e43d2836c38f20d938fe9948e3f079a38fc99c83bf06ce0d941cc933aa67b12f43aa872125814cee0cc918ca6730f3c71f532786820f5a792c2b5064538fe98b8b25068238fa72dc8c10f3138fe98b8b25264e0e641eb40d59c7e3a1406a8f249c6b38fc71a80cb1cb54bd65ed92f4a66f1f8c8d8408386f215bc041533581662d4a999c00b01794cc608b8b68a6574cac634532f8f56298a996c6b519d14cae3d58c6ea6534c5c592532785460a940e9532580b204aa991c3250e8a1ea2130c0af25561abc13087fca64347ac18b518d85ea463483d531f83fa07d402d81c8a63b07f40fa8fb780b63eda98dc03505f506f608f81bca4ff1a4c93f5319812e08f298bd31316ed4c563ae8123064d4c4e3d78b78a53f165c94f530981ea) (ReplayFast.packedGroup 6 0x1c1cb815d00e2071c0e982d7072e1c3c07c878d16f103e61508397120e0e2c04492eb119e1fbc41787f110ba1fac656832f0e8e02241c5813105b60d5c15780f886af323c6488587088d0b6e33b821f0f3e1c6416d41d3800e0e5c0e392eb014a057403881d305af31dc64241d3872e4bac1508089071601c446787f103a620641a986cd045603ec33b854716bd074e1cb8cad065e4bac1508089071601c43f887ef10ba20bc0e9835705ae1d1e07d8b4516be2d4c2c38595088e19dc90542d785ae3a6438c810d0b2a1e820e9c7f110321fac6a3838b02621b343a3883c838f1d24003815d03a60294044829d038d233e87a8b4483a7074c3a4c29116e51c3e5bc83b3053a241c58841d3872e16643d081d324c61d220e9c3970b321e840b6869b0d1219dc1de878f027202241c587f10fc2206411581ff06f21c3c6438d09053a0ef40e980ab119e037a643c39718ef0ef414e8c6d868e0f5a620c3970f412ede34d87290f392e862cc816d0f421a2434d8faa82bb05740be49078776224619d83d690ef0ed467a48318c5e17ea40fc72b0f39206e00480c082bb05740c147c987862e82164c2cd058e457c11240f7870a03da12ed1ff25a249320aecacd000e0e5c1df825d02ba0aa41eb8347176d0576003839704ba4bac052815d05922b9c0388aff21b60a1c1008d47071604c419d830b16222d1415787f324991b361c581411d321fc408688190b2a486411545478b2a482a164c3d502bb001c1cb825d077e057212eca95000e097418582c922f20e5c9a1430b8d9a31041d98c6e85930c2c1ea82c886170a0c1cb80711906321c61e8c770d5e20c41008089071604c4115830b1036151c82e922485932b9c14182c916f109760038397077e0cec1eb825d16f20edc573425d85060cec044838b02620e5c1df80710f92320c6438c3d0d5e1e341008831045646d440a881b055a230c40f905d04ba48940d58547264520c633b867d02da31e23e4cb7906762b9c164c78d01120e2c098839700e208041649263244a15d43d0874996be1cac5ba42c9872e1fac3f8883d1032081411582250cee0b240b6920b014a16540868e9a8e8f0b24112467fa60609e22eec84924d10d6633481fa85ab467c1b690f0800f05f40038182842f0e9c9344007800e2dda10ac7eb0fde20f4417906081f30b5410a883c81ef1fac3f8883d10320812003cb75000e45e407b80f91529080e01b827e81ef0efc07b40f9959a4a3c3f888190fc202241c6917901f20aa4332820315cd08161ab82c50449080e1438201044a47ac11540f9959a4a3c3f888190fd6207c0448c6d050e08044488ce8815b06dc8b580ad242903de14e83d706ba0d7c87880ad82ce467a003c0ad000e2a52056cacd19622a545ba9179106209941df829d07ae0d7c94787eb11864174044858902620e343c5866516f22c44483890b16a60ecc15785b106b20814101887713ea19dc33f821702221c1435584790f52416c3a48747015a177469c80f701f21f2243bc5b110ee218c46187190e361e043c48b5f0e8a146c29c852d0f522cd45b486ab07ce09f427580ab0aa641ba69cc08913ea4a3c3f7882f071a34e410f82d89a734a3c3f7882f0fe21f84044838d1a7227d416c91eb8cee0644382928503f934e61678d3890632dd48bc82651622199494787ef105e1fac1c682af1c7e2de45af8b530b6220c43a2874b0f0e14b45b44831876620c4461831386261ea40d586ab2101001e5668b11120e242c573800716a545e61a38b74a18b1c643c050ab857a1c7c7c74e5b8cee117a71fc0fb241905161c3858301f6051271ac0350211386e1d892969a730224947879726a933763f7882f05a9333e01a801502110c5608b85af062a47ac0b04cb180e22bfa656c2a1218930361008acc9777428416b49f78e5e17ea4fac589071e396c8d8474f803a003c050445383760a02170c37f044d01ee1bf822a80e301ec954807080f7060c1a0807a85630024085407b80f60ef4038839d215509be17c803d05ed074e13b827d268e3c6a0e3c4ad1d92070e66792fb19b906f600980090145069e1de90aa82d7007c008809e829f16d41dc8160823f0ee469c4083a21620da038c08300e201ec14f81d281270834049912082370e9c1e5410381460562041c07b053a01c604180db068a01c2041c34100e301ec99a8e3500e2040c52e8a5f030206f40414103a66a38d4038807b023606040e18083834e0ad408f83c1073604dc17c810301fe053c0a5808321e2059c0b5919f06ea41e2041c0250566083404141c3834e114c0dec2b507360f0409b874f255e036a0d3c3c1031648fc0b38f2482374cd471a8071023601ea08fc11f0385046e15a89f713ea43c49778181037a059c08d9291004901c60388e3503a501c65bb81c71c6a45e499a807104de036c03d818105724af403d86b9056e0ae40c792470cb2069c1598bba834f040c0d382fa84df01c471a8181038e0adc1b6818f22f24cd403d827d056209bc22982b2856309f44fb82b304df040c0cf82fa80e338d406d807b038e38d415c873126ce071c170871900f60db471a8181056e063c8bc93351c7e09f4137845300f609f415981ad0cca1c0c0fe8071095109be15b818f181a27dc65882b3035a32b41588e1a838f2ddc71a80db22f238d499a807b0302)) (q (ReplayFast.packedGroup 6 0x1a9a8afc59508961e8266ec0fb19ba051284fc2af06150c661bc831904ed22461ca8890a1374b1458850778c12426a7d5c6130e753e9e19d83410581320e91a8c830bf53d462fd801103513c0e02b933300e535f619f81b722d6467a685c611035133de32b878699bf3d3c36d8f50993f066c98c4c9d8b2e135a40dc00b103532660058009017d323e00d801501791c4683c87110ae5320e6be801f017931ee34e87290f3d31e638982c098df0abc18ac3b1062930be2d880b3185d0b261c3858323950526307874081ef04c407b82c9029104161cf92ba812f165c1cf8097020931a61d98faa98c30edc9554c5ba1aa11d261ec5bb222530a63ae812697db0e5c5f4c3bb18b52f6e1578bb696e70e5c5dd4007800e2de2130c2bb04c1001e00387b316e50c463aa831094c712f42b94a578eaa12f428749798eaa1d648fa482d837a4502188c7592495092e12583108ebf18dc78143178ebe14620e1c037106d001e0e18007164907261d883b9193d001e0e48006861708041c287c6839307245ba42658d324a620e4c3950552241c0388c77068e19940e492eb0b3a48748fc86970616056491b81fd03ea4c7c01a8fb700b60992185c66505c606f40fe81f5263e00cc7db82658f0e093603984210e0507265bc897905520d1c332839518da0d9c0b9890718ee0c2c03882650f021e243a2931f105a19dc17181c902b215d42cb8ab10b6a298c3fc87ff116e23343d4824d187a1ad463d424d98523e9c5bb41c992f20e54154890718ee19941a382650f021e2498f819b0e8a1e340b9830b00e22ac42da8a630ff21fec3ff8835119a1ea4355870308f2072400a810f049a2bfa0e4c1c903f610848a3424d8a5a093403481fb03562c441579331062d09365888bed055e04cc3e38ae7015e0934070482da5321bfc38284a90a664462132c97905520d1c332839518da0d9c0b9890718ee01c438c826514ae19dc34c8ab10b6a298c3fc87fd105a22dc3e68bdb0bd62fec1718be902b215d46148c3d18f202bc63d8c2f8d6a11d2614cb77181b0e243cc4be983221c645f44bdb80e20e54154890718ee0d1c3328c6d06ce1c6433b869904ca1d042cb8bdb03220b8c0ac8be981ea2bfc5f482d917db0e245bb4be986960abc64e91fb191d2f6e11e81fd03ea4c7c04b805b22be1e1a52bc30b25321bfc38289a517b62ac24bccb7905520d1c1ca8173120e31dc185866500e22ac42da8a630ffe23344bc87810e8a1ea435586ff14ae4c7c0d48009006e07240fd4a578bbe18445fd4979872a0aa44838c77068e05cc332830b1562298c3ff88cd0b6a01c41328a5712f21aa42f885e90e822fec2cb8be892f30aa41ca890718ee0d1c33282650b3625e43a085eb17f62fa6171923702b125e62cd8665068e0e5463b82a9120e25e438186ab0f521d143c384d302b20b8c98e49798b360aa41ca8c6d06d60d1c0b9866518ee241c22b897902b21e1c91b931e94c70c2c9558ae694af199415487050dfe0e544838c77068e0c2c0b98ab118da0dac038826514c62fa42cb8a5697d30aa41ca890718ee0d1c33282650e0a1bfc0b98ab100e22f6c2f58bfb246e09fc01d815897b71aac2da80710e822f6c08f87ff119a1ea43a287870a7212a2531c6ab0b6a01c45ed811f0ffe23343d487450f0e25e452bc741134b17ac88b49798b3604dc29684d3099a16f483b815884cb177c3098bfa838709948f981c30301098619f90f083872dd400383a303860a8c4838c7716e62de41858ab10b6a2b9c14686af255609844bc87ff119a1ea41828b1092f30d1c97a41c383862dd23a4d2c30455070e1d18c7703862de43a48ae71562303443b4465801611923a4c0711906326415789a483870e8c5dd834718ee47e490e860f026e01c41dd8c5b0506070c6178a631a1631bc5f68cf726b602bc8b78cdf0d124af20e1c3a3077604dc90e834718ee47e430789790d4e19b43a48bdb018612b40e18f48937f14cc84f49a58f1a01c46148c692592320c5f4838504024d6c08f813318c125e63c790850e3a183c0388689257a17b44bc89bf14ae269443b52bd8f1e42145dd92891742195c0df87870652493407692bd09fe4d4295ec1270a7a0024037827f03f147ce8f98006a55f080443b52a9900a1d02850c19b21414a5e97892a0a4df0e84937529186624192942c3a106f149767799356a49b0cfc1924bb7870e2edc0a2523f8ea64b5291ac01d002e02f290cc0810875483600d801501810b2e1d782caa143026c11e4e3f870e05148508e3ea3ff1c5425f82c0a3d70af419251e5852e06dc1e09096848f1e1c1238788a2f34b640f9515f8a7201ca15fc791057e0de28aac01b001a028286dc01b01411b361c983bd052e1b32830c39318ed21de14688769f5716b49894007800e05f269cc3a122a91fb63f68144800f001c0c14d098312062c0fa4cf5833a1d02674c75d0f0d324610586c4990b4d9452e4c5b867a0f5a5ddc59524b911d621a848108e92ede07d8bba919f066c04d82408e931d2463486ad18b51d26357932c8e8f133c0864007800e1c3e1518393077e1b368bc83d68bbb1a543ce4007800e2b322a3d2cd0fe10d5e83185dc85b70f840b591e485af0074007809e840716645db41d38946071e333870482bb07d410181fa800f060c0038a9481f3205c97e400782fa) (ReplayFast.packedGroup 6 0x1e4c6ed804f1716187c6d48051232e441c0d985171bea37e4124882a809f013c30f8b8a809f078444d8ddb0d861e440278b8b221e06cc8a7824905fe06c41398637180f14343b4427390ce1b0c28b914f05fe06cc124910f0ade1e442b2855d0ad609cc3b48631112a361a139c4df07da22546bd41b185fe07940d888951ae506c644d86c31ef622546c5404f839e078444d8ddb0d861e440278c070c6e14343b482ff1b8e443c0d8824904e635da603cb8b00aa37f25c5c1cf1b8d013e0e781e103ca226c6ed86c31716301c60c8dc9009e35ba60cd10f00aa35ea603c37106d6301a5c5cc131715305613c889498270dc41b581cf03ca301e192889297172e2c0e781e103ca226c6ed86c3006e301c8878d8b060a35ca603cd6f01a2373420c883697170dc41b581cf03ca0c940f0889b1bb61b0c3c98375171609dc6038c13221e09445fa8d8898271e4c6b7825317ea3752603c1b1187e35bc20c80d11b992e2e0e7889b0d862e2c0d88dc697eb18cc3624b8b84920dc41b581cf03ca0c9444a489b83c2376c0f488972356381a415c6310d89190e0f48e06852b092436241938c3a187c6e4406b8c02383a005c6f100161294625400b80d64dc425280a517ea1bb425386c722fa0a540c98ee30bfe029460386430c3e191c44b8edb00ae42ec00580728c8711e475d889b0c3a190a0c9c295094e45f425280a517ea1bb460381928a4f004c21d4193894a029425384790d8e20ac301889b0c3e149c3238e931132087c45a81929137180c7608ebb043e18748c7819290573b8c36385ff10563aec7458527809a149a415c5ff094e1b1c30e882b1d0200dc323889710ce174c41b8e8f1e2239fa415c61d0bfe129c363804f0a4e190e75780370c86174c41b8ebf1e223aaa293c24f1ae10a56253917d094a02945fa86ed0d8e149c0e78c07052a3ac430e80a508f2180c3238899116a064c10f8ee28327304c5c58c15032620ec21a8587070e00c48e48442852b073c7768e8b1d66087c2eb8c15113602cc0ec882b1daa0f2414a4c07980e101c76d4c078ba63b7a5fac6f31d89149e02d827522e101ae25280a50de63b145fa84a5014a1bc437684a708f201ac2938d2b014a301c1458d50980f38ec6098b8b182a301c21a85870886483c4308c190fea4ce271dc2871aa33ae48de86c3112e22e2695c4a50de2312e0528ee08a4f102c77a406b894a029437884a70a4e312c319917b07ea004c0358ee108263b7c2e68d531aa213ea625ceeb0ba6104c774452797ea129405286f10dda129c3638526982f21843fa92528a4f03342938eed23723a4a293c0cd00d216fc60b91b90c660fd471e8e9109be34ac2e9889d0a4e38ea60bc0cd1d763bac74580470bfe35c412482870516030c0bb8c0697eb129405286f10dda1bcc25390cf17ea312c7638eed0bfe174c7748413182e3b5488182ff019a3f247454c17819a3a2c7e4833f039a3ad460b4c4b894a1bcc0528ec5094e129437986ed0de202943638bf50816187402484790d56033477185ff0c8e225c433911124ce3bdc14782871d12129c13a80c302ee312a77bc5ab18262e2c21a858708ea2194765c85b08853ad6147821f050e3a047e482750676312a5fad0cf1dee3b2c7758ef517ea073476c83c9019a3a4413a80c302ee2c6a5facecb00d207f475a821f019a3a447e4827506762fd41458c069deb10242e98ef4a6e312940528e36a6df0d0c656536d8c5618d40fb536b8c3e19226b8c61f1ae130b62da83b70a161ad43ff8c2ca6d31a643805069816a41a243fc39d0b1e21fa284c50923b11f0e3e1912690130154128851710120a5278fc6291e3d1fb63f683caa6cf03d426d53638b6e478a9b0c58b22921352966c391259a0f5a9adcb47159e023c54b53558b261352158c015056145761c9915ca6a30d9c1eb5343a15a171288ec58d223a175299fc3970f3d4cee2c88158a66b41b43a98160a5df1cb497753338d2a207a998c39725d54cb631783f4a6471a2433a4e83816a4772180c0b5060138f674180d31c794c76153933e9c07161c99d48bf868a22fa63dc3a118f5334e1d88cd287370e6c7014ddd8062377298cc3731ab619dc1b08242a62700b47e04f57904a3d5a422c3b3108945a61c59168857f04ec15f52fb89fe4bea981c38b028d4bf61d283788c4702bc3114e3981aa033406480d11c7138c606c80d71c614bee03283faa5eb004c004809e9c8f18ec2fd4e3b9c76391c0698e8ea5e34b247324e3b8192033471d52ef873a1e92966c36506b60bda075c0eb02154a7e0c492cc8e4f0e6c94f42b985721c9a96cc57d20b54b46119845ea59f0f8c2fb85ed0ec61462964d2c920554b360c6823ea593102c80a4cab8af215dc6554c558af215dc62a52c58cee356a961c06103f54af6590851d1645496e5b2851d16dd2e8e2be85790aee2e8a8e8c59b08b540ee0c4903aa08f177c92d4bab8af615f42bc8baa8e4f1c9c7c744d189a247425d9c57b0afa15dc5d9503b831607ca73bd03b208e102c73b443f887e382295dc36506b60bd2172c7f702c10b7617282dca557059c07952a796da14745b151fb80be018479251f3850e313a5d3cba7259d472e145828f157527de00992a68e3f1c7c4fb516f8bee179439f481f8b2a207a12ec08f0cfa097210ac13101f608540a2516b8c1e)))) (q (q (q (ReplayFast.packedGroup 6 0x4be70687931056384202ac00303ce381a022c79306ea0dac31991b904ee1b12001c0450006381a027c87d2245000e6f781e30006195c316837106d60c941b18dc71c220f5c12840038312183402781e300aa37bc001804d0f261e441b5878f06e217ec0d88dc90386064c11983251c3e0c1409742338f2208ca0e1c9190386377a0daca1d0f5628820d8c7911b8e18a40d88e11036a1d843b184df0a020bfc0c99127222a499a0dacddb06c60dac3b8866907ae064c93b41b18362371a097c9e313ca04bc4f04055808a37bc001804d031234bc0f1860d00aa346c68f837506d60dc432b862d0c560c9469a8279065634ca02ac04f1a52346c3c987910bf606d469a8055032608ce3b885010ec1015631480550f2208cc3b0916d0ec508ce68f81c386c60dac33483d724ed06d668d81b186d60dc43a28305064a27844f2878f13c604be33287ab13bd013e3c9879107be20c2022c04d1a4a013431f81fb1bde000c022840b009218746e381b11c2204bc02785d6825f102c024861d112e1b0c43381b3229e0fb412482ff09be44647068621025e35da0d8d12d116606c2022c04d0c7e07ec6f780030312371c6fe8047008a44b43618897036210442098e0107ee38120d8c61f1156013e88d86c70362382a022cdfd0f223844022850d0c6e456c2fe876907fe462a022c7930ade0ddc2b2855d1c2237f41ef875e800737bc02781e31c0e013c001837106d60c8c02281b50362070c6d18dd3060e1b2458941c3836a06c430d824f225a1b0c44b82571c1506d630d824f0d8e06d432285d91b8e0c14896880f11021e9c3a641b5912e1b0c8968dc6808b000c30d804f049e1d140f1837106d60c8c0da8233054a0aa42718da31baa011418386f30dde37346e98411038617fc3238781113e48dc3ea91651b29138e0da861b008e44b445586c30816225c32285fd09c60b0c45644e38f261e440c48dfd1ea218cc7064233836a06c427185ff0466374a271c61b0c8a225c36184e3225a185c6ea44e389c6011c45844e39b460c1c58941b58c361b1c0d884e31ba6368c6ea85ff0c2e192444b8867110a06d230bc40b036b06d46e444e38d8e08ca0d8c7930f1e06c2119c0471ef61b0c44b88110faa186c45682c309c622c40368001223617f401381a9046a08cc6b044e3881637f470681b58f2637820d8c23526bd000e02781e306e20dac191804d000634946e381b10c6e38420d8c3df0f261e440c485fb0bfa06c47038047036a36a20d8ce070f22104c7088e0509fa1da2001c04f03c60dc41b58323009a06c40018e07049e06162058dfc800734946d48dc70606000c0c28f0f1c2d000e3c8880f10220fe43ea800309be0a563b48e108363371c30b804d1c96013c0f181b10c6238a469a8db31c3e102c78788110d861f5444b800100da459c6b3802b1c5e08cc91b8d9e83630134725804f06e20dac19181b1060636a2127c04d1a4906c630b914f0d86225c40791010bbe078c02687930f1e37f40d88249052e0a7c352824f09c634bc6998d3104af17fc3648644849f185c026824f1a5e446c698424f8bbe185c3e98257066506c630b914f0d86225c40887d5101e44042ef81e30506013412781b10d8e0a9414a8d2509c7102c7034295809a175c697833300da095e16180270351093e68c8daf1b62102c45441b18f1e093c1ff8f2b03620ffc58c86b51c4e175c3d98334849f1e3c12782571a66389c205833519161ebc64642578f1e096412a8257052a329c65087b906690a563578c571925093e3c781b19886311c3d58c48809f0dc41b58323009a0dd40c481fb0c1a013c0d886570c5609e414a8df91bae37ac6d98e2d0606093a195c305049d0a561b8836b06460d8c6e383d71bde094618281c38f1e322465187af194906c60c4837106d60c8c02681fb0c1a013c3c9879106c615942b585fb07be14640d881c30eee0f5c6e38e1104a237c44ec8dde84a309446d48def1c1e13a444742519a42346418284e913b9070e1b8836b0646371c70889e1060a0c3c6d341b187be0dc41b58323032606c43348def0aca15ac1ef85190386368c6e48dcf1bae138c18389dc83870f7c0c981c31b6636b43128daa83870c0c4f041b18aca15ac1ef851906e20dac19189db142a28843a58df91bae0c0c6d941939c0a34942048dfc809f1e4c3c885650c5a1da43b185fb0ee24922026c1cf03c2079402683ff0c86013c0d891c303860cac0c9837106d60c8c6d48dc71bde376c78783030d86225c128876d00d64652128cddb1b8e0dd43c8836b211209e4706824f84a231120d8c04f0c8601340f281cf0aca15ac0d881930a32070c1278e111bfa0ffc6d48dc71bde3c3c18184e90ba6203c3f4853d110236643a884d30e12383a139c4ff1ca9093e70084031bf9070e6fe84071c0906c6026805d07fe45fa0d7c79317e9013e02683ff038501360f4804f035e013470b41af809e07a444d86c303ca37cc0e78dd103c2379c1398daf10ce015431491bd224e3c7c28b813504920bfc0d884df2232389a026c04f03d2226c36181e51be6073c6e881e11bce09cc6d78791052a360c127804d026a06bc7bd861705fe301c714429583d2073c0f081e5009e379c44d86c31be637441398daf0086304a139c79300a2465c18185170c2e06bc14a8e26809f226c36181e503c2) (ReplayFast.packedGroup 6 0x18942b38361213a186485786a71a4609446c380c71ac5094635686af13760a641284643882a174425081b50bae0064312909d026e04e45258a3b131e49d44b246258f1e072a2ebc78f00223e440e545d1882a06d41b8806d0bda179450b84ab0cd634e44cb8291144228443d989e7072e31dc4dc817720d225b220ac1b50b1e01b41ef801107c2007c20a81d108ba1a84042809f02ea244c2e88429142228844b6899707720a4497c45d1836a10540e8858f07c2117400f80110d42027c489801902ea02fc2f985ed0d760dc403681ef03ba09ec2e88a1121ba26e22e8c1b50b1e0f8420a845d003e00440e886a1013e05e41b881dd07c61e3c09b85730b6e17dc2f686690ec207c42f986bb00d2244c128806d07be122c2e886250bad186600c80111f2249aa20ac5f30bda06d435d858f00da17542dc82f30c32285c5088a21141a25b4356847f082918660da858f0baa0bcc2f985ed0d760dc41ef84290cd207bc0ee827b14ca18645214625a07e412482a86251fbd186630c86ad0d62272a30ccff30dce4092306ca3f149625cc43b89ba8bfb07c40f485d9a6a208f22ebd0110ba316e42d086ad0c1915be907817a836b01b42b781b50ade0dc42e88a7d0cd217622e8c7ab0cd229ca2b7c06d06e2285c3348a64882b02c47a443718ba20f7c3148427085a17f4250806d0be617b42f280190022007c32181cb0f1e0d8c1ba80010d761a8c1b8823f0146105405f856f0a2e175a2b7c0011b7e38947158d610c3237a21b8c3df0c5210b42fe85d103d60dc420ac17702ea24ec4a987b312c90dc631485fd0be617941ef8427094210b42e8864303961e3c351800106ea0d8c1b880190bee007c05f8e0b0bae145c1229139082a0bd43a087890add175e2f985e50d4617b435d85d68c8711e40348019002204e409b8f9124d624ac4a382830b6602c407083b912c917461ef8629084e174421685fd094217cc2f28019003e04fc6a186430f1e072c09c836124d642bc35382a302f5190e1ef8629084e1284216801f027e350c2fe85f30bda179435186430c8e072c1b1837500021aec12285171c4a38ac6b086d124e5191e1ef8629084e12842fe842d003e04fc6a186430be61794351801906c20dcc9358e090a2e078412246438be617943518a69146e022c32181cb1c121b6c6ae46439ac21b6c6af462980da23ca310c7af1439185e2db850e87ef04e41fb460d9416263c14992b48bfb0f7c25384268bb31eac53b45d794fa26245348a470d5a02c466f456f94ca19e451945178a2e28bc34089a88a2f19e433d899c80cf019c7fd4501877a367220ac3e31f590fde2dc857285e7006400f9136852b209c3e2406d80da0ffc0d74233924a1ec44894193832627f43da8a6e83271ef4179406d87fe064c119806c832724641ef81930cca093e96484090826405a0c9c29500da064c12784151cca0fdc37a8a5b0a46293c2ca920b09c7280c3da8a76882b399414a866507ef0f7c1f6ce61080e399a127c37703262432036c06d049d0dde48f87ad12490cae48f87bb11d90c862f985ed0bca17dc18d92bf265e297a18dc31b0f621eb4534431b94de1edc53e42f38f62282a14ac19307fe0a54257824e85db16643d0429587fe01b4119c4af03270f7c0c9823300da0a542048d2303950a56119806d07be064c14a8d2703950a56119806d07be064c69f81ca84af115c11b80a284670f7c0c982330396093a128ca3f14961ecc4f841cb87c20f8c0e5424f9cca0f7c80f8405202908ce1ef8d3f1a59078e1548c6c83a3163491941cb8ba2070e2e5857280db01b41ef8e610802398a0d8c0e7267106be00c801100e5068614d9190830b0e449b7412f8162047a079c3df094e199c21340e78116473a036c3df081e1024809406b89464ab2033d00109d23e2a030c31b22e9017e2c78c4080ab1d64287404d88d611a46c4404988da35ea022ca470f5a292a015cd25080a3802001c1851a49000612780010006072c0c48dfd1bb6019c015819d03420f7c1b8856b01a603346a98d7721ee01e40a58025227a03ca015c7930f220f7c7234001809a349400181d11c0e015470780030396376c205861d0092000402292668003215c42a87d7113e01b400086dd0056354c7058d9905e60b8a022c4df00aa383c00181cb1bb6102c30e8049008a36a402f8e11226a38140698d5300c2227c3ea806d0056366417980e680c31e4c3c786dd0bae382c36381b080bf1e4431c83210ed1011626f879109ca22147028e110eda011202ac40b0c3a000c0e587911bb6459c44b889f10ce1f5493384df0002354c0668d7700c23e2403c8167018236a40db81bb110a0a52022c6390ec1000e6e3804d1a4a015400181df00be1b0c44b8045025e06ba022c05500d6015402f86c3112e43fc02241b184764d7a022c05f0d86225c02a800303be01140d7cddb1c0a104c45c4045800604bc02f86c3112e01540ef806b008a06bc2088e00835f187c3238ddb0dca3802022c003025e017c361889700aa187c0ef8045082a37f2022c06b1bb637f40228e0d0daa191202fc04700aa000c0ef805f07fe102c6ed85171bfa0114706412f8f221e3c176877b1f55017e02a800303be376c45c80470006077c02a8ddb01a6225c28b910f1c2609247068d771aa601e409791071b52017c0d790bb1bf9)) (q (ReplayFast.packedGroup 6 0x35dc3c781d1121a01140e5846f1c1901361ef81cb00920dd41b5878f0be6179435286f50df2128c13e81af0006284405989b880931e3c0e8890d03960f7c0248e231c2a01346bf846f008901362b6855d07c2117400c801f009901262ae83e10ada117400c801f0b8e0124026c64702d501260e5804d0091171e3c781d1008a24322b6c78f03a224342f985e50d52382c3c7856d091238022b6ca47144a1a044cf443f86ea20c20e8c0f30b9e0742128c403082239820e8c0f30ba6072c0bb80f30032007c2e480bf023241e447f8049009a388c2378d7e8093072c1ef8e1d0092385208cc01f003202fc07981190a76290c0e583df1a3a15b46d28e208233007c00c80bf03960f7c0d781d112da046450841d187be35e4691402b805637f20e5c1cb121a07440bc88ed04a21ebc492425183a2072c48680f3123e172431241d1839624349a383e104a212942c681d108ba1a640b54251a68e094415488ab04a2171c21f93470396243407985f30bca004400f80a10c32173c2e486f320f21aa41b583630e0a0f5c3be8a328b8f072c48685d301e510fe2e388ab04a2072c48680f3268e17cc2f28011003e173c2e480a10de61aa421f90790116354a2e3c8ab04a2072c48680f3268e004400f85c70b9e172405085cd0de70a9c45645cd92be17cc2f286a9126210fc340808d1ac241e22e3c1cb121a03cc9a38011003e17342e386f3014222b4498808d00150946008801f04a227b449d80a10116072c48689f10902227a456c01924d641e41b18375000208f2455c1cb121a03cc2e485cf268e0064008801f0f1e47a483c80a706c249ac37790ae84a3072c4868011003e028412888ab113e28ec04589649157094451d81cb121a22ac079425184a2072c48680f311f222ae24788f30a762462128c01f002202840e5890d0f5e227c0e5890d268e09444a18a37011247a44ce4251839624349a3808b011a094244fc0f30ba603cc6ab8d590b9e172483c41cb913e466c44f81cb11564d1a081c0230022007c08148ab8046004400f832b09c6040e1d1859d25fe15445dd810f0205227e2df889f02fa16fc9a382f306ed227e1bb8919113e0e5c1df8c6c915328cc4ac89ad2462290a44fc2a9268d226e1b28ba6911f124c24c8a0c911b0aa41a38b88910f167439586ed821e0562323c173017d0b6e1c8864683974d1c2f985ed03961bc425186ed0de61b1416d832b110e21d216dd1f905b5221e2f28011068e31dc1c98391035e06a40fe41cba68e072c1bb4885835e176243bca1d0f5a288243aca770f5a29ca3fbc5f30bca1fdc35348678b4a171228bc51714d226c433e8a3690af06a40fc485592a60e2c2be9343028d20c6000823e8007000c703425d87160972415d07d02c5209e0368a208a030a6428047f78b321a9236ec7b1142d183619f921484630e4411845fda68605122ecc5d92042102e2058e628bb30f7c80945a190ba2232269c85b24511096355847085bf107c25442b58cce01ca11dc7f70b8908c61a183d68423124c2448a2483e707cc11d8231138a007c2f98d3904220e8c09b878f0bca008c00885f7056908c60f98d390476007c2f98211074604dc3c785e5004600442fb8231056b4bfc0d482c106f20d1c1e78424846307cc69c89ad02e6260c1798913051208c211dc2f312260bcc8fc890d03e605cc1d1890707761e3c09b859d1a7208ec0088023003e17cc1088379056a2dcc087815908ae0b7c3d889ca85bf17b42f986bd0032007c05e90dd0c1a08044cf423b8506271448989ad130608c68348a4283e70bcc8fc921d0b3a0e8c09b878f0be6179401185f70d4e0a8c2698159046208ec16f81f317d20b041bc83cd084b00642f690cd002245e45fd41f38bda179400c83e322de135c2d083d7077643345fd81f3084a19aa2d0c0230bee0f347d3837885bf47e41d1859d02b208ec09b84dd079a0b7a26ed2dd07ad134e17991f90be6179435382a3243a0e8c1ef814b09ba134c2d084ad0bfa109a2d0c3df095a10a2269c5e5004617dc269888721d2176226ec2f323f217cc2f286a70546006400f8173017a48740118011096201cc26e89b9142e0a3406a42f3855248748fc86970746167436e8159246e05cc99885ed05e632b41eb83bb0b42199c5fd45a18c4a168448680230022209c26ec06d09a6137497f810e904f265c506896d0f4626e2179d21d23f21a5c1d1859d0dba05649988625026e1e3c1e689070bca17dc443806d0be60f7c00f80e906f208444798667084e10b489582f303b209ea408c69523f11fa61d086970f3d1f5e1d091de85b734e416d41cb8b32072a265c14510ea132a3eac2850fa7080405a92028ec316543afc69724151b9e74d8e991d2a0b3c10f87988dcb1a5c93e46dd8022007c998855101451b561f18c9c8c930e8c0ac4647866e45822ebc3910bad190e2cc8cc08c5349540fc46258f1e04dc2ce90788baf0ad419b82f88ba30ad419b856787760c8a20ac6630e090dc623a88630fd506d6340923081e718a407981b484a3257c8f4893083970f8490b41b5882a06d41fb83710ba2108c12881ca87ef163c3c783e107c60fda0e5c4150ba212845178a3f036a1e3c00c8011003e02fc4be80b1039604dc7c88d370116254a128c1b5082a1744250858f0be617b42f2801907c20f8c32186bb0bae) (ReplayFast.packedGroup 6 0x62c0c486f5059a36841818db48deb364c1818d8c8d9f23941b4c3690272062c00b8021031e1b3a379c00f0042063c0c482f705ea1ccc08546e585361b9236ec1370f1e0e8c8424525859a14943e246d58f6a1ebc52e46cf864630a419246c9921e19ec48d46b391a2022446c46a992aa02244d54647866231ba312c33117b5124623f91e081ab035471c8e311c8a034c74644878b7e121c8d78b46890f121c2488b3e8c4309f422582768c3309f47f382b28bf7004c00480a08bef1e2c2c0883e86e30dc487a44778b5612141f38476841f083c99145f3a542122497b40dd886a12043f087cd01ba11cc03483e5085911262bf84488bdb12fc08e85128bcb4c9400688368bb316a431145cd81122f4491345c78b3a47e490e855d22d516f62c7872b003d15b61ce87a08acb3a0c28544cb8b0603ec265449f8806127c43591108abb0e849378c7b215e1a2c18d45438c6242bc33681548a2f018c87142f18cca1c0a172c5a905ca171211cc03b04720bc413f407d8cde01f421d40038006457a271c0030e3d137600190fc8623000c18844af800625e2256c00317410ace00182b2892f000c89f445d8006498222dc00324f5112e00192648853000c8fa441f80064a2a1fbc003248d0f8e001928887c3000c91e43df800649121bbc003245d0cde001924a8203000c080432b80063e02190c0031e350c7e001844a82ab000c0aa431b800617ea012c00300490bce1c884dc85bf0b7c7a6846b20890b7e234846d1e85094e19c831e8467186c300864483a307446fc41f3800207cc6dd8dc105a236420f9c8bb059e0b4c6cb40f3800203cc6dc8d49044637a20e8c0011b860b346cf41cb80e600d40ac419380ba450208ccbf701622f02081c2d31a7503ce000810301e636fa081c21f043a3582079c2211a81007e25b852909a900661b6835f05e9004600691088007004448680030656138c0c981030305004600883f701e6000c2e4862502f5004607980190022046448c853b00e6072c2e9801e8397000c510862113cd046607985cf0ba6172483c81390231040e1d192eb020500ae3ae860c803f0f7c01540038006007a0d7c337063d041e03480e0809b0ef414c909680070744486800303962464332931d06ed008e15489068007000c0e8804d003e0e5c4468918803f0744119890c800701342ce81d105e6000c1ca801f0be617940118011215e4874353845702b2043c0f982ef034d01360e883771219000e2f980030bca041c35481d1121a007c2568875003e07440e584a90cc60132083c003003e074417984ac8007000c5b989188007000c2cb81d1121a17cc2f283e10d4a118c0a586d5020e14e443a4107803e0744257400382e604dc001859720f2007c0e8890d0032004417984a300e616f40d781d105e6165c2f285f707c6135426b92370422041c39d421185520d1c8fb41af8a5a21d20b5c6630f0d01b61cb8c6c809304cc3c683b9219501163598378803f07444868045003e05ac1f0845d0b3201b4024401f809201140e8890d003e4cc4036c8750396198c035c2a90e05007e0228011003e027c1f091d10be617943528919072e074463b81f2809301240358a1703a224343d88a2080d7011402481d1121a01ac2cc831a80d7011402481af00d601b42f985e507c2116c3528397042101ae03585d8842317b492f41af808a01240b58019228105ae1f0845d0fee117a035c1d1121a120c24b8a3e809301240d781d1121a1264022933110ea19942ec404983a22434022933110ed01160e8890d0092223c035902303a224342f985e50d4e1aa4022866505e601ac45440458be617940b586a7055201120b5d02300d701240e5867702d61bf4442806a82d719dc0e582110e0219dc02481d1121a17b42f2816a842319dc02481d1121a17b42f282a902d7145c335933f0eee209c03686dc80d7265c506867d142d01262f985e507be0ffc035816b0d4e084421580491f82073c0f0902304a640842ff8011003e028c1ef86c9145e26a40468ee71d92231475e4049842217cc2f2816b0d4e01ac0e58011003e01248fc80a705be414c8268ef10da228bc4d4808f12a50b7e02485f30bca05ac35391f900d60f7c10884270a36074448682df0db629bc4d485a70446215216fc1cb209e0b7c36589a885bf004400f822301463bba129c1cb204901260b58048842301ac0b5821107be10a40f48fc10be6179435381cb0022007c0f780a312261b3c46e8223043a3ff2108c5f30bca05ac35381d106424cfc3bb891882d70aa4333804480d70744108890c808b072c38140038f1e0124001806d0f1e0744486887703960114001878f0be6179403586a9009b0aa437f40458f1e07444868045009a198c43a404d8f1e01260e88320808b000c036878f03a221dc48640038f1e074402480450006094c1904003809201343c781d10006128c1904003835e1e3c0e8890d07be000c43b404d808a074400c801f02d601340e8804902d6072c2f9878f0bca1aa402286ff04a70dd41b1856506d607440e583df083e1bec1eb877d0a86241c0ed8c15259d013615080c0808b1e3c0e883210be61e3c2f280450d52012415481d103960b7c37f404587be07440228d7b009a38640b582a907be00046de8d7b039638741ba836b04fa377c10f8253132105ae3c78320808b))) (q (q (ReplayFast.packedGroup 6 0x28a415488ab93d21ed451c483185ae07ac0348283110e20c415a874f1156038c45c8a29116221d245cc493092a2954458c2a9030522ae3a788870fbe1f8c45688ab139e264c9138934915b28a449f89990afa4c0a455c7df0fc6221c44f892d0306252c454c3970ace069c49389330f4716a43d1489f870e43d2418c18f031245323a7c8310e9d223e53a89c318c225fa443c915110b21fc0bf4877831a06241cb823d014d159e09c878f0acd21d6249849d1455219e2ec80af20f90bd60c7818907320bd242ac34502fd007e2c5801e9063022492747f7a47e4a3a3f6c7750eda0bea3b5c4b5099508660988849109620f43f1821926051d8e53a87af14e11cee14283ca8bbb16642ee46a98b6e14a42ea42d7814e0b5c47446498f5a281216bc2d7122a029c1a2817f0306003c00e86490d520e8c2ce815901464bac00386d58f7a1ed453546c98f761ed453c464985ae2454053834502fe060c0a68df70c9202f4354464985ae24541a2817f0c921aa636a8a610f7629e2324c2d7122a029c1a2817f269d108e044814087a3122443342d79062245215ac59d0c9105963fb88e4817b003c0108886814f029c1df88d5014e059405e8221868e20c205ec021014e0eec00b83bf024a0ef400e80bd0bde17e43b188e5031602bc110828711b1088678b8f29061e3bfa0b2c3bd11bd042635a80b502c9040e3f991cc81e71b1438040a781e60ad4053810314b1029e05382b50f1e29c2081c7ad14e903ce16b8221014e0ad4007801d021205e404f80f30cee0f444e9818912aa02244fa81031a810f463c7891a85af26ac15ac347014e088e1b183d68443029c1b19326843b26bc4d187b7134d029e007818d002e063c00e821d072e1b741bc8d5b24d619dc0b680a6843b08740c68017031e0f44110421d91b2087415a422186f204dc16b926a843b0e541c8821d05ae088468486650d9108862f385f903121cec110879714e10886211822304423eea211ceb7043e3b4215ac18d031e1dac1bc421d9ab642143f6821d07a2342210ec423056a0e540c486a901ae3f0410e88d88d53003c00e809f0bea179c00b80730cce1a947714423801e005c1e884231a110ad635482b50fdb0f4481d42b587a217d42f386a5001e005c15a8d088d530e54007801d013e3b341e888310d51108e21180728ed7003c00b801d026e027c93546cf831a063c1c9929f258a0de2350c6a107424a7a2b3c3bf072e42121fdc6cf0ed629e21b4c95b129e1eac4b041f3940a27e43d58a0882ff07cc359817e83e70fec48d417f82fe0d1c474417f82fe2154084c00f004205e4084417f906221540bb817911c20fec2f38017004217e41e983cf06d242140f987410fda049c2b3817f11c921561fd8855123521ae05892ec90ab1acc47443158e960c52429c15b02f520c60c5800f002e06248bc8d08904f129c95845678316063c2b347ed8a6e162c25b84d68ed71ecc53346f5855e38fa367c7b9121d1ace3d789208c53162c29b85d487f71acc29d800f002e01cc37a85ef0a620fec29b8021021e174c47088ef0ed603ec468853b001e005c039858f0bde062c0c483a3243a0564367877b0c511dae7248f69080a3daa37ac6b30a6e2402359c6b30dba488c1d1858f001e0084087817502f2056436788e911aa02141d2890f05264be447d46cf801e00748f492eb01451ace470800f0042042437a86cf11a2240418280fb02b61e3c00b801d028a1fac83180bf11f61dac05883a10d6639f23b5c18d031e02c49508d6925f91bd637a88d08e9f24b4046893e8deb008400781090dea238238fc4a10ba91bd618286f50d9e240447a80fb01163a7237dc4a70ba91bd6182858f0bde003c00b8d3911aa16e42ea84a100e6438436786b303160624477890101f63a5474b8ea31c663a7c77d851f10a51b3e39584da860b003c00e809f1a721d3a12ad21d00be05ea0e8c53709b505fe37988e106d20954474817f210a1e3c49087af123505fe490825511d2234415781d1060a237c1e287af12362eec4808bb70e3247bc0bf430584aa23a41d388d1070e07443d7891b1776240414587ec84ab23441c382af03a2008400b8305074a0efc1de8125124223542da88df031648d40248623015e1ffc78c8f01119a095418787a8860b0da4842878f1236248400788d1003a1eac1eb890f054e027c46c80891a990746010800f0de604241b480170d9e04943fb83bf210a1e3c37d876b03e61c7c490891b060a1bd40e8476b8f1e1dac3fb46fb8f1e1fdc010800f02121bec3b5c9d713aa05dc3d689ce8df7062c6ca83051b3e1e3c37d81f28deb1dac37a47f791c20cc447446cf8042003c379810906d2062c0c6818f0d9e1fdc1bc88e10042003c084818b03120cc447488311eaa3d4c18282cf1eb6209c7ac4831866223a40c5818906060c1c7ae8f61059e3d7c413c76b079e34223fbcd950606363a38fc18b031a063c0c48331059a23a46db83bf06f11b3e379818b03121b3c181830711a2238407d833105a20b3448088e91f5e3ec45b986fb8ed6248448d86f59a121eac154890e8d9f1bcc0c581890d9e3ddc16688e08d9f0624367833105a20b3446888e91efa3dfc07d876b120234245b982a91242246c3d5890e8d9f1bcc4704369801e008409b86f302121b3c4708021002e04e41b481251bda) (ReplayFast.packedGroup 6 0x22a444288f70e6a22c624088fc915315842c6888f9f722632443c8850ac2221c0ba87af1319221e4b187af110b23ac0bb88778ac2235a438c5b112e1211e09887d2900305dc0bc89288ac31584491473587b6039e973858701cd19361ec83db0b66435c9504561908e16d41ec83db0ac211e42508a23016220022b0c84711ee158432686bd9a7216d41dc83d907b623f446d80b125421fe43fe87e30f9a498c23988d309160e8c35e45618c9a163c36785d50ac615844388735120521c642388f690d34bac42ac3a302f51cd669c87c1218637dc39a4847908e16d408f87fd0f9a23f41ec83db090211ca400c47310d2200408f4847816223f2421d1a508851f4e1ee83db0b0e022c8d3435181620d42326c91d0de6248c1dc85b511d61e2c09983dd07b605e446988fd0b121934950471f8b1a1c7a3cdc13307ba0f6c2aa88010fea058c06581468ec716242c289408e233e0c42146f38f5e248a367c53b122d1af697589108d4b022433e925317921fc206dc0db0d4a1eec3da8d128d4b036c3528cc28d670acc0b846a58f5a3312351c29b06d24b7a33dc2a503324c7a337c39303c519261ed83dd107d17e6344818e8beb10d40b18ecb0ff1042e5818331165100e601c90db021517be34c90a28bcf080414392068b8f161c82d455d850e080494e88470d41150e1b2908689c71c2487344dd8c1e19bc0c7400f801e22c2130c00f04c113160078886895f003c2a144ad801e157222ec00f0b8d116e00787108007003c0014429801e138a20fc00f09b90c46007831087ef003c25743e3801e12b2159c00f05650f86007845c87bf003c22d43d3801e10a21bbc00f083d0da600783f6866f003c1f1431f801e0f8218dc00f07bd0bd6007837685af003c19b4101801e0402110c00f063d05560078154831f003c18d4025801e00920c6c0512251062e89987a083130d743cd871682ff12d443840a3886a1b3a010c6b50fa5005e26280311151003e00782d70bea179c0c5818d0042063c0c48915002e22140bf885522a622fc82f82f520f61ccc8a886a2802f028c00b8915001e088210ec39d0e7d050e1be814283e7023c9699252803b16dc2989278801f003c35981f2801f003c00e82a111d107ce051891a803b028c0f9829d001f003c151801d014607ca00ec2a5001d005e3248c84801f028c00b800f02f20aa400385f914f21ec4533400f8146005c1ea83d310ee0f3c2fa85ef001e007404f888f06d21af410e90850cf626bc53c8a6701121abc6b2467b911e1bcc00385f98f6e22ea10ec0a30bce17d444786a5001e007404f85ef0bf204e47048c830ec61bcc10e80070cf622ee3d68a6a911f0aa400b46f3802e0f541e981770de626ac44792b912a921de4e389c90f5a26f445d89c28ec7271c4d7895b130a02240578d36802f028c48d82ab01460a0c3248763002e4d923b1c76313fd005e468818b001e005c0c4866502fe0d140fc86b3132a282410088d502ea24dc039928f0a761fc443b88190d4227a246ac20112ce31843fe8823061227ba468c9b70f5e272237dc58b0df5231629d9278917705e4379c6f302fd1b2625b85290a2519263648649141122e60ce935291630e5c25648ad8e0619b43824261817602e401284dd04c122ae332829f018307ec01b81f480ef01dc06048a981ca352a15ec757057a0c9a448c5630ac21cd498490c2910f1654395881f0d1e1a0c3d0877f06ba193c7c7831a90ef49e443ac5b902f5213e14d9082908b182c304879c8df714d437d412b801a0024095416f82de05f2418c7b50f4b1eb45954165891205920c9c41903251d3e14490688d53162c35445ed8dd641da21fc5bb0bd90dd61c99348835f0eec0d7436386ce0dd203ec45100f90b9e1b1843e829b0b9c0a6810c842b0e2c10a40f7871603da372c3af1e15117693f845c8dbb213c7ab431987820c6220fc3c1083d1b562d68844869708d4968420586960812367c5ab20dd1a861c692868acf0edc62b42dd80020b7224bc3bb11210dd61ba8496897712ec26b43fb840e0992182c28710cd09163c7928483e70fec0f9414387564a4470d40bd87421b92053c33122d1028e443878f01460e84053908524e20a8c36740a781460e844438189014e159c1e683cf269a21dc350800710ea021405e890f0f620a34433898a817b0ef44e487b11381029e05183a1110e06340c481430d2e09148fc83048147003c00e80bd013e1b7405380a302a2221c97581438daa001a053c3cf014d02f60a180bd110e1e943a780068f4b050c05e88870daa1d3e3a792ea82cb0a1c05992d88287221c2b38877079e1b740be40bd8f1e17d42f382d7028602f41cb8567079e42142af920b0d4e1be4150923517b102f605e81648e9f0e8c0c14165910e060205ec14305ae17d40c581890e9e1b741d182b5078605940fc921d05de02f41a4474f910e060a36ac6d514121ec44fc41659aaa47e20a1c2d7110e01a40f5883101ea1e944848283110e15e4249874f01c61f7c3f087e3109a050c0b28183115224b20b2c8870b3a1b741d283cf03020f0c45588e924d2245466081648e9f1d3c04686dd079e22ae4ca87b513651e9616b888714521e943a786dd079e22aa3d2c88714520b5c03482830bea179c45886a710ea038c3ef87e3115a16741d18a310f4a4bbc05e48b1910e)) (q (ReplayFast.packedGroup 6 0xe1cb800287b7196c382415582aa245a1a8c59504421e720aac1550a22248c3d6891c82ab0d443fa892302aa14442be813107ba0f6c3c685a70aa90d4624e8b7302aa14441a88a510f6229349988a2724a62684985889f13990d464918155028a14442be813107ba0f6c3c685a70f62210442c835113a247f466086770b321104516435182aa14442be85a70f1a127499884c50b860d4447b44c5a6620554288857d07b60f742d381310f1a2104436923b1116171426387190fd222c4912899a893b23ac28887b5124511ee40f852d098a1a3c34184438eb21d540c741b1841a107a0aac1550362242a1ecc5bb063e05c21aac6630f0e0c4427741b191a606c449183d911ae05cc1aa43d9920615dc2d3878d02b604cc32488d886ab1ed447541b187b206c4221857b0b8604cc1aa88fc8363248c28887ad03610dbe99881808363248c288849d036211ec0b9856106de25d45b9898086df0f1c2d383dd0aee487438c84c710de222c2e2849306dd15862b093310f6224422b0c8f70266169c3c683dd07b615e442088890926171223dc49d0362248c2888173130e0ee423d41b1924614440d889230a221ed4288849d07ba0f6c2b089eb0af248748fc8a010e3219dc91189f3098e21cc42e8441892611022b0c9230a22127440887b113f514460aa890a899312fc08e80ff229512760aa894d093a24e43da8962893b258c0aa894d128a16941ee83db0f1a1eb43d8895712ba25445b98397266225245d1894108fa127426387190fd21e7c49780a50cee02346a791a6893b0554892894c88f7291424488f282870a3c0a143d9923a0e8c1ec444391ae1eec0b988ea87b32eec48b436f92de25a4998849d12f506c63da8a0682ab06c40bc815507b2234a0aac36f098605542b0873511e10f66491836f0b0604c422181b102aa0f741ed878d0aaa21043fa886d028a132426380f50e32241447185d707b1110e0aa84430b6a16bc5294443836205dc0aa89770b5a26321ecc78d02620f643a588e686df0dbc49143d987ba0f6445d436f88f623ac1b781b1122e240c5b9856102ee110c2c48a1b130e0ee446e44438262235c3c683dd07b616d441f88d886df05e44694155910e05521aac3dd07b20f6c46f80b10b660d54388415582aa06c623d88ea82ab05542db856102f206c423c85d50aea163c0bb836f091e25ac50d8a1f199616d41dc838f0f350dbe247893c836305540bb81b086a30f741ed81310116210a0d8c351087a0dbc367844312c606c453d4443887a1b3c1ee83db0f1a1444098808b0886216443088410fea16d48d8898686df483c33b836f0f1a21c4423851190020ee4326436f87b6258c536858723d2110460b89b486a3248c1a8920f0cee234c3c6813110e21f4a1a8c43d07ba0f6c367835112ba29ec4c3813101161e342da884286a31eac4b181b187b606c20aac8f702ee16dc2c692790baa11e4488815506de144408983510b1a0f643c7920f089a37ec2b9436f82ee0dba0aac1770b6e49e40aa836f896e235c48186f30d7a248a0aac1550ac205dc2db92790b1a175423c89110276005487086370a26044c1a8878f2132483a0aac5b724f216342ea8155089a1d8a0aac561219e05dc2db92790b1a175423c891102aa044c032915b024a0eec1a8878f241e15cc22b836f24d60f5419241558b6e49e42c685130c6e1d8c37983970d1205523b1d20f0de50d461ec83db0ec61eac4c6835114911d8e1ec83db148a0d444c346f39222248c3d5891c8d9f1d8c4ae858714691b262db86c884cf099c276447b88f623dc447851b10ee1b3c48b853711521bcc48e48a982ea0f7434a887f1e261c6448188e30996234a367c8fd0d9e121445448d98ff22392447c87711b2163425292790ac616e490b8561111e23c41d588db11bb23cc2428a4491b7236c3d788ee91b7121447e488f91ea223a46cc47b11ed21de43b8910915323b446b488580ca438239ac9030a3e2412326c8df128911ee2b0864d143e1cd4454898d0756292423d88de8e6b19342b088f902ea236a326c7351152238446c88850ac2237450c8981148211ec32648dd8e564d82454c8d90b1622147dc473588f222a40ba873511a522a623c88e111b2158446e864d875a193445488df128a0eb446f92231481237646e89292446260247cc47911dd21c62da887091eb1ebc4c348e191c2158447a864c91cb239446b464d943e25ac50783ad0162120432648f5891e23bc1d687af11e7261c46f8a4491df263452488ed8756237a474c63705f923862b0817511c21ebc46dc8db143d238650d88a912b923664708885078e15840ba88d9143e24f439a847910ea163c3d78a1a91c3248c1d688e10f1a0f6c1ee88d7026615fc2da883f0ff2239609788fc91c325d42b08a13091e28f446fc0b10c992376454896a91b722a44b14885910a248a46cc8a911a522ee32491ac9153123c39a48878a62245a442c885110e158424788f0910f1cd445d48858f1a16d43d78885120614dc48b48858266146c43b83dd07b615fc42087eb10da131c38c8911123a47a490e88db24a6234a43bc7b312451b3e478856190ee22a4442856108f21cd42b084a111ed15862b088d70b721b3c4688887123923560f681eb086123462c785d490eb21d42ea48bb91ae22a60ba88d2910f1b3c44287af110e) (q (ReplayFast.packedGroup 6 0x664152905e91d716743ac84ac8d3f15648c9468d8d3e1a340c7432b86560092473c6c50dfd2396103829704790fae30183ea8ddb12f438585188817408420590128cbf2c641988b06897f156425f86ec8cab195432f818e8d670f1435948e3897a144a195c32b2241238686791b9212d237e01a82b491bb0fcc0e0863c8123043c012809105691c5e25e871691b7006c25f91c091b30e7c64f469d8d3a1cfa46bc697109d21be2bb886e91a70aec1224873840e0a6c11e486f8af2335a433c48909263342415c71b179d1e6e55c87ad156d19ee5f887ad17dd158619583788a7b4304247c7ad0f622df2031c063004910865b68649014e16fc074817d077e1582177c2a306822e22030c0610cf60da413c40e996da20ac32480e90506029c97f859d241605e421082b505c60bba210c82b0c9203a414180a7243a16743af8179246e0bbe1cb8c77084103a607486491056029c99881790f362da2074c649014e0e5c0748c7716d903a624780a701d202140bc82ee879b0f341a091b285df2da4557886715c903a632482b5014e20ac90e886f072e14f465682ef05420ef42ce875f2416123c09b878f120e03a41bc81ff0c92029c1cb82a1120e19dc9988be5026632046838c25192e336415783850f1a0ee404691b490df1924053882b072e14f41de81e290d30054004810e8a7b1924053839710560ad4434890702f248742ce875f246e10842478129014e19249988bc701863bfc439909a88430e5c4838b73068e1994108931f03ea3edc3c38703084214f2434c0a7055220ae0538179000e1be65b587b116e11586151806c891f05cc053415586d21c02053c6490fca029c434864902aa1f940538b6d094a163c2dc85d523d21a54408879d25d60d6c69e878f04064ccc29d871d0ef61ddc37e836908be4bd411c9141225e07e40b88321086e03ba053c0a70ac205ea053c64902aa1f9405391e916460a3c56540a782aa16e43f28561164619248f480a50b1e029c2ea848f0a762db2247cb4310de2db443f853715260434599848f1d422bf407d8b5c814f19248f4886f0b1e11e4005882b0df2029c66c46f990de0294324839d215e1be4762482ba3d221bc005847910fe2d0c053cacb1526171c0558b71075a2d4405385e724422b92367c0b1105515865b6864902aa1f9490e91e910fe0c6c32788d305061b3c35c81bb02ba15843b7863c91a719240ba91e916e22d0c5658b51155e023442348b18d120cda3f2c7e516d5207604492f88fcb234c59140a795262bf458780a715951c4605885b3025e1ab462d415582aa2da2351c6970fd231ec38e86a282ab22c432481550e221ed45b847118e224bac1bd85990d2a1e744088d39173a302c9168caf0afa02240a384890fc632f4445820326661c742e28cb506d2148c5d88ca88e23204469c87e50f6a1c423f2cb9d1816235c6274155916205540c145f38116114e92e92e682ab19242ce91f90fae19dc59187b508a6309c1478cdb02aa2f9c673808d0be50ff62bc85230b8a16841fe44538c92336c6138d0709260a3c1bf808d0636339c91488610fca20749ab80df0456319c05581ff078a1ae422948d782ca32ba469c7b316e122ee1d192ff1776043a458c8b1197233fc3d98d00916322c43de87b51a0522c665d87b1197d223e31c87688d9f1b3c44748a999ea4c7a447cbf90516302a443c387028d20e60598838856f125415b4877a66e1fe2439cc65184a2f943d18cd890e34c1c99c486f90de02340458b8c90df306c0448ba490db1edc00346498c922dba179c34103320bca423c48101621f4a324c6490f5e2dc241cc08b0fb920d633287808cf71e4441c4155875a0eac5f340c582aa0312324c649164619ec41a884702f205dc5498b71155e2d4409787f90fc646c494780850bde2b2a423cb6b16da05dc557817915264184565808905224a3c3f887e110d62d4241acb230c922d0c0bc8a93071e2dc40bb8aaf077221b233dcb230c9219ec5b68ae5108e05dc55780af02f22a4c5b8811f0ff21f8c94788351595211e572817915262d0c423838f076a21b694b8b508cf719ec5b8484782ee2aba288c7050cee0f7c288484385420e4c34c8375040e1c140f3823e906b129441a46bd854e1af241ac2a70d324d72400c33b120e0d7487847378cee111a350c53b0e6d0f761c983dc8c33160438d8c0c88cf0ef43374415878a05c21ccc4a70829068614382010d41026e1e281390d320e64103829b24fe068468682e701360da423386188fbb41648d847d3a0fa047a2a7c28700410fee213863725450ade05780df0fba1f7c831885b0a9e188a0d1c29b07f503fe14d8207073e0f1409c927f1a1a068c1b4827d0c3203fc23382b70ad64aaa393c0850e4d1e7e14583a904024a0c9344441853211023cdc489092633323b1c5390e6b128c38186b925451c466338bb5184e059467346f3854e08c2367c28f23e519263248b708c9b0e3432646bd8d3213ba33dc7ab16d5196e0cc907b02960bca324c64916d1193610086e48c931eb45b745d78df247e22d7c59d0ebd07ce33b81f284971fe43fd87c7106a092a248c5b3092115d6332867b0f0d158613d88270a2d1446862879889231ac405a850b21aa1242263c5a708fb11f4262c4350a1602d435a91dc893b14dc93c4441868634521eec2a717d1) (ReplayFast.packedGroup 6 0x17361db8aa08b8f2d6c577850b1571167e8ab8b3884830a3c2e341d383a609020b7c5cb02dd15861d088d68a8b1b1c4364421809a1082295c3850dcd08661c582188a030dfc36e43e1853e0f8222ec31b08b9134e1c585cc898f15f42e244b187520eb462c42e789621ed41738aee89632b6c173c2e7098e1ed43dd8b850f6a2ae43da87bd16fe2d345ad850b0ff21ff43f187e109a6154425844d38f6a1e9454e925315a9131e1738aa7163a2cb42638b1e85cf0b9c3dd87b5170a0b9c3da8aef05ce1ed45a682e70f6a466c3d291f90cee2d6c56a84b1011a134c3ef44b1863e2b52222cabb24a62a0a18fc08d050e4d5a177c22b05d721ec2e242e785ce04fc58f8adb163a056c854804d0bce2b02173ca89163e2b6c02681651581040e1c58131055e040a15fc5d7030509061208c5105222fca120c28d050e303a104d33d0e62063a0e9c29305160a3c5fe403d839a460a01dc1a9007a00ec15a41cd8066237a0a9c1f522fe07ea05ecd5b125a4c6204bd06702f902563ac863c809b15843d2800d06ea0ef414c8207072616fc727804d034617bc8508095096205f442182b30b76113c22a86f4809b1e942df8561012e1afc3d28393001a0dd41a08299120e081c1de85bf05d624542b08e4f012e16ec0b980bd0172059c0dc86970d0e0f4c21d879106f215cc026859f0d3e146429588e0817b0dd428081cd017a23ca04ac3930532081c8508851077a111428080950c6a073415f8933031d01361a083930e2631e48aa88e5039a4224026400d82a61e94151800d04121a640e9400d82a60c7c00687a5012e16fc0be82a31a720e4c13283670d3900363d283930546241c0a980970b7e04e42dd83bf02e60f5c177800d063e1a6417386ff0e02197432981e7121e1b4c120431f82a6082604b8d390f6d00361c9817305de0efc00685bb02720a8c48386c11272269434c82c105ce233c96d83790d8a0824319831f0a89054e3d285bf02a605f404b867b0ac11afe0be867b8b5e23ca0cdc6b506e1054e3d2856102a6066c04b867b0cce4c741df83930d3b24c41eb467b8f4a16fc1c983bf02a60f5c0cd809709521c0434b89308ac3025c493419b83361e9406182a302e616fc1c982ef077e241c44983d70b7604e490680970ac226947d392db0d8a18cc28c84b70d3a24c22b0c3930546241c49c41e58cba063a0cdc19b0c561afc0a986ab0d821b1410587a5072608fc04b85bf03ce0f5c5c483bf0cf5066e0a987a50726241c0a987a5072616fc49b8b8903361b040f286970f4a0e4c2df8b89012e24c20cdc7a50b7e0e4c49b8153171224bc4d2817d072616ec1df800d02e23e9c09088fb0002066c2b0467b8b5e19ea49bc7a502e6025c36085af126d24e68448631222d24de355867a926b33cc3d68cf08cf719ec2d489191692165c2ec87fd0f9a11d45ab493384164b2a498cb810f5a42d2479cb830f5a2e0225fc5150a1e442c25b84be8f6f2e043db8b7a83730a64103839311e5025628081b9012924be6ad8029125b19dc6a2492b8d5a2b82494c5790aee3352493cb83124b1ec45bd49239e5e032476b49218102487a48fcf2f1fca033472f44d7896e135c48f807289af00d426b491f80b201748f148fb83ee4db486641e583ca23ec12048f3a14623cc11f491387260d1c1518b8891d72c645838bdb16cd025e0a980970f4a0e4c2df891f171107f605781fc8037006c057891280372f7c0598bcc801b006c006920d07b122a617185128d1b33b43d68cee89631e4434682e685c7468428741fd8162317204bc7a5012e23ac4df87a5012e054c2ce84ad243a23ac8fc8d3925fe2dcc2a88173072616fc25888a90ef61ddc1ba83d706ce23640fe8c8f1e064b0c04841fd8d82237403981fd05c60352454c7a5012e167425688eb0aeb0d1c67b415385461e9204bc7a5072631dc3d2853d012e14cc1ee8153068615d20a9c7a50a7a025c3318533054e0e4c48f83d702d6434c1b383f70486054c0a59239115122e62bd85791695196e38188ad0d89165e05780b31559025e3d2853d054e025c1a186f306ce196a04bc7a50a7a0a9c0b983930b7e247c65683d701860d9c13284a9117214b404b859700e6017402c88fd07ee145245cc5bf0f4a14f41538393123e0f5c1b38265095232b433288fd11721c0c45683f70d8a3e943c0491f868e1e922cbc5970a5a12dc25480d50296135a48ec5a90476176248dcb170f5a2c6248ccaef0f5a2bb248bcb3d0f5a2cea309c533068e26fc9708669263e184c22148a98a660e4c5f489bf25c219a445446118486184411e49158ad647fc1bc49138162317a487c4bd23fe4b6c0c7490d95d22bbc5508ae10e222b7a473c7b517051e96481890d0f4917f62be85230bf91e96886919b121e1e9409f90a691731a4c2f085df054a22e447349118826398a487c903120a24362a8919a92172d9c3128a9c92130d142ba49058f6a1eec5c24903a1f21ed43de8b7e91eb240c47a8bd2920702c40598bc492031c0c380864f07a523fe2ac929291fb0a949ae48fb80663f3a47cc6370c5a10ba47bc4b70a1e019488948f5815e313234ec3a10ab212f43d0869d215d23ce01d8f9c91e32d34583889f15391bd609d931486570cc437a40958656025401248ef85160a4c57446738ce64862415c82b17c1042e0858b1491db)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2a9c3d98ab8891b163c25684ab0dae1b6437190250c5640821f6c2070782234a11bc6b112562bba002c8dd056e163c25684c1074242bc4878657046a08dc10983ed07fe14ec36088df0d6212340ea8004891b0ffc216863b000b40c47728fc71fb6180c9b5802f00090fb61d0858f215e08d411b8bbb10fe04342558875114623ec2468fc11ed6401476e82cd01162a12127d2f1049e0fb2487c88d0d82237c3588ff28a2b195c0ec8dca898305ec09c858f24de12b41d08bbb10fe42bc34587a10c1e1e3c10383c5048a0a5c1e282070b7204e431080b902ce10ec2b980f10582130419b81c50a6214543199096920f2c7c3d98b5a920b2a2459080fb15e523ee58d87b31679238631990cf04f5237e56d87b315dd1ac635886af16b5237659487b317051b5e7f586d70dc23fcc3158fee911b0a344778ada90db2bac55a849116ad1a96551849115f119e62238b52856f001c3f9888d0cf21fcc15b888d0d4a2b3c0bc86ff0fe2217443646a58f5605e456a8a9d092a1a9246bc08d01162a0215bc88d056e19e2455c177155519e65a387ab16990ade0bc82b70cf20adc4468a9726721fac831839316fe31845bd8c7715d119e60bb8ab2856f22343d58179056e11060bb8ab8856f19e42c28441056e022c54e44418cf20e4c14c8b83153a4ce42208be901161fac5838b1913ea418c38d8e1b0e322d9c00f8b70856f2bbc14682b6911b2e145be8b4b02ee2adc3888b5890f705dc55b48738fe221742238b1e90db4a745aa485182ea2a6a421c175157120d60ba8aaa8fe71ef43eccb2d16fe1efe3dc8b848f7b1ef43d587b316551ef659387af16f91cee1bf83a90e751ede340838d091d1a3685c868c8f4b1cb48fe83390d1e1a0c19b88348e630cdc3c042d5977a1eb45df42618ffe233463441b1867e0a7c0db88ab04c2467c0d882d487df1bbc8fc406d8cca1e1a006c5a30b4a339a001c003001a2c743da8b4c801b00340018b470f622d32006c00d05420ef40018b4d0f5a2d2c0368b488007124c1f78003120502a63de8b7a80070fbc001804d02e619440ad80a90f6219f4852923116b502a65aa935b01521bfa328cacf0f622b5223dc50d09fe1dfa1fec29f25bd0fbe026800d0b7e194434e873116b62b542d2808d170611ec5b3818323f20c6c33b83fd07de2cf2398c6510f6a003434e8b2908f62c840268ac1011a169c2df818323f20c6c33b83fd07de2c6a34ec831120a2cb2328c04d001a000c1e281730d3a0a840368b570e261944054469d82e6013434e8b5b15aa2a740da8b848d3b1eb45698b591536023492980a98fe22174054402b824600aa2cfc35d25ad000e001859f154e1ed455c459f800600341de879b15720e5c3d88ab503c62aca001c00d0006167c29e892716fe1ef46438b2c8b3f16fc0c0800d0b7e0ef43738b83000700343da87b1000614f44938c87164d000e2df8181001a16fc1de86e7000503764238b588007003415083bd07721e3402685a9026615e42df88f315a21e3c1cb8493125e02340be8cad243a47e42ce860f0e62171428d80030b3e241c1a086670d3a2c0c39f8385031607fc5ab80dd0fb11d9e4238b56800723cc8fc8683243a183c3e0803b00051cc64449063025e2d5a389cad124a62a6237fcacf24a62a5a37ac44716b51b9e3df81e28da70d040d34545853e1ae49a5422198721ed4608420d8b7e30cc2a2410198721ec4618400385420ef411080030d72194c0fb827b04f2015c3b3820d02020ad235fcc390f5a30da308c7bf17d1000e0dd80028baf1ae42eb4061840e21cc98c86110002018234ecb15055e2c0a173d0ad098d00360068adf001a0b9c23ecaef0f622ba2173c00d15de0b9c23e869d16e600342df85a7009a124c55d8ae3011a1afc8fc831b0cee1d641fe89bf15b91afe1cb888c81bb02c406e469d801a246223ecaeb001b00342bb857905ce1a7423e8b73168111f60068579009a307417386bf02e60a1c2bc847d19c11afe2bc857d17511a7645c800d801a2d3400682e70d3a1e8c852869d02ca2d6a2a2cc3b0a8a30d234ec04d15a918d63c5909e891f494c0478bd0845b0e34340878b24a6023c3f587f113ea20f440c822c820714cc31a400d8f6200345a3800d05ce1a7408186d30dce123c35f817315551afe173800d0d3a040c36986e70d7e08041db878d16162bdc54682af070a17ba247c04d158a04cc5858af7091e3182373c2e70d3a040c1cb83bb03c51afe0268ac48207013400682e7183a040c5eb8173175205946684103850e040a34ec00d0c271eb45a545ef82621fcc912448f8d3a1fe223ecbd702070084668400d876e1ec43c682e7001a0134247847d077e05cc4928b7300da121c1418b61159e2a5c10092d909a602ac33b87c923fa2c4c0818b0088fb003402687b115661e8c567400d85ce003435f804d08fa47e490e92ff06361a0c347803b0c9e0aa41a3849702ba184c2f78fb7042111f635f82e702e611f235fc2e7001a1afc1cb8f79077e078a36ecac7098a2a7a369c72d267a47f41a182f50cca1d643c046bf8f5a013435f8b5902ca2b4a35fcbaf0bce2e4223ec5a70f5a2d6423e879a8d3b0edc3c6909e801b0034568867b8bce2d5a328c08d01162e3a31ac75d067a05aa2f7c31b0eb2193c10888dd039a01ca291cb3d0a462d9a2ebc6510e05) (ReplayFast.packedGroup 6 0xe8638e887f0b1e043429b84b885c321fc0ba91f906361a3c01d86b90c9e0a7c0dd8545104e07dc10bcc9922e5041e015887f020e214c4788ab90fc6212c0d88b190cbe085a083c28f10fe05d48fc831b15721a3c32783ab00760a7c17081bb0a8a2d6c0fb80ab0b66041a015c02b06332e0c184c7af170103760ba80dd156d00ae568802b0b1e2e0c1d6830911ae214c55a8a990e260a3c3f8916910ba0cbc18c8677215e0d741ce810b024643c218cc587088e2d5a015cad1014e2e0c1848853053e2ad454c8713051e1fac3fa88c3005502b639282f4805704c42d6878d00562c0c3e08b63096a495c5ab402b875a45a419783c50f1a0b0c015810b03fe06dc33f80ac862b4a5c5ab430982ea2ad45c1808d051e1d9a170c48116b50a5e3d78ad280df01bc1fa4241855e0c52102c045000a090458e8b4d058a09045628b1d15be2d342588297151a0224098878d050a0dfc1008b3f01661ad4184879f237620845a4881710fe081457b4297852e0b163d78b4a852f47e433b88350f1a2b14142837f040204cc0578c6100921fe483187ff102e212428082e10e762c2c5a482c50f4a2bda120c29715b62aec577878d075a472c04687af15da0c642228a830fe21fd4098858722d22174575887f15ae0cc456c8ae1086a16c42408847088e15541208aa10cee02ac3e4881f014e12d45714319811a2bbc570884707410a5e14b8b2d1582179c58f429786320a5c3d7855d16b50c661f683cf07da080414283d5050a08041d483f110fe0c643c685e7151e00ac57c431996b60c6447843f18cf62e0a1f6c17507da2b5454f8c610ffa1f346178ac687db080414283ed1572481c55643ed811a0a1410083d523f219dc90d881520c631842e343d5970a481c5ac43cf91ae2b1c540828b08a50c66779831e86031ebc5a642978f5e2b52144c02116b1062e3a58646808b01140c586cd051106e610382a707261e3c2d7875f0d2e15843f48cad0abe06e48aa831907990a26022818b0e1e2d145738ab116f231843fe87cd185e2d4a0c5c005008a062c5668b4505122ddc1808173152a494c14b87f086030ef43738b74852f217494e8b528513062c0228005072e0ef4144418b9962062c5588acd15ce08040228b45070a0a5c5bb868102e62a5415bc287091d0a5e022818b15620efc00283970513078c5ba418b959a2b9c0228b45000a32c40c58b7716f2318498781a083170e1410080bd16220abc0248b78817b0e5c011408f811e4cac9294045800a2c945ba8045017a1a8c98b40bd817a2c445ba8b25168a2b345bc818b15fe484497f91fd0f822a5433b8b5f011e494c3f88b5310ba10d4224418b96f2484419883a7011a0a3c10b916910962a5442d91f9244619dc5af857f0cf102f60228b75000a06c40c0404595ce4ca45a28005008a15440c1404596f22b342f38b528057161c04780f722d1001600382b7000a00ac0228179017a2d1c54b8ae916fe161c907867702ee2acc630808b0ff2216c1f640bd82f200ac02280bd10fe2dcc0c58adf169a2a3457b8b41028a1fac831824598c222aa0c5c0bd16e605e443f810d0056011490781770d82030c48686b10b2e0a343528ef91e4e08d41ea8f15059a3cca05ecb49005601140bb886c808b017c907860f072e163c3c783bd0532081c1ba80bd048a062c0bb862110fa3e9a015c02b159e2d1c9078677011a05e454b86ff0b0e0fc2015d20f00be183c35386710cda0e5c3c7802b10fe2dcc14b8179021a0c045628adf169a2a3457b8b410512080435783b70f1a04c41c5814501f63d9c3f58d9b079e0112180c87f16e6043405288d706022aec56a8a81157a2b2435780fb1d4d0c0623f828904ba0804547830121790a5e643802b969205e42464005856e001414b8acf164e2d1c5bf878d075a18ec43f8b0109ce2a5c37f935b0b0e1fac3f887e310ba212c0158ae904020a1407b873a8057418c2c3813110fe2c041d6878d0b1e0a3c934832f01ee0cc40ff8b13095e2acc0158b6b0b5a2d5421a8447108219dc25a881f16c112be0db83c1029e047c08980ab0c1a43c4140835d095d139e5678b4702ea2acc046828f09cd18ee14b8b7a89cf211c5aa447f8cfa2b84541847f088912463d98a9c852f0a5c58e8ac10cfa02342488a890b0e21cc9294491852e2c740ba8aa7165a1c4458f4297852e12443d98ad50cfa1ecc46b8a9d0b0e494c256c7f110ba1bd2248c17505261ecc2608ad50756023497c8b5a891b2b443898a9916ae19f423fc7f10b0e023c21a847f237d0e860ba8aa0800b0adc1d0858f000a2d1c5938b7b23e21cac8578b610cee123454b817515662d1c2bf8b55220a4b8c3fc885b23d912362bf808b25ce0fc63f8885d07db111c5aa4005800a2c7414bc7b31699024643f8af680df145c4704005856e00140ba84c100de0a5c46f8491120d01be46e817509821234037888d0d82237c06186b1015e3c9a037c17507422eec2c7926f215e1a2c32a853b095a21fc03783f1084d01be2c7853b02ea21fc2e5820724de0e84857868b0caa12b45dd81370f1e23640dd83f1085a01bc048887d07da236c13d812901d212bc24ac0670dc640ac81a84e71f31019e0338f8709ce3fda1f8c1bb040e236431983f104f621f4048448d91ba163c2568495091a0a5c32b84ab20421b4436090248983)) (q (ReplayFast.packedGroup 6 0x1b41ba8061068e2d22030c17700da0e4c0308c77156901861c98c7723d20e4c1538177077a05e41ba806107722a6403f838f062901fe045858723d20e4c1538177077a05e41ba8061077216d45ac8205016217d2030c20716b62e1454e85b301620e3c1b892970d560ec46c08061163101b60bb807f15be2aac5a68b4907ba2c2c59f8c2d0e8a1d2c5a18531068e01b203fc177054e47a4051817900fe2a8453f8ab7155a165c1c785b1033501fe2da83b900fe08ac4388a8f04f21312051c177157205e405140bd962e1d2c5b740a3854e47a403f8a9d02b64ce43f590630b8d01fe5ac85b300fd02463a9862280ff2a6c57686230ff21f8c44f8e03160a03d4179400b8056011400281790122028c073800b158a2a345a5928f0fd6418c59f812f1155002e051807f030a05e40058a81052e2af41dc8387252e2b1a005c07f02f2039c051818505420ef41e380bd24a61fc442e800b02ee2adc94e8aac8017494c3fa88c10fd6418c1c585870262235c1dc811f01564a5c5ac8af90d024824606822d169e1c640ff853704fa002c9b040bd95362a3c94e885920c604bc44140a380fe05e45a68ad5074205e454e818505420e5c5b9805f17da32b438c832f11d502465a48ad10056011404880a302ee2ad2051c17907722a641c58314812300ac022817911ae2a741c590f50fe221741d08179153a161c90786770de901fe051807f02f202440d08107052e02f41008287078e05dc44187b7156d041e0d08177153e041c55041a18772039c0d08aed04572a0c1c7929715c106862da81a1150221c456940e7a41e017c38e82f50c9e1a0c347887f068e0aa40ae83210c720bc42e9857480ff01fc051cac515be08041438179151a2d3405187f90489028e1c580890fc6205c947822b169619dc907407f814605e4052807f01ce0a5e0bb8a9e81cf01fc1e380e7017a041e9078677078e0804441838b056d039e4418aeb07160804143848f0d0221ea05ec177154101fe0ad85b5020e16d414b80bd0f1e0e5c907805f0cee1a0c03f84450fd6418c073407f877216d40ad88d704020aa46ad80af050e188c74287f90ffa323c44a807f0fc6208c1e68ead24a6096c7618303150d02f62da815b020e16d405e829795d6068631187f90fc6205c92981a11535041e55d8ac709021b72051c1790123028c04840e795c2343c56c409195aa2bbc54e8b8507161a0404840a3a41e2b545778a9d0cee0e2c048c201056d00ae0228005005647a40838091163a2cac596878b0b0a2ca40518aa70b7205d45448b1f0262022c99c84350b6212043f587f11082230c431885d0966111c33b81b11612039c35583fc81cf0ecc2d8847118d21ea41f280a70e8a14c428740a381222c7459683b901460dec1cf8a89252e2c7a051c091165a0ee42da8133163a0a6c59491e9165616143c58b1f086a120405892a10ff21ff441f87cd096611d423986ab07ca209c58d85f501460b1204ac3c1036e0cfc19b91ea812347a414b8091012a0b4c3d791e916b22adc240843502ea039c54d409581220b4c17087af05a616d414d91e916b22c5c05892e3086a12043fe87cd08ea11cc35583e5104e2cec8eb80a70b6e14c452b866507fa0f4c0dd809485c3024416985b50f5e47a45ac80b125c61ff43e684750d564792169d1e9170a2d6c2c2843509020b4c55c8175153a022c8e792e685a7120421a91e9170a0e0c2c2878b053604cc1d585b301624b8c94b87f90ffa2a7441f87cd073e12cc23a84730d560f944138b3d0bea0f9c162c085014e213c2db853107ee143a130c2611c35041e0228005005647a40838b1d052f0c045a54107808a001401591e9020e2b6c5958297163e2cb461788650fc64ce44414297963e10d424085b30aca1ad459642298e36132a083c045000a041c015420589022d620bfc1751539041e8f48107040a05fc08391e904521ebc1458b5907aa16c405986b5069a0dc44284229a3d21ebc55b417f820e47a410291e90f5e31843fe87cd185e2d62083caef01220a5c8f4822907060a2c55c8175020e11e454e883916b5041e2c282a511fa0bc4083867702fe2a74478808b09590a5e577828b015e056c15280c31e45041e33282a511fa22b433b8693020d02460488b8284f312045474229956e0a2c0ba8a9b0be62d62102c7af15d905fe3328345117e3edc94041078b0a0cfc19b87810f0e1c6428d85310a6e1e645b8817f16cd02468f4830880570114002820500562c74562828f169a041c14b8a8d014a022413c87af02f62d2c1148090852f2d3417082c4820f2d24015c02b15822cb40838b2b163e4a7442c886120c61fd40979339218d041e083802b1582023458f843509020b8454482790b0e494c33b91c6820f00ac59440dd894e071a015c10700560a5c56a402b820e00ac14780dd011a09e433b83a10f5e2a6c1698b5887432e1454e8b5b24a6471494e40dd820e02341d087af01b90e865c28b5b253a216483192e31085041e015810705c2235c540858725ce1fc442e82790e6e2b1a083c28f0056041c17088d7014a21fc0bd82790cee08a45428af905a7161c2a3925284f30a7c9ae800b07f908a61e2829f0cca0eb42c7868f04520bd41b481bb256e3b3c413827902a61e9c1af8ed30ede1e82114c67706fe1c7476883a11d320b4c1688d170451) (ReplayFast.packedGroup 6 0xb561e68b70857f0ee41d88b1885670eac1d88b0883030e2c5e89302812f16fc04b8181058606ac047425fa0ae1aea110c355098d025e04b82c3011e088412f92ff02e61a7212fc5bf053a060a12ec44f08a21bf2110c0970586023c1e2823104424bfc34e4221812e0b0c04783c50462466a006c5a70019083610388ed0d0e0f820aac1bb0cae07ea081c405208503fe0cf931a812f025c3e088f2812f0b0c047809711ce2ca415082db02060b0c047809702aa01b426f876511e64a9c2df853f10ce412c07f900105420afa07fc2c3011e025c10680ff02e62ca41478220841b0b0c04785bf0356060a0aac097261a23ca036c06d1705040625185d705ae04040aa40978586023c0d5809682072db40818927000607ce99888f282a7433c0a941af889a05b20d5c3910da5040e161808f0b7e029c001818301270f1426481ad0566024c1ec408f811e168c1b8808b0b7e07cc1c88103041a0ed412e934504be0f745f4828302fa0e6c16a81ab0ba206bc089874502c21fec3e59073060b2d943d68b6685ab0ed418287ad05aa2b52182c3b515a60b5605785d904024d6212fc10304ba0aa42df934506860e4426f823117120d9485b825f24b61eb41e6425f86860e442df8b8904620d9485b820d268a246c08b85d920c622241da85a304be15ec3d685c509122d6a12fc4df170a2d9405e831c84bb040c2df93450a7908ee58987b1163108362df93450f35040e55a892711e61f04998886709be4a9c2d185d9125208ea054c5e30bbe1da204bc0a91651023e2108097011e07cc1b8808b0c924cc45a1820d155d025e2108371011607cc0478097020608363d18aca8207022c1b881f3011e025c3248b430c8630945b5874f19c9025e1c88be301d219245c3828d08422f0c12e832d04be2f52047c3db03e60dc410683710116030c0478003266201342df8305020615f42e0809705aa1afa182c003266201342df80970b861afc49a816505ab0c1439382d4811f030c026800326620f54081857b0aee0e74611808f19f90f562d486230ffa208c057800326620ed428d88f306860f543d6852315aa198c251816b088a0ff21eac00326622d64001933111e60f54291854f15a50f5628d933102d61d146168b84820716a4311906311121ff441180af26620ed409983d507a2247423c89350686111c3c587ad19923084081853304020a1c1c68c950dca3cc2223d331183e331c1fe85330cc605ac222c6ab06221bf21fec28721f5083602683fd041a1a34143874f00422dfa1fec0030c86249a1f6c675031d0f6e04583db07da1eb455c43ed8006190c55b408f876e1ad404743db81162ad21eac49912390f3e19c8ce887431b143158704873b15ec2bb8ce286e32b5c04585bf15d64d1448c41f3a21a022e0f9808b08f90d56856922683e7022c0f98ad7069e000c56f8aef0af2124c2d381730f5a2bb43e083a115d617141e7888b0fc611121a7d331123107ce04581f315b50b9e38a82c081170b9c0458b0285cf022c17382fb960e1ec458042e783e6022c57983bf0cde07cc0458af305f62dcc998800315ee05cc5d18afd157a2a1457d84930b46489428e82e6818307d40608d0a85f707cc0458af302e60bec1a7816517361eb45cc434f98061eb460242fb98fe1eb463e42f7960a1eb458342358a660d52080c4a307b5023e14382010b4a02cc24490fb0fa220942a4885f07a1022e045808f077e0e440b98a9d0f622a640f18a96811f07cc0458a89165a20c497f8b28811707cc17b8101011e1f0400185a50afa04c40b28489046a0bec3c6834f261647f45628acb159219dc045843523510d3e35a80b316922db45b18435185e0dc425a87cd069d0bee0b285bf165a463456a410182ca0bec3d681010a7a23cc1f68b2a85f70594080853d11e62b541e78b2c82030e7469c864325d6040217bc1f307fa023c11a8b57261647f433b82f707ee2b0217bc677077e08c4141832d158d08d63e080030afa121c49389030e5a47f41df83430cee08c4141832d05ee169c3d88b4716d62b3c1ea823485ef000c2be8b4d16e22b542d183cd046b08d42e282fb111603d43f18e02811f000c32485a311e614f4001857d088e1e341db87ad10622d2c1df8391079e0d0c249808b04622b4c9818283071608042f787e3011e0ab44458191098e0bdc399925a888f2d345968b85077e0f3c1188ad505061a0419643fd96b61ec41f8839d0b3234e40b692eb198230c433b83f7850e0cb21f8cb5b0f5a2d621f6c3cf15a50f5628e87b116c10f3e1df86f2879b14745b343a195c6147457243838c561b121a6c03321ed07ce0f988e6865b080426943158eae42aa0f9c7bb078e240c3da8315160e4bfc985864323fa2bbc56a8a9d03e62d3218ac7b517090c261da91e686033994179c2f312224082179c40d081e399a170ce791cee101c73842d38c62063a162c12b0e85047e1c28201023d0ade47090e0853746e48768702852f0edc909427986ba0f8a122cbbb103e0d7c310422d822e4c8470d422b8cae0f8a04ac095031d081632b818e8343481487d419b90520cb201dc3a30b3a480401d411f8d6a1b52083c59715c202c455040a38772173203fca7f022e2a1a036c74b162901861c7838d150101162d685b116a100ae1c4838f1509002e46e8b7a800b0014022802b0016))) (q (q (ReplayFast.packedGroup 6 0x2a6c0a28b64801b00345e5404985260a3c567400d816602bc5ee4003812e012400187b5160d000e0248af3012e000c02482fa8007025c074808d2662012403d8b731546000c57b808b15f6003457e84930d4605cc28e8abd04422a12074c097011a4cc40248003160e2bdc57e83b9092615e45818b7315f6147448e82e506e2045c1508bed15e1023604b804905ed01ee581804980f60124481404d867e1cc2024c04902ca03a4046807b02d606d42bb804d1a7205cc37c800d220a0f540c8851d037217141ba8889067a418c70d823a809305940748397011a05ac0b98c77037201240c8c57700f6000c88283d503221be2024c08d01d20e5c63b81b9050e05940b9834723f24874307807b0d1201243d88ab90d6212ba024cb7f15663184902804882cb0234074839718ee16fc489807b02ca05ac0da81b907ee19dc99f816d0e32000c23f86f8837301ec23e41b580f619420b5c08d01d22dcc03d848282cb01ec54b87b1153903a603d853c811b01ec4934049815e0edc1c282870402012415682af1626096c1dd8337177101ee03d816b01d202341ed86a302c90236074816b037220448fc867707b6488c00181b50f6a2d6c5a682d5011906d60018b1f163a4af4046c08d036906e6074919a836b15e491485a107a103a60b5807b073a0d1c0b581b502e62ad4998800301d201ec1ce832f0542125c0368486836b05ac9988b490af2124c001800d00f606e454c889f0fc6222c2e28ad1254e1654905867724622d5a0b5c69d02d601ec1de82a111e631dc1a3866f072a078c0f98649001a06d45d983050a3a171444587e309a60f820f9c2350005078e03d88f318ee0e540b584810b4a0fc20e0c33d17d2167c30841b589120fc20b5c69d02d601ec1ca8c7711e505ae0b5869d0b7e244c479416b8d3a05ac32488f300f6000c088c52d068e19943c4878721a61cbc1888369022105ae03d85a302d60ff45d583e1088e23cc249889f026208843f587f50a42218c48b866307e206d491884350f1a19dc2aa811109c210920b5c3e100f6137c150857d09a61f8c445849911e6112448b40f7894605aa03dc07b084203dc3da81c10fd21a5c3eb871923f2165454e847f16cd03de03d842101ee07043f486970fae1c648fc8595151211fc59041918a3a247203dc1910f6a01ec577411b8662046a0c8c07b01ee2b6a03dc0f700f6059656087b515a901ee0c8816501ee0a1c10081e30f6a0704911881123f221bc0018b4d0cee029c16a8493011a168c175807a83c7080414383850322059407b81c1244620448fc8cab00062c7433b922d257a124c04682ee838303dc34e419181ee466a0b2c3db01ef05940c880f70ec216bc3f484210e322a0c23f8ae281ef06440b280f703c607045b98c5500062bbc56f8ae301d2169c249851d0b8a22240b990631542028c083929a83c706440b280f703822dcc0018a8315762bbc56f8ae315ca169c1be41c195d606460b285bf03221d842d787e90e32244c2398420832305941cb8023055203dc16181e302e647e401d8683032211741a38665042207d40e68fb70382093428a41e3872e008c15485bf014a000c5c4834715322d24098838711ae227c3f58ad10eca0a1c1008d471da60b2c0368b0e83232d2455a87a315a1059648c80f7078e1b1c154816502e6125c0c88213009a10841fe88f305ce1e6c48d812909260d1c33280af022e247428d85210f0e434c48b8745260a24044478359083208b40618f051dfe2024786419182e60ff43cd87a3088d059607b8f79077e0ff41f088f3113e19bc3f884470fc20c7c1f840f781ee05941a740f781ee0e5499882a704ca05cc1b383d7091a19bc1254165a662111c99880f7072a008c47981e3074a05cc3cd8165123604cc2ec84711709059614387ad26620a243cd40f7a6620f847bc933102ca192421081f312324cc426987f1103203dc99884d30fd60e1c09883bf068e078c1ae92d7088e2e14264891a82cb4cc41f0834f03e616fc489933109a61fc440c816501ef1e341db8447068e0aa41c3857d050e080404483f7044a03dc33b81911f6613bc10884e7a5ea45020b2c57d2662134c3f1888b09320aa4223816507ee19dc2778cc889a715f49128446899308043c582ca8933168c24c85210b89131e408933103051316166864a82d7198c29c83fb02d512c615492de895f176405783b5034112b682c8886891f08042f7412780b2049a246c2a3092d0ec604292f8845b0abc1d8822c890f31bc58a424b865e0a9c0268421018604a458a8ab5020e11141578117026635b477f8b810712092c575437d8a3a124c110411b86fa046a241cb610f622d9a240c3e1122e0fc418284830bf911fe28e876a837f0c9c194835d037e0f8a239c4df254e11ca23aca9d0ed62d9a239ca990ed62d8a238c6350ff1114e54e8a7f150e2a0c0848a8e8893198c3b1444795aa1eb456941b5970a06d456a44459c362c342858ad887fb184c5a643e195361eb454e43db91ce2ca2114c4b504510f568778ab2811f154c238408b811e022c55143cd870e33721d7c6c71119039e8f480e6873b0e5c65641b9a66206e2173c8b90009023e161808e81e303c4173424b875e092a1cdc35f23a50d567ea902b1e1e3e5a196c08918110c762cc876d040622c43ce411f8262047a0dec1bd0569) (ReplayFast.packedGroup 6 0x7ea065c4a5059500661f8801907fe0f1409c829f01960b2c085820d0199032e00c83ff053e0f1409c80cb0692083403880cd8b7212940ba817113ee04ac04f81a6819700641ff829f00de0f1406485b9094a05c42f281b481930edc3ca80da80330a7c00c817502e6204406d407da00a3974202900280330f142dd8b9302260b2c252858d02ee0dcc2a2812107fe0adc08e813906d2042c106801901aa0ea432e83cd03ea12f42b9843900fa03340128e691c86067c72c83c901a23f0410f8c1080330f145c98113059605dc09083ff056e0dcc252836902164c348bb80732282067c07f801908be1c6413b867703ba0b840648feb090a032c5d689f519e10da61ff81b522820af615e892301a2035c74342bd9fca3b0c0658368836b06d415e437386e60d241f8c17705950dce1e28b9302420ffc15b8071094a0dca1d4c4a504a10dce1e28b9302420ffc1b98073006607c417080c91fd6032c76240c98192034476e42e185c23cda1b9c373019b0ea406680d91e6d0ea67f580cf1e450dce7218e5901a2398a15ecfe51cae10147f14103885e040c0e84211857a0842128c42b04a20742127c24f03a10ab61b98006810313cc2a684f080c7020403141d18752074457a8b3d07e22a2c1fb8145166200141568419166e4cc42528b3b23624a3c0428ac30d322ce42ab8628883310643d58b3a88332dcc59c41d183a20fdc20c83f1151600145988d3924c62b0a20cc1d116762ce459e83f115160fdc8d88085000a2cc49318ac30f562cdc37982a70d3207ca0e8c3f115160fdc0e880f520da1f0459d41d1855a2ce439981d088170a8c0cc92cc87ef0ab43f5906302ee2aa41fb8b3c87fb0cf43ae88a90f0d0fde0978b2e87e30ea40bc82ac8133166c13f923701310ea61d48b1a87df0e8c1f143a987522cf21f6c69906e10f8625283db8d3223f21d4c3a90f5e2cea1d4c3a90f662cda1d4c0e716710c6e2ac914884ab0f847b540e781ce060e34a800481cf47e407380052662095437e84a503050956327865901ce1774975871d06be0fb211cc2e505e603ec18040e78f2a039c1db41bd867e04a2073c3ef0dde1a3c18d83db047247a40de82550e3a112c073858f0baa16e443f817b007607da12ac58f0baa16e412a41bd87b6163c11c85d50b7206f41d1839702f506f61d483ef0d2a0f6c2c782390baa16e48f4887f105a039c0bd81bd228e4cea1d4c3ef07b6163c11c85d50b72095438e83a905e90fbe2c7920f23f20f6c11c887486370f6c2c782390baa16e432786eb063615ba11cc2390dd61ddc78942398472177400243e19ede100c7b44395872a3e5211cc53b07b61ca438e877b07c2163c37790af07de47a4002905708be0c8411c92f5228207e21f0c3db0e3a1ca43bd91e910fe22b4382832101810f6e3ca83b7094a00121ead1f9267e3c4c0c143d191423c3a1e6c3c50a8a08421e3c78b0c990ede00382d506e7131c0024313918e20cc18943699e42059c7c2403d807a07e20dec3a31776204443481bc834f20dc06a417d868e069c0be432587860ca419281670a850b8679d84031e69040e170836902060dcc73943b5a1be43821cacf9908063e4a0cdc3c10335069e1ca81a68753198c2538633084d079632981e484971e343c5824a874b1a6c2fc439d8b6e14c4468437d9a0a1aa467c437386d2100c73d436985c2040c20684011ce9040e208840f02050b861708e770826102481e425f883a4512128c25f04a2102a12fc40b1cce101480b4219867e0dda10ac331055e0f342c182150432046a11fc58f0ad906860a286250fd6418c0038b2716fe0ecc5aa817725422aca047c74b011d050629d84a111a103c6078857281c7038c779814082330aa4003829d02ee2a8412f823f05460a74141811902f231d41dc81a125f2317219dd20f0d12017c307839707c614c4221857482330a7408c823f05060cec0bc8a828677483c33b838b01120cec62f92f906c321ac1a98748867702241dc92f915c1046611f82a305520a746008bf70d821ab40bb811901863cfa12fc25f05460a7411f87ab1801097e0bb823f0f560a7414181790036317c5cb848b20e908fe14e82a915d106865ca808917fd04f61da80af03424b5209dd0d104bd00a614e8029077a0a746b5813b026e04f401292f51ab619dc1b98361047e17ec04283d71ab619dc09b813902fa483c19d81e706e20da436f86db1bc90da61b48b7c86e31294382436996aa2c4c5598a9710ee343a1b3c0890fa50d8e1c982a725d10d663c28fbd0cc20812001c003093d072600181c8869f000c558431f80062b32188c00315cd0c160018c9a8603000c5af42fb80062faa17bc00316490bce0018afe85df000c5b442eb80062c42173c00316f10b960018a9485ab000c5bb42cb80062dd2156c00316690a260018c6a84b7000c5a9424d800633aa125c0031a2108ee1c58422846b3ae406b8fcc844b08945cf422d883e41fa112cbbf0f5e2ef2047c5ab0f52232446587cb0f9a023c2754221a4821aea108c36906c609f20fac7910f26063a002c003000907ce1ad916283c70a9434c88ce83730c04179902b0822407a0dac91f01a20364720419190562fba038c00300e105ae3d78cfa82cb0a2c1d4906525a9001e001800681d308042b340978eba4b92046d0df05f9022e409914e80f7)) (q (ReplayFast.packedGroup 6 0x18c431980f10a7614c4008817b026e48741d1803b0ef60de40fc82c1039a005403940118376195c2f485eb0c1a0cfc1bb80ed0022049c42b40f1801e06e40028787067e07ac08185990f1e05ec2e58137074647e41bc844d01e1057602f80051a72003c2cc81b90146068432b81bb0c6218cc6be827b23de42bc0ae877b05120e742db8457097e05ea144c0a70252125213dc35b22850686002800f023321541f140a384f606ec1f1835b21b1017e0028d39001e039c06d82ab11be1b0408380c30d623c9a007c0051a7206e4073920f001e2dcc1cb8177068e0cec63b86570d82041c06180a3018218e43c385d300be08dc7a786e11e91017e07381b9000a34e45b98177068e0cec1cb8c77001e195c0518bed00be1c640d08b0081471b040bc82830232028c5bf8acf156600845aa40a38506030c08386b11e9e1b847a480050942043477c8289052e028c2e98acb159209fc7a6429796ce03ec54e40a384020e143c680a30d5e361477c91bb058e3cca144cabd15464abc58341c58bd60ddc3ad81c506da0aec3c383290c56448c14041a182f22c4c5b081a1152d099e234846b1e6509663448f12849b084425440238726008a108c4a30009082618c8b2881b7036c02482911581071e0e38f468293039c29d88270cc61a842eb83990d6e091c8698209085205220e3cf4109ca3c1a0cdcf391e6a095479d41979e7209c41068f3521da3cea0abcee1018f3b7c12a8eda815b46c44fa87eb0cee230c98084b081430f0494d92950156044c1084063815a071a016c58b096e478c0318572802f099c9968267054e0a5c7da819b1cb2433c8d084df082e3e1c6ed8dd91e4600b40cb85e10c163fd400b8f63018e18bc870800900260934281845502ae0282126c44f0875065e3b98fcd1e464254378827b1fe60964575402d805a3fc47c38fcd1fee18141878627031a202c40788b51102065c271875105863fd4383860b0ef21cfa0cdc267219e46841538417096e093461e869f0d923e1c7918fcd1fee135418787790335093613385091bb637640028773096e4d54615860b0e1610dc0f290948337093417d8305016a066c144429784ce0a5c153cfeb0536396214bce59082e001422b8f23018f031c762426f84e23962133ce5904e23fa20f9c18d061e44c20a5c14b0561073e2d9827f096a045c064826719a506961008309240a0a5a0a3c11700fe2c5c56c87f7157d035e0e8905a80db04a454c800526622e042c4838f162a386c3fc87e3028e045c252876500da3ea491280d715a20a9c7c640eb8f121e1c169870280730d0c153823106ca06940c2839300e205e418685370b9e174c079803901d61c0c0e78721089622fa075c7770ee2193c17c826f07a603ac960403986ca07cc38280390eee0be2079c3ed0d32415c32780f2861b0f740c2890885d314ec38f42e3850619dc37b83df218a22f2169c70b05a50b8611a902685bb3fb412a8fe883a312140e842b98936074214dc40f03a109fe28f81d084e310240e84255880e074211fc40503a108d620181d0843f10040e8421d87d20742106c41303a107f620881d083c710340e841dd8c8207420edc61f07a104f6143813c812f0f0404b41cf8682102a068c59501a1071e11f8070837321fc03841b583ea116a0d9cc730f5e31c20d3ccf30f5e33c20cfd145265a0332006c1fd0019054e88984b705c504fe857821d0f3904863aa88e2823b081c1c983bd06f1040623b81d081b7012459340d98c56163c42285c90a6a19ac375879d06a2133492040d18e4612e203ec07d03a103360dc843103a1032e187830d23b503261f381d0817704fc2c484e70176030402d81cf228e14aa05dc4e7017614ac7528797006e09fc75440bb999e451a037c3c521be0ed403782fd268100661f880190b72032200cc0cb07e202ec34c801903a2128c06680c9078a05d497a8027217e05c41a69250819b0a7c2eb40cb8176114422c86910032074409c85bb053e032a05cc69101720b5a065c4a30bae02e408040bb80320744251829f038d02e60fa8a62804f27dc095809e80330ffc00c80bb01960b2c2c684a502ee0d24066802721c61d942a082b901260b5c22f914104a2415c0f240938d72194c9214027819a0b2c06584a502ee0d2498685b9053e006405d83ff0a52024c14d80d10cba079c0ed81f106920b0c1e28139041a02e4124811d01b6036409084051cb239447298607237a202c45a81972346009c04f8e368243398c7e093131fa6181c95291bc81b307c47f48e6101b2404a08ed0910e721c34449851881b7406c7368405204d03461e283ff003202ec14f82cb094a0a6c06581770692024c09c820d0492034435c827504e20b740fb834d228e095422f909305ae34340b382e9072a036c80d9027080640ca06dcddd10061b0c06d8051036646f430f901681b708d47e940d1853e0b2c2528702819b0b2c2dc92788197032c00c80ab078a04e4165817702160834986817516ae2ca45c08ad1153212141479074819703441db8795019a032c14f801901760ffc039914103c6117c06d8fe1023a07742f690810191047680280d71db2100c76a40dba1da054a068c0cb02ee033414f801901760ffc039914103c6117c34a8fe101a22e0c3d78b2881a32cac1478c36819b006405d829f01960ffc03e90ed219e) (ReplayFast.packedGroup 6 0x2c64173803b157216e4002832b170612745b3408780762ae4173817f009a2cb43df804d165a0e041498b19074e021c1e5865f03722e0a043c04d165a009c5ad848b052602ac002884d0fc2037c0448d3915a901e658c8027015601345968aef00f202445bf82b9012a2a740518ad5009a021c59640a382620a2c044925901be152c3e78500812b00ec55c817505cd024601d8ab905ce05fc0378b850f162bbc58c80270156013459682e7000a04c45c183e115aa4a3c82e850080f30b9c01d8ab90b72001403c88c5170501e65bf82e7000a12840268b2d15de0a2c5ad82370d82122c7ff82ab1a7201343ec402780f2009c5bf407985ce00ec55c85b9009a2cb4002806f170a1e2c03c8175153a04c404a817107860f1458c8aef07c22b54947905d0122140204ac2e7000a01e400e80950226395400282e700762ae403c84a502ea2a740378b850b7249e428d849d16ce00745b88229160e12d404a8b5b03a216ac06484ed1e8221e405987e315de4a3c04d8ad480f301bc03c409580de0b9c002803b157216e44628078804f013459682e70f722e140138b82812302cc5ad403b80762b540268b2d02b60b9c0028d39170a1ee45bf8091054a068c34c84a526d20fb43158c9125310246026817a810f001469c87be80770134596803b170a021c3dc8b7e810f00ec5c2878b009a2cb41bf813302b60b9c00284a5010e02445778285040202bc10486a90cca14dc5b885c702ca04f419786e50d56434c3c38b190dfa1d6c16b4091810e00ec0268209053e0b9c00284a502b60074332853705e24d745b88b5b115a1cd435c8691230a032404a8b190252045c7cf8fa103c63e8a043c2e7000a12940268b2d07562d9c5c1801d0cca029c0438aef053e0bc49ae88ad16b61ae434880b125c602548318b191092073c934832f0291021e026800505ce00ec5c28b2d051e2d9c5c1801d014e19942c084a506fe04cc10080af027a059496a83c70d560cbc3fc8b190dfa0bc440b88b70cee0b8c1138799010e44ea03cc04d041100ee0ad82e700de2dfc01d8b8280df039c5c1404d800a2d6c0268ad500de2ae40488b85266201e45bf409196b6028c0378ab90b662bbc0268ad505ce05e454e858901224892051c04d15aa2d6c0518b7f00de01e455c40a385ce05e454e804d15aa2d6c00282a102ee4cc455c8b850b66162491280b10fd6418c0b1815f057e044c400404d85ce110405a80a3214602141738179153a001469c8b8516b616cc05891b10fd6418c0b1804d057d02d61518b5b00de2ae42d98aef014600141738d39170a0e4c0bc8a9d0c461fe43f191b1010a090c10580b5094a4da41c18370816b1b045bf8aef16b602d40ad823701860a3479340a3800a1a645bf8b5b00de2ae403c8ad507262e0c63b806f157202c43638aef0d8208dc0618097851a0a8c793407985ce05e454e838b091602c404482910fba4be44358b8506a61f7c07c920e80df05dc173404d85322e0c021c39317d1009e01d80970086174c00285b902820f140b882730a6205d469c859901ce0134273802704a20cfc0db831d064a195c09d404d801e010c29880a70076025c2e980050b7205041e2817104e614dc28d81b91a72039c06d8203014601bc15c81752166117c2b4843700f2094403481eb03aa07842f2864b05fe013438c80c101c602240688ebd1dae1f0c77340e38f662a22068c3850112038c1668ed6818311d458340798406195c3b883e30312063a021c03b012e01bc2dc83c502e200140a08175027216640dc878f0baa01e40218e55234216f42828787021a15cc0ef81eb0872113c01f83d880f300ec2dc8097078a05c40ba8005040606e403c881f17761cac2de80d109b61a241ae8219058901e60028599007616e42ea81b91a72003c07380db012e028c037814105720f140b8817502721e3c03c808508ae113c789816d0ae603bc38c837b0966048c060826d0f66242c58340c1821a2bcc5448b21120a132c07182711ed1028e8758ac080f3028c063807903de3b8203cc10d00f203041388e3680f301e474f40c1814601e475140a380be0224248406f8b720f140b88005040605040ba81391a72003c07380db0b32028c8478245018205b41af827b00de0c8421b924109f2118c2738fe904de3fb2060c20301ce028c84781411a7216640dc90d11bc6112c32b827b0182228c070c2dd1fdd025e0028d39001e039c06d82ab0d8208dc7f94079920a1ecc14b8b0680bf0224544403b801e215401d404f95e60904584403b801e001401d887d193201e405381b900be013c0788d3901ce036c5dd810f02f6130499d82b3076101e60dc839d0b7a05ec08783a323f2115c99d404f993206e419f81b7078200f4027822d012e16f403c846506ba4cec0bd403d86460ca41ae875b07c500ee002800f0232057402f8005040617ac2f481bb01da150c10c81b9000a34e4007817b0076487402f81bb0cae039c06d803d0eb21dbc05381f901e201a42d5848b09820acc959403d801e05ec0dc80051a7200ec8fc922300be057407681bb0cae039c06d863d007a1e1c0f580e109422352078cb5b163e2be4556818b161903861d18005019a11e422b933b10d2241c26082b30b6602c40cb80e0807b487429d877b007903b60dd86570bd6003c00282031a7206e43c7826904c6)))) (q (q (q (ReplayFast.packedGroup 6 0x25610081a5019603a2048d1410395022e003807f010f0b2c15481c1001d02160ba817300ff0ab417b82d50f5e009a030c061204501ee816902f04aa406203bc65d000e1824305865d0cc201da03cc35b23a901de78991b680db189c0f9404d861e0132030d019047e39a202fd0051cba07f4804404d8bb6189c04588ae807b00f48134049a05a083481740459cd240b4138901880870a6c816403da03608fc73640398eba094a015c2112561008e02f8ac0801f009c002800f266202041548177094a05e4324802314fe2adc55a838f0b1200ac54f928f0fd61fd446188c10cca1c0c3558c69154a0cf4288402b87c20012011c005001e4cc40408649007a009c0bb8179008600ac54c806d025e1fe43f1928f00462b42015c081001e0aa400284a50b1a00ac23380f2805702040bc80390056013401383b9000a003c9988649007a011415484a500ee0eec19e8be906ba01e4193811302c201843fc87fd152222dc3e680b10b021444333804880f312941ef83710ee2447203bc039009a009c1dc8005001e4cc40408649007a0114154817702f201dc03f8117025e4ae455f407782c21fe445b8061150a2a4454380b10c32073c33b839880c305843fc87e3266a4a3c56480fb157900e601383b9000a003c99880810c9201141548177094a05e41c88231007206141a182db06ca01840a3844508a64cd43fc858901ea1f8c45b82f923621c640428e5b0f310136002800f26620204324803d009a009c15480b1025e1ff43e68048809b0d1c07b4049800a129408086ab05e1010e0029331055205dc25281790b1a2a6c5c0812f0ff21f8c0219279063601240268b05070e2242026c005266200e426c8ad301ea08ea024c00526622a6c5b2807b24c62c1401c8ad2808705e429b853b00f6013416d8b04807b009c002800f010205dc252817916a22a3c01e8ac7000a4cc45ac8589071e2ab41dc82a90fee489457087eb0fea418c460814f00922d5c19e85110c9e1964050403d800a05dc55682a9094a4da43558261161a010c5ab400f804e020401e80110f562d5c0078b58807b02040bb801102f2021c03b806f09162b4c007803d004d01de109808102ee00440bc8079091616ac03b408780221eac013408181020aa40034081800e02441758081063e096c177808706220b2c0138109069e0efc0b9823105ca047c179408781220bac04382d501020c7c177825b0b5600141de82cb004e08c41d9874b05e60abc0be813902e60b940448c77068e19941af928f015a1fac3f187f50e321c6c461831311821e243c0830118d20b4429c80a90b261aac05d8703096209f40aa844d02de1a140da4091810e0b54040825b000e0aa404a831101220b2a04ac31f04020a1c0598497000e001417280890b12416c0c081d10cee13bc165409183621842043c0052662001a040c00705de096c15480070726001417382cb17d21af4175808118ee0c42040c6b5016631a4835810080f305e43248027001e05dc245803c80ef009c03c800f00ed01e62458179007901de00887ab15362b4c55b829101120ee4367403d956a2a6456880b105220d9a010ca9b16ca2b4c55b858325e500460138007002201dc59380050f1a0eb40108b130f7a34e45bd8acf01b606e40ba8b01152e046c10a884b16c21f8c29b872b26ce08ea010c0110786001c2dc8077000a1ef469c817516f6036c54b8141040600845b5803d04b20cdc00391ef06ba2d545b580c903722c0419f8a97000a06fc72a87830f0214dc9268b61021a075c07d8f64807b06e458087190e562d8413f876a80430cfc1e181230eba06fa008c077000e00140088021007a2dec298875d02f60cfc1d1822b0f0d00f601380770f7900865aa8ab3004e01dc5898b7b0f7a009c03b8b270756001469c81b9159e2c041988357025d00460138b6b16aa2dec01080c916d62acc03b8b27000a1ef41018d3903722b3c580818b162600f43a287a70faa2ba41e081b7002209e4926403d80ee1ef459381b91602062c589833f000a080c2d983ab185a2ba41e081b7007a044c0a787fb0ffe1f2c46684f501021ea425a851b0d562d84107872b066e0d62010cb7b00ee2d54003853b0f7a06e458080051a722b3c1018b6b156601dc593817b01b6050c8fc83a300422c4c34483e315d20f0419f81c480ef009c0038179152e01dc5598b5500de04bc56787f901121f8c8d88b7d001e2dea03bc177000d01be0028d39236e009c3de839318ee001469c80270f7a1b04061810700de08dc3d5809715d901be08380c30d82009c5748b550d6a3cfa026cb17156e2d645b280b1039d01265868117155900ee1d788ef164d009e5c1806f004e02ac173803b157216e40268b2d000a01dc5c280e702ea050469c8a9d067e01e456a804920b6160c5b38537062a207c39587830eb60e9203bc077160e2e0c173803b157216e40268b2d000a1ee45bf801d24f212740ba8b710a362d9c1148a9c80ef2e0c01d8ab900de0f0c01382e70b72013459680050b1a06e419c8b8523f61ee45bf84a524f2059c792919d07be1dc437e837104d609d403b407983a22d6a037c08716fe01e40378b8480f3025454e808716fe009c01d8ab900f22d6c0268b2d01560b9c2dc80050f2a16240488b0701362b5410482e9051e035a048c095153a021c5bf804d165a) (ReplayFast.packedGroup 6 0x23e30d86451166063202fc0f9021200dc8c280590efa042407c80af00e600dc0228775018240c43d38026808b07ac02e8044806f01643be80af04a2017c01b807301ce1dd408480b50c9100de07c80af00b21df412881eb006e08d47f5861d0ef6062c30080730d8e191444b86c3011e07647e9408f81f201643be80af0eea40a4084818d026a04740478f36806f01643be877b015e03e40c5825103d601cc3638775006d023e0b381bc806f094480e81a10c3618043228899112e22d4361803703b245cc7e881351e6900de01980371db6468c7df408781ee05c2039c059067e04240078027014e004407c851b00c305ac58f8b090192074435683b3011d017e02c80f902120cfc2f24059815e01640a580f902124cb405380ff00b219940b5405981f20164128827301f2042402c825120e207e400281fb069601b4013805f0296438c8ec83f50012030419485df03520c1c0dc8b090f5e02f202cc0270212052c07c800504be018459185ad021e2c8425a8073023a016428d914102c6038c2198b1f01ce032459584ed10f217dc0988133023101860a58109010e0184053408780e603e408e8059004e450407187af01ce2d62030c0f90192074403980f9023a01640308027021245046e280e307921ebc7a080e71ff202cc14f8aec80e703e4084802700e6017404380e703321ebc5b7809316b1066607c807300ba052c0848b2301ff2c7c049c0c903a2404a043c0f900e601740308057001200140a58109021e012c0b581b9040634e44348af303521314043407381f2450407180e701f2042400290e300c2058c2b1845f004e044c0a5810f0a36451c0398087006e06640d680ff0fda05ec39084dd0126206c95d81708333029c0cc808521ca192c1668af30f5e2c120ccc9050f5e2c145b28a9b05a21daa071c0f90212438c03080270296043c28d87e50022012c0b581b9228e2c845798087056a0b443b580e2832f03e4139411d823a3e4a0c7c90502d7009c3d9801082970424007411d832e3e52080c2ab03a6035a012c4370872063c1f9802480ef030c01483bd02020a641038d810c5601dc0fa811d10fa326404a8f9d06ea079c7d38363211d04061c980c30532081c11e81e706e9033e08b810101dd022e0e8816a810f069c7b5406d9c9a3e640fe8f9480c340148048235200500f639e803c808b43cc38140438086018402180af0089013600280f30fe5012e00787f28093063c08882a50e0201240d2871706ca0db413b808680930a940cc928d0d89011e06f8004808700140248e0b1cd240bc0218f710c5e0bf479e91a1265a433c7ec8047011603cc0679022808f3e6c26f862f01be38240a5850320720634187880f07f2012a021c049205e18bc8d08f9b265a137c73490cf1fb2011c00280df1c16382402180f30116052c2819039061e0634026806d101e1c2488090370ef2402c19491590669052e0848117024210dc330818e8087012481790ed265a0014734902308be010c088814a809339a40fe863f009202bc81141a79ede08d47b4416b834e32ca0a7c16b029d06c6068932c834b1ddc39e41a381d242ba0c5c18b203608d481941a19fd63fbc11a8fe8832f08d47cc418ba0a20b84820418983a60aac070417982f2400a06bc0d71fdd05d608b80fb09ad05ce0ba8172826f037c07781170cca04dc34a800f041106160bf8f7282f340241f281788303156c07741758302078c0ba4181a042087c80b417f9ede09547b4417d822e03ba0bcd00704aa400a0bbc7a7009905d60b98255202505ce80f9015046a40aa003d0b1000d05be174800682db4d8c003416584b2001a016c02d000d007600e800681b303640034163a166001a0b0d189000d057e8f7800682bb1c7c003415b87da001a0a7c37d000d05263148006828f16f40034143873a001a0a0c33b000d04f6468800681bb0374003413b8d92001a09cc6fb000d007e00f8006826f4474003412fa676001a093d279000d047e9078006823747a400341199106001a08bc5b7000d04462948006821f14dc00341098a62001a080c52f000d03ee2c5800681f314ec00340f78b72001a07ac177000d03ce252800681e3128400340ef8baa001a076c5cf000d03ae2e5800681d3163c00340df8b1a001a06bcfed041a3962068c6a9000d032e30b8006818340d473781fd205102ee22f8004816b3e6481a84e9202d02be2e98006815b10b412740a3800e164409b844d038502560bc8006811701dc335408787421c0203fc75d1ae901c621d84d0800f021c1a7807f02e6001c48982ca800f01c4043834f00fe05cc172831f0112022c1db838f02620bac17383b30f160bcc1578095000e0c0411c871b0c320b243f587ef107a20bc040c21b05b1001e0038087069e022c1db82cb05d60bcc157807f02e60b9418f8589071e020417383b30f160014247811106210256043834f00fe05cc172908b076d021e12d815b05ce028c16a82cb0f5e0bdc003808702fa0c4404082a903820bac002809507b60c7a04ac6b501620ee43c68133071a0a1c04a40a382b600141b78006814305e4156409b8562451a04bc8ad01d5021e04381c9076e01c4126933104960aa4099815b04b60bcc1758d0f07120abc3fc87e30f8e07fc165809b012e0c7a04dc6990726099412192c705c9025e185817d0621)) (q (ReplayFast.packedGroup 6 0xdc0008017015a07ac01b801700020d1c01880e08003005c000801f00e60d1c00a84ab00e600dc8a28053020100560008347068a007c00b8073006e39541fa90e323b217ac00a80090efe03ac359817b0fe61cac45d8042803f00dc00b80cd228a0006000801f004a01748a081630009009601b8001002e033200fc117000200dc0c0400180e612ac06f833f022e00dc01280850002007c09d88f7024a432425d401f80021dbc00f4001804a0d1c03980010ede48743f94001806e005c0398117000207ac0128085008e0d141a3877f009a010c434846522f602fc028802702d6130458f86ad01623cfa028c0730021010e03984ab01be010c22b8151215e1fca021c0730956037c8678159056a0d6c1af87410bbe423417e82808003000401b8025010a0d1c08b80730956037c453833f068a005c0218051056a01848e1918101061dfc11785df2551018603984ab01be0094021800100a2056401a804c80a3005c01b819301ad010e012808500e612ac06f834500850006012808500e612ac06f834505060004021c86908ca053404880bf056e0132000c283004a0d1c03984ab01be00dc45390cf068a005c08281d3006a04bc0c9844f03ee000404c85030efd00d6867835b06be023413d4025822e01cc2558037008e0d141a38017004a07ac02f91c3230201748a3877f0bbe1d0469c80db006900fe0288176806b063c7b1402580e60d1c0bd833f002e009423d80650a0a224c0b4917b21c2177c01a81470fe500d61a3811700e612ac06f8037114e433c0238345009a1d04140878f06be06bc2b94025806e005c03984ab022e0d1c0bd8345004a1dfc21f851302761d1c02686b3001245ec01a80ff00e60d141a3801703be00fc22b8043002205ac36586db120a3dd2026c073068e005c01b8101006b01cc255834700a5009608b80730956037c01b834702f6229c02380170ede1d6447490e1006a2e4c00a8009089a00941e28615033a040201ac50302f60dac5c94017802e0134002401783da199419f81e7068e1dcc01b80a7265a005c0948034802f03dc01b800501be03bc0f881e7067e19941a3801103da0184018801680c3009c03080a6809b1de43b98067009a0bb4101816506ba1c5c102404d822e00dc06f804d01dd019e08b803701be03bc3bc801f012a03d403984790022009c037805b00431eac0108b5880b70504002405786d6088a00ecd5b0171006e054801d201a006c808401d84ce0074807404182ba001201dc1b318a500d6002817b00ce036c01d839f013a2392017c00f012600bc018c07301b6001469c804c805f024c07880af015a003c05381eb02f200c48bb81e1005e00d480b84e51f3100d6056800500e600448a3805b002a004c01a917703d605e412a81dd1bfa3e4c7df8fd1232e0c0c405880f116a440419982c3059e38d4434901b099e01040ab8195014601ea020c2570db601ea017c0ad228e016c8bb81eb02f23e5c1aa86c3112e02b48159147002600d4039802f018e095c03d85ff202a187488f402f815a451c02b819b00b6010480a8075101a1f6c40588b501923f547e181870c0600bc062883b022a084c05b8249031100c60578031205602bc01880ad01e203940f08fc481cb02bc0188185059a03c400780a7202e13947cc80ad03aa3f5c3e182ff0bc900c605780ad01e204640bf8255006207847df403184aa003c053827f015e02b43e282cd0062149440382ff0fce03f407285e51f25046605780ad01e23db408c811d1f961f141668803100e44040908fa1106e04ac17f833282431b0c0568f0f03aa3f7208ec0af015a07840784119815e3db400780a7015a03c40f081d502323f5417f83030bca3e5a08cc61d043a3f0c7ea8295229d02be057809281e3024c05780e0812700140b9825101260044007803711b9024e0788093010a0446273810f854a056a049c00f02f6204404940f180e6117c34a8093801e024c10440cf81e2033a084c0b10321033e06f80ce80d701cc03540ff81b6035a07cd1d9025a05f2079c037024d01de7c4807725e9039e07a821680730b6c1dd83cf03ae00e2071c48b262102f60938004816b04dc00240a996ae00360068097800600dc03980968127000c01b80730125025e0cf80938cca05ca047c0f5025101fe7218f37047e3cd2039c0f30009017e088817480a734e43f940478bd62214090402b9022082200ec46d1e59006e234846f1e5d000e0018663006e084419f878700fe01ca001c00d0cc600dc108800307f6198c01b87870cc600dc10880cd254607ac2eb40038006198c01b8211084e006c31988d50055006e3318211006e000c46a865a801b007400240038cc6039c01b82110d8e1e1c8698047019e03bc32482470152446444780f711f218dc04b806b0dfa04a406181e10c960a94823843d001a071c00d805f00063d1478e860303b5000e02984e505be000c7a5405f9e621394796401b9e0a3c3478483eb1df90036006805f003501ce3ad92a280c7037c230405f8f5e23d2003c063000d016601b813c808b0ae40084037815e01643bd87750efa03e408480730d8e00dc83880450182017c04980b501c601b405e81fd011e3f4a05ece6d1ca60c3c05e8e6a81c7065c01b40bd8f4e1c2430d874d1102227411940b581f204248c280368127180473681fd204d) (ReplayFast.packedGroup 5 0x3405292f5225e01fc3e4810b261a02cc01d401d8072002401f86530042130c0068073009203b4002801d0ad210dc05481e500be117c0208033003205ec99880770d8a01fc0d581090079006600186c50032048c18b4033800a01cc02f845f007e194c01c804901da007421c802103e207a42738033230e457403c83d902f5017e05481d10092001401f8653007203b400e86eb08a21a54054800900e6404c7f590251dba11bc79b805f01a6398a02fc0e700b50076001807302c219dc00e4049807e01cc05a4039807e130c03980430169002626180730012010c0cf4009800a00fc010807321da002422f803925ea000c08d865305fa433c06f865d00e6049c07c80488013008401f90ed0012004c32982fd230201cc37b8699013e035202ec073086e1a14031403f800a008401f80730222117c34a805d230218cc035805a80bb01cc010803f0222117c34a80a90986026c006805b00d603d410b805d0e7a07440c581091e6d0176154800d068206ac1c883d7134a226a02dc00d041100fe01f81d10151015e00680050d2a022a01fc0030042130c03980cd04a203b402184f700aa15c401f917b23724904293810f25ea117c37780d4807f01cc12890cf019a130c02184ff00da13f406084df00e6409401f8fd280ab09440668e011bfe13ea029c0730cb50146074813e809f00dc06c401b80e6006a00cc00d0031011e01b8046809b00340b5404180e61c0201cc0df20ad00d60398704805b01cc381402b806e1e0a014c0370f0d00860018095000a03cc0154017800600dc00b80410001005e0018021029203d4039801701861b040088107046e3cfa00bc0f50072005c43e88931932000c0148021006e0a7402b802d001d005e00b804d004200dc14e8c77006a05b4007404d800600840a4807301f600e404784b7002e017c14e804d24da055411040178006005a022c003006e15ac02a81f48043000c01b8095001e001402d802702ba049c07a8045002201bc0104039800600dc007875d0f0e1e0c330800500b6057401c83fd02a61c343a0404d98ee0a741cd4003822e003c001404b85222072001c04b000603dc002802b02f5012e005800381d6045c04b8003004e03dc008806f09820ee406d803702f6045c025810302d601a40718b1e8097001432b83ef0095000e07b803702f6001408b804d0096000c1d187870c6e0f8a026c1170cd24cb2023c0010f11010e01b8540804b395428b8086803f01cc37e401782de0012001c33f002e050c007801700b203dc0dc81430002000c19780a7004e05ac0278aa6802f0004001804b000200560678004800300dc00b800102e6))) (q (q (ReplayFast.packedGroup 4 0x1c01c88a70026001402d804f0d2a0102003c0030ca619740fa801f007203b4010817b114e004c004804309be007400381670032006c17a892114c5006e001800d00a20f54020867310090066001800d0d2a17743768050800f194c004865d004205ec01c804309be0074003801f0026003403987c90692042c00d86eb034601441ad85f1097a021c089800500320af200fc003007200840bd8009003e194c20d82fd02e20d6c012804309be00749758004804b007c03981b0803f000c01c802102f6004c016863323724bec0b883c500a5004e1548013004205ea00ec00d00e6053c65b401380060aa400e88a70072010c01d803d07ea438c8c280250bd2004c00f835b06d600fc34a807102bd00fe154805a807b00ec00e802e8077000c00e82a90072010c07688a700e6197432986f703ea001447f8573086e0d4402d401d8152021414f82a9054a01cc00e80a525ea139c06f912f01a200ec876917b003e097402b805480770a7c004800d00e601fc0598c62803b01cc06884df010a02a4004807303a2001422f805d0dee007476e4039800602f200ec29f003a00ce00686950bba4c3400f922b0d89007615482a5001a01cc112814f06590026039803f003a1bdc05d803f003a002401c8021055205ec054807303de07b403e829f054a) (ReplayFast.packedGroup 3 0x80c00b80a723f20e8c34483e30886195c014401f809a006200ec019002e007a00cc01d000e00440028d39014203d408f867715322b445ab8ab505220e2c04483610095002e01b80cb008a110c21b8018800f001c00540038006016200fc0070fe500460038010803b001c8db401b800606d200cc0030ae5005600180ee8027000499691d900510036001816e800f001c002400980061052003c00d000e03740048695001e016a006c00d05520a7c00282090006001c09c8667001a177498691990065002600a8007800e01cc0688009001a2d8a003c00f000e004c01a8183000e007c004802f00e6137c068801c800f)) (q (ReplayFast.packedGroup 2 0x34e400c800d002e029c0a3801f164200840008203000611e40dc80e9114e05ec482801115e62c7c5448ac10046009c0188131070e05142c1878d0d5a12b43f587f10fde02ac05988a5105e1f2456d8b0900120ecc157800b107a00a4015863f0e320204374400b8a1a141c0054021803200140068001003a) (q (ReplayFast.packedGroup 1 0x80c45380090e56207c0b2804700561134316801a801301340dc800309be00340098017006e00bc32b83e307460434590890504fe3db2001c01d000a) (ReplayFast.packedGroup 0 0xc26f800f000e001400e800d000200dc06f8015002e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28546 : (runProg 6 (evenMask 217) (s28546,get4 s28546 0) p28546).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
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
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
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
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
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
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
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
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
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
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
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
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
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
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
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
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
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
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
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
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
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
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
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
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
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
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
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
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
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
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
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
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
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
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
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
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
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
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 33] [12] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6107 := (m.poolC false [6, 10] [60] 0 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6153 := (m.poolC false [6, 54] [12] 0 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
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
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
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
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  intro h8 h12 h34 h60 h64 h72 h76 h80 h84 h98 h103 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s28546 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3467,Z7671,(R u1 Z3 1)⟩,⟨(R u29 Z1044 29),(R Z4543 u60 60),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1823,(R Z5430 u127 127),Z1823,Z1823⟩,⟨(R u49 Z2524 49),(R (R Z6540 u34 34) u98 98),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3735,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1200,(R (R Z4906 u12 12) u76 76),Z1200,Z1200⟩,⟨(R u8 Z2034 8),(R Z5640 u60 60),(R u8 Z2034 8),(R u8 Z2034 8)⟩,⟨Z2754,Z6887,Z2754,Z2754⟩⟩,⟨⟨Z492,(R (R Z4094 u12 12) u76 76),Z492,Z492⟩,⟨Z1362,(R (R Z4987 u12 12) u76 76),Z1362,Z1362⟩,⟨Z2225,(R Z5856 u127 127),Z2225,Z2225⟩,⟨(R Z2890 u128 128),Z7057,(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨(R u80 (R (R Z828 u72 72) u76 76) 80),(R Z4243 u60 60),(R u80 (R (R Z828 u72 72) u76 76) 80),(R u80 (R (R Z828 u72 72) u76 76) 80)⟩,⟨(R u29 Z1503 29),(R (R (R Z5054 u12 12) u60 60) u76 76),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2335 45),Z6142,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R Z3100 u128 128),(R (R Z7322 u34 34) u98 98),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3538,(R (R Z7742 u34 34) u98 98),(R u65 Z31 65)⟩,⟨Z1111,(R Z4588 u127 127),Z1111,Z1111⟩,⟨Z1862,(R (R Z5487 u103 103) u127 127),Z1862,Z1862⟩,⟨(R u49 Z2587 49),Z6614,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R Z295 u72 72),Z3800,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1236,(R (R Z4923 u12 12) u76 76),Z1236,Z1236⟩,⟨Z2067,(R Z5704 u127 127),Z2067,Z2067⟩,⟨Z2780,Z6909,Z2780,Z2780⟩⟩,⟨⟨Z556,(R (R (R Z4118 u12 12) u76 76) u127 127),Z556,Z556⟩,⟨Z1406,(R (R Z5005 u12 12) u76 76),Z1406,Z1406⟩,⟨Z2247,Z5988,Z2247,Z2247⟩,⟨Z2976,Z7107,Z2976,Z2976⟩⟩,⟨⟨(R u84 Z925 84),Z4343,(R u84 Z925 84),(R u84 Z925 84)⟩,⟨(R u93 Z1535 93),Z5152,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨Z2382,Z6238,Z2382,Z2382⟩,⟨(R Z3207 u128 128),Z7363,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩⟩,⟨⟨⟨Z88,Z3594,Z7773,Z88⟩,⟨Z1144,(R (R Z4639 u60 60) u103 103),Z1144,Z1144⟩,⟨(R Z1945 u34 34),Z5527,(R Z1945 u34 34),(R Z1945 u34 34)⟩,⟨Z2634,Z6737,Z2634,Z2634⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3879,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1304,(R (R Z4955 u12 12) u76 76),Z1304,Z1304⟩,⟨Z2133,(R Z5744 u60 60),Z2133,Z2133⟩,⟨(R (R Z2837 u103 103) u127 127),Z6966,(R (R Z2837 u103 103) u127 127),(R (R Z2837 u103 103) u127 127)⟩⟩,⟨⟨(R Z692 u16 16),Z4155,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u84 Z1450 84),(R (R Z5022 u12 12) u76 76),(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R Z2292 u76 76),Z6048,(R Z2292 u76 76),(R Z2292 u76 76)⟩,⟨Z2997,Z7137,Z2997,Z2997⟩⟩,⟨⟨(R u84 Z972 84),Z4406,(R u84 Z972 84),(R u84 Z972 84)⟩,⟨(R u93 Z1590 93),Z5208,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u64 Z2449 64),Z6392,(R u64 Z2449 64),(R u64 Z2449 64)⟩,⟨Z3319,(R (R Z7523 u34 34) u98 98),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3679,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1173,(R Z4706 u127 127),Z1173,Z1173⟩,⟨Z1974,Z5567,Z1974,Z1974⟩,⟨(R u84 Z2669 84),(R (R Z6839 u34 34) u98 98),(R u84 Z2669 84),(R u84 Z2669 84)⟩⟩,⟨⟨(R (R u8 Z378 8) u16 16),(R (R Z4070 u12 12) u76 76),(R (R u8 Z378 8) u16 16),(R (R u8 Z378 8) u16 16)⟩,⟨Z1342,(R (R (R Z4971 u12 12) u76 76) u103 103),Z1342,Z1342⟩,⟨Z2191,(R (R Z5815 u60 60) u127 127),Z2191,Z2191⟩,⟨(R u64 Z2857 64),(R (R Z6995 u34 34) u98 98),(R u64 Z2857 64),(R u64 Z2857 64)⟩⟩,⟨⟨(R Z747 u16 16),(R Z4186 u127 127),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1487 93),(R (R Z5038 u12 12) u76 76),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2318 109),Z6084,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R Z3046 u127 127),Z7225,(R Z3046 u127 127),(R Z3046 u127 127)⟩⟩,⟨⟨(R u84 Z1027 84),(R Z4504 u60 60),(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5295 u60 60),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2507 113),Z6462,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3395,(R (R Z7633 u34 34) u98 98),Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3498,(R (R Z7691 u34 34) u98 98),(R u65 Z19 65)⟩,⟨(R u93 Z1076 93),(R Z4550 u127 127),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1827,Z5457,Z1827,Z1827⟩,⟨(R u113 Z2549 113),(R (R Z6550 u34 34) u98 98),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u8 Z261 8),Z3758,(R u8 Z261 8),(R u8 Z261 8)⟩,⟨Z1205,(R (R Z4910 u12 12) u76 76),Z1205,Z1205⟩,⟨(R u8 Z2039 8),(R Z5660 u60 60),(R u8 Z2039 8),(R u8 Z2039 8)⟩,⟨Z2768,(R (R Z6891 u34 34) u98 98),Z2768,Z2768⟩⟩,⟨⟨(R Z506 u76 76),(R (R Z4102 u12 12) u76 76),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1374,(R (R Z4991 u12 12) u76 76),Z1374,Z1374⟩,⟨Z2232,(R Z5863 u60 60),Z2232,Z2232⟩,⟨(R u49 Z2895 49),Z7062,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4248,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1507 29),Z5068,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2339 45),Z6156,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R Z3104 u128 128),Z7334,(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3545,(R (R Z7746 u34 34) u98 98),(R u1 Z36 1)⟩,⟨Z1118,Z4602,Z1118,Z1118⟩,⟨(R Z1866 u98 98),Z5499,(R Z1866 u98 98),(R Z1866 u98 98)⟩,⟨(R u49 Z2591 49),Z6668,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R Z299 u72 72),Z3850,(R Z299 u72 72),(R Z299 u72 72)⟩,⟨(R u84 Z1245 84),(R (R Z4927 u12 12) u76 76),(R u84 Z1245 84),(R u84 Z1245 84)⟩,⟨(R (R Z2078 u72 72) u103 103),Z5711,(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨Z2785,Z6914,Z2785,Z2785⟩⟩,⟨⟨(R Z561 u76 76),Z4123,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨Z1410,(R (R (R Z5009 u12 12) u60 60) u76 76),Z1410,Z1410⟩,⟨Z2269,Z5996,Z2269,Z2269⟩,⟨Z2983,Z7116,Z2983,Z2983⟩⟩,⟨⟨Z934,Z4356,Z934,Z934⟩,⟨(R u29 Z1555 29),(R Z5162 u60 60),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2386 45),(R (R Z6256 u34 34) u98 98),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3237,Z7375,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3614,Z7799,(R u1 Z92 1)⟩,⟨Z1148,(R (R Z4647 u103 103) u127 127),Z1148,Z1148⟩,⟨(R Z1949 u34 34),(R Z5531 u127 127),(R Z1949 u34 34),(R Z1949 u34 34)⟩,⟨(R (R Z2652 u20 20) u60 60),(R (R Z6754 u34 34) u98 98),(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨(R u8 Z356 8),Z3883,(R u8 Z356 8),(R u8 Z356 8)⟩,⟨Z1315,(R (R Z4959 u12 12) u76 76),Z1315,Z1315⟩,⟨(R Z2158 u34 34),(R (R Z5767 u103 103) u127 127),(R Z2158 u34 34),(R Z2158 u34 34)⟩,⟨Z2841,Z6974,Z2841,Z2841⟩⟩,⟨⟨Z696,Z4163,Z696,Z696⟩,⟨(R Z1462 u76 76),(R (R (R Z5026 u12 12) u60 60) u76 76),(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨(R u45 Z2299 45),Z6056,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3017,Z7148,Z3017,Z3017⟩⟩,⟨⟨Z988,(R Z4418 u127 127),Z988,Z988⟩,⟨(R u64 Z1624 64),Z5230,(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u80 Z2468 80),Z6416,(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨Z3327,(R (R Z7529 u34 34) u98 98),Z3327,Z3327⟩⟩⟩,⟨⟨⟨Z141,Z3688,Z141,Z141⟩,⟨Z1183,Z4716,Z1183,Z1183⟩,⟨Z1983,Z5577,Z1983,Z1983⟩,⟨(R u84 Z2674 84),(R (R Z6843 u34 34) u98 98),(R u84 Z2674 84),(R u84 Z2674 84)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4078 u12 12) u76 76),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1346,(R (R Z4975 u12 12) u76 76),Z1346,Z1346⟩,⟨Z2209,(R Z5828 u103 103),Z2209,Z2209⟩,⟨Z2863,Z7002,Z2863,Z2863⟩⟩,⟨⟨(R u80 Z756 80),Z4211,(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u93 Z1491 93),(R (R Z5042 u12 12) u76 76),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2322 109),Z6102,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R Z3051 u127 127),(R (R Z7248 u34 34) u98 98),(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨(R u84 Z1031 84),Z4518,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1774,Z5303,Z1774,Z1774⟩,⟨(R u113 Z2511 113),Z6476,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3427,(R (R Z7643 u34 34) u98 98),Z3427,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3505,Z7708,(R u65 Z23 65)⟩,⟨Z1091,(R Z4560 u103 103),Z1091,Z1091⟩,⟨Z1837,(R Z5461 u60 60),Z1837,Z1837⟩,⟨(R u113 Z2555 113),(R (R Z6564 u34 34) u98 98),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z281,Z3763,Z281,Z281⟩,⟨(R u8 Z1217 8),(R (R Z4914 u12 12) u76 76),(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨Z2044,(R Z5682 u103 103),Z2044,Z2044⟩,⟨Z2772,Z6895,Z2772,Z2772⟩⟩,⟨⟨(R Z511 u76 76),(R (R Z4107 u12 12) u76 76),(R Z511 u76 76),(R Z511 u76 76)⟩,⟨Z1381,(R (R Z4997 u12 12) u76 76),Z1381,Z1381⟩,⟨Z2237,(R Z5868 u127 127),Z2237,Z2237⟩,⟨(R u113 Z2933 113),(R (R Z7085 u34 34) u98 98),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z883,Z4316,Z883,Z883⟩,⟨(R u93 Z1527 93),Z5100,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2359 109),Z6180,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7344,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3572,(R (R Z7755 u34 34) u98 98),(R u1 Z43 1)⟩,⟨Z1131,(R Z4610 u60 60),Z1131,Z1131⟩,⟨(R Z1870 u98 98),(R Z5503 u60 60),(R Z1870 u98 98),(R Z1870 u98 98)⟩,⟨(R u113 Z2612 113),Z6713,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u8 Z309 8),Z3861,(R u8 Z309 8),(R u8 Z309 8)⟩,⟨(R u29 Z1266 29),(R (R Z4932 u12 12) u76 76),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R Z2082 u72 72),(R Z5727 u103 103),(R Z2082 u72 72),(R Z2082 u72 72)⟩,⟨Z2797,(R (R Z6949 u34 34) u98 98),Z2797,Z2797⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4132,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1414,(R (R Z5014 u12 12) u76 76),Z1414,Z1414⟩,⟨Z2274,Z6012,Z2274,Z2274⟩,⟨Z2987,Z7121,Z2987,Z2987⟩⟩,⟨⟨(R Z958 u20 20),Z4364,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R u29 Z1565 29),Z5173,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u45 Z2396 45),Z6280,(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨(R u64 Z3272 64),Z7499,(R u64 Z3272 64),(R u64 Z3272 64)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3620,Z7805,(R u1 Z102 1)⟩,⟨Z1155,(R Z4671 u127 127),Z1155,Z1155⟩,⟨Z1960,Z5538,Z1960,Z1960⟩,⟨Z2660,(R (R Z6796 u34 34) u98 98),Z2660,Z2660⟩⟩,⟨⟨(R u8 Z363 8),(R (R Z4050 u12 12) u76 76),(R u8 Z363 8),(R u8 Z363 8)⟩,⟨Z1323,(R (R (R Z4963 u12 12) u60 60) u76 76),Z1323,Z1323⟩,⟨Z2174,(R (R Z5793 u60 60) u103 103),Z2174,Z2174⟩,⟨(R u64 Z2845 64),Z6979,(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩,⟨⟨(R u80 Z711 80),Z4175,(R u80 Z711 80),(R u80 Z711 80)⟩,⟨(R u29 Z1472 29),(R (R (R Z5030 u12 12) u76 76) u103 103),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u45 Z2304 45),(R (R Z6062 u34 34) u98 98),(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨(R Z3023 u60 60),Z7163,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R u84 Z1019 84),Z4455,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u80 Z1644 80),Z5253,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u80 Z2476 80),Z6428,(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3339,(R (R Z7588 u34 34) u98 98),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3710,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1190,(R Z4722 u60 60),Z1190,Z1190⟩,⟨Z1998,(R Z5584 u60 60),Z1998,Z1998⟩,⟨(R u113 Z2714 113),Z6848,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4083 u12 12) u76 76),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1351,(R (R Z4979 u12 12) u76 76),Z1351,Z1351⟩,⟨Z2213,(R (R Z5835 u60 60) u103 103),Z2213,Z2213⟩,⟨Z2872,Z7011,Z2872,Z2872⟩⟩,⟨⟨Z776,(R Z4223 u103 103),Z776,Z776⟩,⟨(R u93 Z1495 93),(R (R (R Z5046 u12 12) u76 76) u127 127),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2326 109),Z6122,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3086,(R (R Z7252 u34 34) u98 98),Z3086,Z3086⟩⟩,⟨⟨(R u84 Z1035 84),(R Z4524 u103 103),(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1801,(R (R Z5311 u60 60) u127 127),Z1801,Z1801⟩,⟨(R u113 Z2515 113),Z6500,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3455,(R (R Z7647 u34 34) u98 98),Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3531,(R (R Z7736 u34 34) u98 98),(R u65 Z27 65)⟩,⟨Z1101,(R Z4579 u60 60),Z1101,Z1101⟩,⟨Z1851,Z5471,Z1851,Z1851⟩,⟨(R u49 Z2576 49),Z6584,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z291,Z3794,Z291,Z291⟩,⟨Z1229,(R (R (R Z4918 u12 12) u60 60) u76 76),Z1229,Z1229⟩,⟨(R u8 Z2048 8),Z5698,(R u8 Z2048 8),(R u8 Z2048 8)⟩,⟨Z2776,Z6905,Z2776,Z2776⟩⟩,⟨⟨(R Z536 u12 12),(R (R (R Z4112 u12 12) u60 60) u76 76),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨Z1388,(R (R (R Z5001 u12 12) u76 76) u127 127),Z1388,Z1388⟩,⟨Z2241,Z5968,Z2241,Z2241⟩,⟨Z2946,Z7096,Z2946,Z2946⟩⟩,⟨⟨(R u84 Z920 84),Z4334,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R u93 Z1531 93),Z5125,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2363 109),(R (R Z6196 u34 34) u98 98),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3183,(R (R Z7356 u34 34) u98 98),Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3582,(R (R Z7761 u34 34) u98 98),(R u65 Z66 65)⟩,⟨Z1138,(R Z4618 u127 127),Z1138,Z1138⟩,⟨(R u109 Z1906 109),(R (R Z5507 u60 60) u127 127),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2616 113),Z6723,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z340,Z3875,Z340,Z340⟩,⟨(R u93 Z1287 93),(R (R (R Z4936 u12 12) u76 76) u127 127),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 Z2115 109),Z5738,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2820,(R (R Z6961 u34 34) u98 98),Z2820,Z2820⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4147,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1443,(R (R (R Z5018 u12 12) u60 60) u76 76),Z1443,Z1443⟩,⟨Z2282,Z6034,Z2282,Z2282⟩,⟨Z2993,(R (R Z7130 u34 34) u98 98),Z2993,Z2993⟩⟩,⟨⟨(R u84 Z968 84),Z4384,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R u29 Z1569 29),Z5185,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u109 Z2412 109),Z6356,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨(R u64 Z3279 64),Z7506,(R u64 Z3279 64),(R u64 Z3279 64)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3671,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1167,(R Z4698 u60 60),Z1167,Z1167⟩,⟨Z1970,(R Z5558 u127 127),Z1970,Z1970⟩,⟨Z2665,(R (R Z6819 u34 34) u98 98),Z2665,Z2665⟩⟩,⟨⟨(R u8 Z372 8),(R (R Z4062 u12 12) u76 76),(R u8 Z372 8),(R u8 Z372 8)⟩,⟨Z1332,(R (R Z4967 u12 12) u76 76),Z1332,Z1332⟩,⟨Z2185,(R Z5804 u60 60),Z2185,Z2185⟩,⟨(R u64 Z2849 64),Z6986,(R u64 Z2849 64),(R u64 Z2849 64)⟩⟩,⟨⟨Z722,(R Z4180 u60 60),Z722,Z722⟩,⟨(R u29 Z1483 29),(R (R (R Z5034 u12 12) u76 76) u103 103),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2314 109),Z6072,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3033,Z7185,Z3033,Z3033⟩⟩,⟨⟨(R u84 Z1023 84),Z4472,(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5286 u103 103),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2492 49),(R (R Z6454 u34 34) u98 98),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3361,(R (R Z7592 u34 34) u98 98),Z3361,Z3361⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3718,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1196,(R Z4730 u127 127),Z1196,Z1196⟩,⟨Z2030,Z5620,Z2030,Z2030⟩,⟨Z2748,Z6857,Z2748,Z2748⟩⟩,⟨⟨Z476,(R (R Z4088 u12 12) u76 76),Z476,Z476⟩,⟨Z1356,(R (R (R Z4983 u12 12) u76 76) u103 103),Z1356,Z1356⟩,⟨Z2219,(R Z5850 u60 60),Z2219,Z2219⟩,⟨Z2882,Z7049,Z2882,Z2882⟩⟩,⟨⟨(R u80 Z819 80),Z4236,(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R u93 Z1499 93),(R (R (R Z5050 u12 12) u76 76) u127 127),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2331 45),Z6134,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3093,(R (R Z7310 u34 34) u98 98),Z3093,Z3093⟩⟩,⟨⟨(R u84 Z1039 84),Z4538,(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨(R Z1814 u103 103),Z5425,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2519 113),Z6528,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3462,Z7652,Z3462,Z3462⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3488,(R (R Z7688 u34 34) u98 98),(R u1 Z5 1)⟩,⟨(R u29 Z1050 29),(R Z4544 u60 60),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1824,Z5441,Z1824,Z1824⟩,⟨(R u49 Z2526 49),(R (R Z6542 u34 34) u98 98),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z244,Z3738,Z244,Z244⟩,⟨Z1201,(R (R Z4907 u12 12) u76 76),Z1201,Z1201⟩,⟨Z2035,Z5643,Z2035,Z2035⟩,⟨Z2762,Z6888,Z2762,Z2762⟩⟩,⟨⟨Z502,(R (R Z4095 u12 12) u76 76),Z502,Z502⟩,⟨Z1368,(R (R (R Z4988 u12 12) u60 60) u76 76),Z1368,Z1368⟩,⟨Z2229,(R Z5859 u127 127),Z2229,Z2229⟩,⟨(R Z2891 u128 128),(R (R Z7058 u34 34) u98 98),(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨(R u80 (R (R Z829 u72 72) u76 76) 80),(R Z4244 u60 60),(R u80 (R (R Z829 u72 72) u76 76) 80),(R u80 (R (R Z829 u72 72) u76 76) 80)⟩,⟨(R u29 Z1504 29),(R (R (R (R Z5055 u12 12) u60 60) u76 76) u127 127),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2336 45),Z6148,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R Z3101 u128 128),Z7323,(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3540,(R (R Z7743 u34 34) u98 98),(R u65 Z32 65)⟩,⟨Z1114,(R Z4591 u103 103),Z1114,Z1114⟩,⟨Z1863,Z5492,Z1863,Z1863⟩,⟨(R u49 Z2588 49),Z6616,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R Z296 u72 72),Z3823,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R u84 Z1238 84),(R (R Z4924 u12 12) u76 76),(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨Z2068,(R Z5705 u60 60),Z2068,Z2068⟩,⟨Z2781,Z6910,Z2781,Z2781⟩⟩,⟨⟨Z557,(R (R (R Z4119 u12 12) u76 76) u127 127),Z557,Z557⟩,⟨Z1407,(R (R Z5006 u12 12) u76 76),Z1407,Z1407⟩,⟨Z2253,(R (R Z5990 u34 34) u98 98),Z2253,Z2253⟩,⟨Z2978,(R (R Z7108 u34 34) u98 98),Z2978,Z2978⟩⟩,⟨⟨Z926,Z4350,Z926,Z926⟩,⟨(R u93 Z1536 93),Z5158,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u45 Z2383 45),Z6244,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R Z3208 u128 128),Z7364,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3595,Z7776,(R u1 Z89 1)⟩,⟨Z1145,(R (R Z4640 u60 60) u103 103),Z1145,Z1145⟩,⟨(R Z1946 u34 34),Z5528,(R Z1946 u34 34),(R Z1946 u34 34)⟩,⟨(R Z2649 u60 60),(R (R Z6738 u34 34) u98 98),(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z3880,(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨Z1307,(R (R Z4956 u12 12) u76 76),Z1307,Z1307⟩,⟨Z2136,(R Z5750 u60 60),Z2136,Z2136⟩,⟨(R (R Z2838 u103 103) u127 127),Z6971,(R (R Z2838 u103 103) u127 127),(R (R Z2838 u103 103) u127 127)⟩⟩,⟨⟨(R Z693 u16 16),Z4156,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1452,(R (R Z5023 u12 12) u76 76),Z1452,Z1452⟩,⟨(R Z2293 u76 76),Z6050,(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨Z2998,Z7138,Z2998,Z2998⟩⟩,⟨⟨Z979,(R Z4410 u60 60),Z979,Z979⟩,⟨(R u93 Z1591 93),Z5216,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u64 Z2452 64),Z6396,(R u64 Z2452 64),(R u64 Z2452 64)⟩,⟨Z3320,(R (R Z7524 u34 34) u98 98),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3680,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1178,(R Z4708 u127 127),Z1178,Z1178⟩,⟨(R Z1975 u98 98),(R Z5569 u60 60),(R Z1975 u98 98),(R Z1975 u98 98)⟩,⟨Z2671,(R (R Z6840 u34 34) u98 98),Z2671,Z2671⟩⟩,⟨⟨(R (R u8 Z379 8) u16 16),(R (R Z4071 u12 12) u76 76),(R (R u8 Z379 8) u16 16),(R (R u8 Z379 8) u16 16)⟩,⟨Z1343,(R (R Z4972 u12 12) u76 76),Z1343,Z1343⟩,⟨Z2197,(R Z5821 u103 103),Z2197,Z2197⟩,⟨(R u64 Z2858 64),(R (R Z6996 u34 34) u98 98),(R u64 Z2858 64),(R u64 Z2858 64)⟩⟩,⟨⟨(R Z748 u16 16),(R Z4187 u127 127),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1488 93),(R (R (R Z5039 u12 12) u60 60) u76 76),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2319 109),Z6086,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R Z3047 u127 127),(R (R Z7228 u34 34) u98 98),(R Z3047 u127 127),(R Z3047 u127 127)⟩⟩,⟨⟨(R u84 Z1028 84),Z4508,(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5299,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2508 113),Z6466,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3397,Z7634,Z3397,Z3397⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3500,(R (R Z7692 u34 34) u98 98),(R u65 Z20 65)⟩,⟨(R u93 Z1077 93),(R Z4552 u127 127),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1828,Z5458,Z1828,Z1828⟩,⟨(R u113 Z2550 113),(R (R Z6552 u34 34) u98 98),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u8 Z262 8),Z3759,(R u8 Z262 8),(R u8 Z262 8)⟩,⟨(R u8 Z1209 8),(R (R Z4911 u12 12) u76 76),(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R u8 Z2040 8),Z5670,(R u8 Z2040 8),(R u8 Z2040 8)⟩,⟨Z2769,Z6892,Z2769,Z2769⟩⟩,⟨⟨(R Z507 u76 76),(R (R Z4103 u12 12) u76 76),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1375,(R (R Z4993 u12 12) u76 76),Z1375,Z1375⟩,⟨Z2233,(R Z5865 u127 127),Z2233,Z2233⟩,⟨(R u113 Z2921 113),Z7063,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4250 u127 127),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1508 29),Z5092,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2356 109),Z6164,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7336,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3547,(R (R Z7748 u34 34) u98 98),(R u1 Z37 1)⟩,⟨Z1119,Z4606,Z1119,Z1119⟩,⟨(R Z1867 u98 98),(R Z5500 u60 60),(R Z1867 u98 98),(R Z1867 u98 98)⟩,⟨(R u113 Z2602 113),Z6676,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z300,Z3854,Z300,Z300⟩,⟨(R Z1251 u72 72),(R (R Z4928 u12 12) u76 76),(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R (R Z2079 u72 72) u103 103),Z5718,(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,⟨Z2787,Z6919,Z2787,Z2787⟩⟩,⟨⟨(R Z562 u76 76),Z4124,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1411,(R (R Z5010 u12 12) u76 76),Z1411,Z1411⟩,⟨Z2270,Z5998,Z2270,Z2270⟩,⟨Z2984,(R (R Z7118 u34 34) u98 98),Z2984,Z2984⟩⟩,⟨⟨Z936,(R Z4358 u60 60),Z936,Z936⟩,⟨(R u29 Z1556 29),Z5163,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 Z2393 45),Z6260,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨(R u64 Z3266 64),Z7489,(R u64 Z3266 64),(R u64 Z3266 64)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3615,Z7801,(R u1 Z99 1)⟩,⟨Z1149,(R (R Z4648 u103 103) u127 127),Z1149,Z1149⟩,⟨(R Z1950 u34 34),Z5532,(R Z1950 u34 34),(R Z1950 u34 34)⟩,⟨(R (R Z2653 u20 20) u60 60),Z6766,(R (R Z2653 u20 20) u60 60),(R (R Z2653 u20 20) u60 60)⟩⟩,⟨⟨(R u8 Z357 8),Z3884,(R u8 Z357 8),(R u8 Z357 8)⟩,⟨Z1316,(R (R Z4960 u12 12) u76 76),Z1316,Z1316⟩,⟨Z2159,(R Z5788 u127 127),Z2159,Z2159⟩,⟨(R u64 Z2842 64),Z6976,(R u64 Z2842 64),(R u64 Z2842 64)⟩⟩,⟨⟨(R u80 Z708 80),Z4170,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u29 Z1469 29),(R (R Z5027 u12 12) u76 76),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2300 45),Z6058,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3018,Z7152,Z3018,Z3018⟩⟩,⟨⟨(R u84 Z1016 84),(R Z4420 u127 127),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R Z1627 u16 16),Z5233,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u80 Z2470 80),Z6418,(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3333,Z7532,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u8 Z148 8),Z3689,(R u8 Z148 8),(R u8 Z148 8)⟩,⟨Z1184,(R Z4718 u127 127),Z1184,Z1184⟩,⟨Z1984,(R Z5578 u60 60),Z1984,Z1984⟩,⟨Z2675,(R (R Z6844 u34 34) u98 98),Z2675,Z2675⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4079 u12 12) u76 76),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1347,(R (R (R Z4976 u12 12) u60 60) u76 76),Z1347,Z1347⟩,⟨Z2210,(R (R Z5829 u60 60) u103 103),Z2210,Z2210⟩,⟨Z2867,Z7003,Z2867,Z2867⟩⟩,⟨⟨(R u80 Z757 80),Z4215,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u93 Z1492 93),(R (R Z5043 u12 12) u76 76),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2323 109),Z6106,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3080,(R (R Z7249 u34 34) u98 98),Z3080,Z3080⟩⟩,⟨⟨(R u84 Z1032 84),Z4519,(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨Z1788,(R Z5304 u60 60),Z1788,Z1788⟩,⟨(R u113 Z2512 113),Z6488,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3451,(R (R Z7644 u34 34) u98 98),Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3506,(R (R Z7733 u34 34) u98 98),(R u65 Z24 65)⟩,⟨Z1095,Z4563,Z1095,Z1095⟩,⟨Z1838,Z5464,Z1838,Z1838⟩,⟨(R u113 Z2557 113),Z6570,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z282,Z3773,Z282,Z282⟩,⟨(R u8 Z1221 8),(R (R Z4915 u12 12) u76 76),(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨(R u8 Z2045 8),(R Z5683 u103 103),(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨Z2773,Z6896,Z2773,Z2773⟩⟩,⟨⟨Z512,(R (R Z4108 u12 12) u76 76),Z512,Z512⟩,⟨Z1382,(R (R Z4998 u12 12) u76 76),Z1382,Z1382⟩,⟨Z2238,(R (R Z5872 u60 60) u127 127),Z2238,Z2238⟩,⟨(R u113 Z2934 113),Z7089,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z905 u20 20),Z4318,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R u93 Z1528 93),Z5110,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2360 109),Z6182,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z7353 u34 34) u98 98),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3574,(R (R Z7756 u34 34) u98 98),(R u65 Z62 65)⟩,⟨Z1133,(R Z4612 u60 60),Z1133,Z1133⟩,⟨Z1871,Z5504,Z1871,Z1871⟩,⟨(R u113 Z2613 113),Z6714,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u8 Z310 8),Z3866,(R u8 Z310 8),(R u8 Z310 8)⟩,⟨(R u29 Z1267 29),(R (R Z4933 u12 12) u76 76),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2083,(R (R Z5729 u60 60) u103 103),Z2083,Z2083⟩,⟨Z2803,Z6950,Z2803,Z2803⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4134,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R (R (R Z1437 u12 12) u20 20) u60 60),(R (R Z5015 u12 12) u76 76),(R (R (R Z1437 u12 12) u20 20) u60 60),(R (R (R Z1437 u12 12) u20 20) u60 60)⟩,⟨Z2276,Z6016,Z2276,Z2276⟩,⟨Z2988,Z7124,Z2988,Z2988⟩⟩,⟨⟨(R Z959 u20 20),(R Z4366 u127 127),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u29 Z1566 29),Z5176,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u45 Z2397 45),Z6288,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨(R u64 Z3273 64),Z7501,(R u64 Z3273 64),(R u64 Z3273 64)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3642,Z7808,(R u1 Z103 1)⟩,⟨Z1158,(R Z4691 u127 127),Z1158,Z1158⟩,⟨Z1964,(R Z5539 u60 60),Z1964,Z1964⟩,⟨(R u84 Z2661 84),(R (R Z6808 u34 34) u98 98),(R u84 Z2661 84),(R u84 Z2661 84)⟩⟩,⟨⟨(R u8 Z365 8),(R (R Z4051 u12 12) u76 76),(R u8 Z365 8),(R u8 Z365 8)⟩,⟨Z1327,(R (R Z4964 u12 12) u76 76),Z1327,Z1327⟩,⟨Z2178,Z5797,Z2178,Z2178⟩,⟨Z2846,Z6980,Z2846,Z2846⟩⟩,⟨⟨(R u80 Z712 80),Z4176,(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u29 Z1474 29),(R (R (R Z5031 u12 12) u76 76) u103 103),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2306 45),(R (R Z6064 u34 34) u98 98),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R Z3024 u60 60),Z7174,(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩,⟨⟨(R u84 Z1020 84),(R Z4458 u60 60),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R u80 Z1646 80),(R Z5260 u103 103),(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u80 Z2479 80),Z6432,(R u80 Z2479 80),(R u80 Z2479 80)⟩,⟨Z3351,(R (R Z7589 u34 34) u98 98),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),Z3712,(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨Z1191,(R Z4724 u60 60),Z1191,Z1191⟩,⟨Z1999,(R (R Z5585 u60 60) u127 127),Z1999,Z1999⟩,⟨(R u113 Z2719 113),Z6849,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z455,(R (R Z4084 u12 12) u76 76),Z455,Z455⟩,⟨Z1353,(R (R Z4980 u12 12) u76 76),Z1353,Z1353⟩,⟨Z2214,(R (R (R Z5836 u60 60) u103 103) u127 127),Z2214,Z2214⟩,⟨Z2876,Z7012,Z2876,Z2876⟩⟩,⟨⟨(R u80 Z806 80),(R Z4224 u103 103),(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u93 Z1496 93),(R (R Z5047 u12 12) u76 76),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2328 109),Z6128,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3087,Z7272,Z3087,Z3087⟩⟩,⟨⟨(R u84 Z1036 84),Z4527,(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨Z1811,Z5420,Z1811,Z1811⟩,⟨(R u113 Z2516 113),Z6512,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3456,(R (R Z7648 u34 34) u98 98),Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3533,(R (R Z7738 u34 34) u98 98),(R u65 Z28 65)⟩,⟨Z1102,Z4583,Z1102,Z1102⟩,⟨Z1852,Z5475,Z1852,Z1852⟩,⟨(R u49 Z2577 49),Z6586,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z292,Z3795,Z292,Z292⟩,⟨Z1231,(R (R Z4919 u12 12) u76 76),Z1231,Z1231⟩,⟨(R u8 Z2049 8),(R Z5699 u60 60),(R u8 Z2049 8),(R u8 Z2049 8)⟩,⟨Z2777,Z6906,Z2777,Z2777⟩⟩,⟨⟨Z550,(R (R Z4114 u12 12) u76 76),Z550,Z550⟩,⟨Z1391,(R (R Z5002 u12 12) u76 76),Z1391,Z1391⟩,⟨Z2242,Z5980,Z2242,Z2242⟩,⟨Z2965,(R (R Z7097 u34 34) u98 98),Z2965,Z2965⟩⟩,⟨⟨(R u84 Z921 84),Z4335,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R u93 Z1532 93),(R Z5126 u127 127),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2364 109),Z6218,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3202,(R (R Z7357 u34 34) u98 98),Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3585,Z7769,(R u65 Z67 65)⟩,⟨Z1140,(R Z4620 u127 127),Z1140,Z1140⟩,⟨(R Z1920 u103 103),(R Z5508 u127 127),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u113 Z2617 113),Z6724,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z343,Z3876,Z343,Z343⟩,⟨(R u93 Z1292 93),(R (R Z4952 u12 12) u76 76),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 Z2116 109),Z5739,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R (R Z2834 u103 103) u127 127),Z6962,(R (R Z2834 u103 103) u127 127),(R (R Z2834 u103 103) u127 127)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4148,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u84 Z1444 84),(R (R Z5019 u12 12) u76 76),(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨Z2285,Z6036,Z2285,Z2285⟩,⟨Z2994,(R (R Z7131 u34 34) u98 98),Z2994,Z2994⟩⟩,⟨⟨(R u84 Z969 84),(R Z4392 u103 103),(R u84 Z969 84),(R u84 Z969 84)⟩,⟨(R u93 Z1580 93),(R Z5186 u127 127),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2421 109),Z6360,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨(R u64 Z3280 64),Z7509,(R u64 Z3280 64),(R u64 Z3280 64)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3672,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1169,(R Z4700 u60 60),Z1169,Z1169⟩,⟨(R Z1971 u98 98),(R Z5561 u103 103),(R Z1971 u98 98),(R Z1971 u98 98)⟩,⟨Z2666,Z6821,Z2666,Z2666⟩⟩,⟨⟨(R (R u8 Z374 8) u16 16),(R (R Z4063 u12 12) u76 76),(R (R u8 Z374 8) u16 16),(R (R u8 Z374 8) u16 16)⟩,⟨Z1333,(R (R Z4968 u12 12) u76 76),Z1333,Z1333⟩,⟨(R Z2186 u98 98),(R Z5806 u127 127),(R Z2186 u98 98),(R Z2186 u98 98)⟩,⟨(R u64 Z2851 64),(R (R Z6992 u34 34) u98 98),(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩,⟨⟨Z724,Z4182,Z724,Z724⟩,⟨(R u93 Z1484 93),(R (R (R (R Z5035 u12 12) u76 76) u103 103) u127 127),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2315 109),Z6074,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3034,Z7186,Z3034,Z3034⟩⟩,⟨⟨(R u84 Z1024 84),Z4476,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5287 u103 103),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2496 49),(R (R Z6456 u34 34) u98 98),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3385,(R (R Z7593 u34 34) u98 98),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3719,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1197,(R Z4731 u127 127),Z1197,Z1197⟩,⟨Z2031,(R Z5627 u103 103),Z2031,Z2031⟩,⟨Z2749,Z6863,Z2749,Z2749⟩⟩,⟨⟨Z478,(R (R (R Z4090 u12 12) u76 76) u103 103),Z478,Z478⟩,⟨Z1357,(R (R Z4984 u12 12) u76 76),Z1357,Z1357⟩,⟨Z2220,(R (R Z5851 u60 60) u127 127),Z2220,Z2220⟩,⟨Z2885,Z7054,Z2885,Z2885⟩⟩,⟨⟨(R u80 (R (R Z824 u72 72) u76 76) 80),Z4239,(R u80 (R (R Z824 u72 72) u76 76) 80),(R u80 (R (R Z824 u72 72) u76 76) 80)⟩,⟨Z1500,(R (R (R Z5051 u12 12) u60 60) u76 76),Z1500,Z1500⟩,⟨(R u45 Z2332 45),Z6136,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3094,Z7311,Z3094,Z3094⟩⟩,⟨⟨(R u84 Z1040 84),Z4539,(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨Z1815,Z5426,Z1815,Z1815⟩,⟨(R u113 Z2521 113),(R (R Z6534 u34 34) u98 98),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3463,Z7653,Z3463,Z3463⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3489,(R (R Z7689 u34 34) u98 98),(R u1 Z10 1)⟩,⟨(R u29 Z1051 29),Z4546,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1825,(R Z5442 u127 127),Z1825,Z1825⟩,⟨(R u49 Z2529 49),(R (R Z6544 u34 34) u98 98),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z247,Z3741,Z247,Z247⟩,⟨Z1203,(R (R Z4908 u12 12) u76 76),Z1203,Z1203⟩,⟨(R u8 Z2037 8),(R Z5644 u60 60),(R u8 Z2037 8),(R u8 Z2037 8)⟩,⟨Z2763,Z6889,Z2763,Z2763⟩⟩,⟨⟨Z503,(R (R Z4099 u12 12) u76 76),Z503,Z503⟩,⟨Z1369,(R (R Z4989 u12 12) u76 76),Z1369,Z1369⟩,⟨Z2230,(R Z5860 u60 60),Z2230,Z2230⟩,⟨(R Z2892 u128 128),Z7059,(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4246,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1505 29),(R (R (R Z5056 u12 12) u76 76) u127 127),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2337 45),Z6153,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3102,Z7332,Z3102,Z3102⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3542,(R (R Z7744 u34 34) u98 98),(R u65 Z34 65)⟩,⟨Z1116,(R Z4592 u103 103),Z1116,Z1116⟩,⟨Z1864,(R Z5496 u60 60),Z1864,Z1864⟩,⟨(R u49 Z2589 49),Z6656,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R Z297 u72 72),Z3829,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨(R u84 Z1240 84),(R (R Z4925 u12 12) u76 76),(R u84 Z1240 84),(R u84 Z1240 84)⟩,⟨Z2070,(R (R Z5706 u60 60) u127 127),Z2070,Z2070⟩,⟨Z2782,Z6912,Z2782,Z2782⟩⟩,⟨⟨(R Z559 u76 76),(R (R (R Z4120 u12 12) u76 76) u127 127),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨Z1408,(R (R Z5007 u12 12) u76 76),Z1408,Z1408⟩,⟨(R (R Z2266 u12 12) u60 60),(R (R Z5992 u34 34) u98 98),(R (R Z2266 u12 12) u60 60),(R (R Z2266 u12 12) u60 60)⟩,⟨Z2979,Z7110,Z2979,Z2979⟩⟩,⟨⟨Z927,Z4352,Z927,Z927⟩,⟨Z1553,Z5159,Z1553,Z1553⟩,⟨(R u45 Z2384 45),Z6246,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3209,Z7365,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3596,Z7778,(R u1 Z90 1)⟩,⟨Z1146,(R Z4643 u103 103),Z1146,Z1146⟩,⟨(R Z1947 u34 34),(R Z5529 u60 60),(R Z1947 u34 34),(R Z1947 u34 34)⟩,⟨(R (R Z2650 u20 20) u60 60),Z6740,(R (R Z2650 u20 20) u60 60),(R (R Z2650 u20 20) u60 60)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z3881,(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨Z1309,(R (R Z4957 u12 12) u76 76),Z1309,Z1309⟩,⟨Z2152,(R (R Z5751 u60 60) u127 127),Z2152,Z2152⟩,⟨(R (R Z2839 u103 103) u127 127),(R (R Z6972 u34 34) u98 98),(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨(R Z694 u16 16),(R Z4159 u103 103),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u84 Z1454 84),(R (R Z5024 u12 12) u76 76),(R u84 Z1454 84),(R u84 Z1454 84)⟩,⟨(R Z2294 u76 76),Z6054,(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z2999,Z7139,Z2999,Z2999⟩⟩,⟨⟨Z980,(R Z4412 u60 60),Z980,Z980⟩,⟨(R u93 Z1593 93),Z5224,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R Z2457 u16 16),Z6404,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3324,(R (R Z7525 u34 34) u98 98),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3682,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1180,(R Z4712 u60 60),Z1180,Z1180⟩,⟨(R Z1976 u98 98),(R Z5574 u60 60),(R Z1976 u98 98),(R Z1976 u98 98)⟩,⟨(R u84 Z2672 84),(R (R Z6841 u34 34) u98 98),(R u84 Z2672 84),(R u84 Z2672 84)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4074 u12 12) u76 76),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1344,(R (R Z4973 u12 12) u76 76),Z1344,Z1344⟩,⟨Z2198,(R (R Z5825 u60 60) u103 103),Z2198,Z2198⟩,⟨Z2859,(R (R Z6997 u34 34) u98 98),Z2859,Z2859⟩⟩,⟨⟨Z750,(R Z4188 u127 127),Z750,Z750⟩,⟨(R u93 Z1489 93),(R (R Z5040 u12 12) u76 76),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2320 109),Z6088,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R Z3048 u127 127),Z7229,(R Z3048 u127 127),(R Z3048 u127 127)⟩⟩,⟨⟨(R u84 Z1029 84),(R Z4512 u127 127),(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1765,(R Z5300 u60 60),Z1765,Z1765⟩,⟨(R u113 Z2509 113),Z6470,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3399,Z7635,Z3399,Z3399⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3501,Z7697,(R u65 Z21 65)⟩,⟨(R u93 Z1082 93),Z4556,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1835,Z5459,Z1835,Z1835⟩,⟨(R u113 Z2552 113),(R (R Z6556 u34 34) u98 98),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u8 Z263 8),Z3761,(R u8 Z263 8),(R u8 Z263 8)⟩,⟨(R u8 Z1211 8),(R (R Z4912 u12 12) u76 76),(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨Z2042,(R Z5671 u127 127),Z2042,Z2042⟩,⟨Z2770,Z6893,Z2770,Z2770⟩⟩,⟨⟨(R Z508 u76 76),(R (R Z4104 u12 12) u76 76),(R Z508 u76 76),(R Z508 u76 76)⟩,⟨Z1376,(R (R (R Z4994 u12 12) u76 76) u103 103),Z1376,Z1376⟩,⟨Z2235,(R Z5866 u60 60),Z2235,Z2235⟩,⟨(R u113 Z2927 113),Z7064,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4251 u127 127),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1509 29),Z5096,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2357 109),Z6170,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7341,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3564,(R (R Z7749 u34 34) u98 98),(R u1 Z38 1)⟩,⟨Z1120,Z4607,Z1120,Z1120⟩,⟨(R Z1868 u98 98),Z5501,(R Z1868 u98 98),(R Z1868 u98 98)⟩,⟨(R u113 Z2603 113),Z6696,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u8 Z307 8),Z3855,(R u8 Z307 8),(R u8 Z307 8)⟩,⟨Z1254,(R (R (R Z4929 u12 12) u76 76) u103 103),Z1254,Z1254⟩,⟨(R (R Z2080 u72 72) u103 103),Z5720,(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨Z2795,Z6920,Z2795,Z2795⟩⟩,⟨⟨(R Z563 u76 76),Z4130,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨Z1412,(R (R (R Z5011 u12 12) u76 76) u127 127),Z1412,Z1412⟩,⟨Z2271,Z6002,Z2271,Z2271⟩,⟨Z2985,Z7119,Z2985,Z2985⟩⟩,⟨⟨Z953,(R Z4360 u60 60),Z953,Z953⟩,⟨(R u29 Z1557 29),(R (R Z5169 u60 60) u103 103),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u45 Z2394 45),Z6268,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R u64 Z3267 64),(R (R Z7491 u34 34) u98 98),(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3617,Z7803,(R u1 Z100 1)⟩,⟨Z1152,Z4659,Z1152,Z1152⟩,⟨Z1953,(R Z5534 u103 103),Z1953,Z1953⟩,⟨(R (R Z2654 u20 20) u60 60),(R (R Z6769 u34 34) u98 98),(R (R Z2654 u20 20) u60 60),(R (R Z2654 u20 20) u60 60)⟩⟩,⟨⟨(R u8 Z359 8),Z3885,(R u8 Z359 8),(R u8 Z359 8)⟩,⟨Z1321,(R (R Z4961 u12 12) u76 76),Z1321,Z1321⟩,⟨Z2165,(R Z5790 u103 103),Z2165,Z2165⟩,⟨Z2843,Z6977,Z2843,Z2843⟩⟩,⟨⟨(R u80 Z709 80),Z4171,(R u80 Z709 80),(R u80 Z709 80)⟩,⟨(R u29 Z1470 29),(R (R (R Z5028 u12 12) u76 76) u127 127),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2302 45),Z6060,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R Z3021 u60 60),Z7154,(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨(R u84 Z1017 84),Z4443,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u80 Z1638 80),(R Z5234 u127 127),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨Z2472,Z6420,Z2472,Z2472⟩,⟨Z3335,(R (R Z7568 u34 34) u98 98),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z3707,(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨Z1186,(R Z4719 u127 127),Z1186,Z1186⟩,⟨Z1987,Z5579,Z1987,Z1987⟩,⟨(R u113 Z2708 113),(R (R Z6845 u34 34) u98 98),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4080 u12 12) u76 76),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1348,(R (R Z4977 u12 12) u76 76),Z1348,Z1348⟩,⟨Z2211,(R Z5833 u103 103),Z2211,Z2211⟩,⟨Z2869,Z7004,Z2869,Z2869⟩⟩,⟨⟨(R u80 Z758 80),Z4216,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u93 Z1493 93),(R (R (R Z5044 u12 12) u60 60) u76 76),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2324 109),Z6107,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3081,(R (R Z7250 u34 34) u98 98),Z3081,Z3081⟩⟩,⟨⟨(R u84 Z1033 84),Z4520,(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨Z1789,(R Z5306 u127 127),Z1789,Z1789⟩,⟨(R u113 Z2513 113),(R (R Z6494 u34 34) u98 98),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3452,(R (R Z7645 u34 34) u98 98),Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3527,(R (R Z7734 u34 34) u98 98),(R u65 Z25 65)⟩,⟨Z1096,Z4568,Z1096,Z1096⟩,⟨Z1849,(R Z5465 u103 103),Z1849,Z1849⟩,⟨(R Z2574 u98 98),Z6572,(R Z2574 u98 98),(R Z2574 u98 98)⟩⟩,⟨⟨Z283,Z3774,Z283,Z283⟩,⟨(R Z1223 u20 20),(R (R Z4916 u12 12) u76 76),(R Z1223 u20 20),(R Z1223 u20 20)⟩,⟨(R u8 Z2046 8),(R (R Z5686 u103 103) u127 127),(R u8 Z2046 8),(R u8 Z2046 8)⟩,⟨Z2774,Z6903,Z2774,Z2774⟩⟩,⟨⟨Z525,(R (R (R Z4110 u12 12) u60 60) u76 76),Z525,Z525⟩,⟨Z1383,(R (R (R Z4999 u12 12) u60 60) u76 76),Z1383,Z1383⟩,⟨Z2239,Z5954,Z2239,Z2239⟩,⟨(R u113 Z2939 113),Z7091,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R Z906 u20 20),Z4326,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u93 Z1529 93),Z5113,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2361 109),Z6184,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3158,(R (R Z7354 u34 34) u98 98),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3575,(R (R Z7757 u34 34) u98 98),(R u65 Z63 65)⟩,⟨Z1134,Z4615,Z1134,Z1134⟩,⟨(R u45 Z1873 45),(R Z5505 u127 127),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u113 Z2614 113),Z6719,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z320,Z3868,Z320,Z320⟩,⟨(R u93 Z1281 93),(R (R (R Z4934 u12 12) u60 60) u76 76),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u45 Z2084 45),Z5732,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2807,Z6953,Z2807,Z2807⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z4138,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R (R (R Z1438 u12 12) u20 20) u60 60),(R (R Z5016 u12 12) u76 76),(R (R (R Z1438 u12 12) u20 20) u60 60),(R (R (R Z1438 u12 12) u20 20) u60 60)⟩,⟨Z2279,Z6024,Z2279,Z2279⟩,⟨Z2989,(R (R Z7128 u34 34) u98 98),Z2989,Z2989⟩⟩,⟨⟨(R Z960 u20 20),(R Z4367 u127 127),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u29 Z1567 29),(R Z5182 u127 127),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u45 Z2398 45),Z6350,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨(R u64 Z3274 64),(R (R Z7502 u34 34) u98 98),(R u64 Z3274 64),(R u64 Z3274 64)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3649,Z7813,(R u1 Z104 1)⟩,⟨Z1161,Z4694,Z1161,Z1161⟩,⟨Z1965,Z5552,Z1965,Z1965⟩,⟨Z2662,Z6809,Z2662,Z2662⟩⟩,⟨⟨(R u8 Z366 8),(R (R Z4054 u12 12) u76 76),(R u8 Z366 8),(R u8 Z366 8)⟩,⟨Z1328,(R (R (R Z4965 u12 12) u76 76) u127 127),Z1328,Z1328⟩,⟨(R Z2183 u98 98),(R Z5799 u60 60),(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨Z2847,Z6983,Z2847,Z2847⟩⟩,⟨⟨(R u80 Z713 80),(R Z4178 u60 60),(R u80 Z713 80),(R u80 Z713 80)⟩,⟨(R u29 Z1476 29),(R (R (R Z5032 u12 12) u76 76) u103 103),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u45 Z2312 45),Z6066,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3028,Z7175,Z3028,Z3028⟩⟩,⟨⟨(R u84 Z1021 84),Z4462,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R u80 Z1649 80),Z5279,(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R Z2482 u128 128),Z6436,(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨Z3357,(R (R Z7590 u34 34) u98 98),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3715,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1193,(R (R Z4726 u60 60) u127 127),Z1193,Z1193⟩,⟨Z2001,(R Z5586 u127 127),Z2001,Z2001⟩,⟨Z2731,Z6850,Z2731,Z2731⟩⟩,⟨⟨Z459,(R (R Z4086 u12 12) u76 76),Z459,Z459⟩,⟨Z1354,(R (R Z4981 u12 12) u76 76),Z1354,Z1354⟩,⟨Z2215,(R Z5844 u60 60),Z2215,Z2215⟩,⟨Z2878,Z7016,Z2878,Z2878⟩⟩,⟨⟨(R u80 Z807 80),Z4227,(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R u93 Z1497 93),(R (R (R Z5048 u12 12) u60 60) u76 76),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨Z2329,(R (R Z6130 u34 34) u98 98),Z2329,Z2329⟩,⟨Z3088,Z7279,Z3088,Z3088⟩⟩,⟨⟨(R u84 Z1037 84),Z4534,(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨(R Z1812 u103 103),Z5421,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2517 113),Z6520,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3458,(R (R Z7649 u34 34) u98 98),Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3534,(R (R Z7739 u34 34) u98 98),(R u65 Z29 65)⟩,⟨Z1107,Z4584,Z1107,Z1107⟩,⟨Z1853,(R Z5478 u60 60),Z1853,Z1853⟩,⟨(R u49 Z2578 49),Z6588,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z293,Z3797,Z293,Z293⟩,⟨(R u84 Z1232 84),(R (R (R Z4920 u12 12) u76 76) u127 127),(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨(R u8 Z2050 8),Z5700,(R u8 Z2050 8),(R u8 Z2050 8)⟩,⟨Z2778,(R (R Z6907 u34 34) u98 98),Z2778,Z2778⟩⟩,⟨⟨Z551,(R (R Z4115 u12 12) u76 76),Z551,Z551⟩,⟨Z1394,(R (R Z5003 u12 12) u76 76),Z1394,Z1394⟩,⟨Z2243,Z5982,Z2243,Z2243⟩,⟨Z2973,Z7098,Z2973,Z2973⟩⟩,⟨⟨(R u84 Z922 84),Z4336,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u93 Z1533 93),Z5142,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2365 109),Z6224,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨(R Z3205 u128 128),(R (R Z7360 u34 34) u98 98),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3589,Z7770,(R u65 Z69 65)⟩,⟨Z1142,(R Z4623 u103 103),Z1142,Z1142⟩,⟨Z1924,Z5516,Z1924,Z1924⟩,⟨Z2626,Z6735,Z2626,Z2626⟩⟩,⟨⟨(R Z347 u72 72),Z3877,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R u93 Z1293 93),(R (R Z4953 u12 12) u76 76),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 Z2121 109),(R Z5740 u60 60),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R Z2835 u127 127),Z6963,(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4151,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1446,(R (R (R Z5020 u12 12) u76 76) u127 127),Z1446,Z1446⟩,⟨(R Z2290 u76 76),Z6038,(R Z2290 u76 76),(R Z2290 u76 76)⟩,⟨Z2995,(R (R Z7132 u34 34) u98 98),Z2995,Z2995⟩⟩,⟨⟨(R u84 Z970 84),Z4402,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R u93 Z1581 93),(R Z5190 u60 60),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R (R Z2433 u103 103) u127 127),Z6368,(R (R Z2433 u103 103) u127 127),(R (R Z2433 u103 103) u127 127)⟩,⟨(R u64 Z3284 64),(R (R Z7512 u34 34) u98 98),(R u64 Z3284 64),(R u64 Z3284 64)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3675,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1170,Z4702,Z1170,Z1170⟩,⟨(R Z1972 u98 98),(R Z5564 u103 103),(R Z1972 u98 98),(R Z1972 u98 98)⟩,⟨(R u84 Z2667 84),(R (R Z6829 u34 34) u98 98),(R u84 Z2667 84),(R u84 Z2667 84)⟩⟩,⟨⟨(R (R u8 Z375 8) u16 16),(R (R Z4064 u12 12) u76 76),(R (R u8 Z375 8) u16 16),(R (R u8 Z375 8) u16 16)⟩,⟨Z1335,(R (R Z4969 u12 12) u76 76),Z1335,Z1335⟩,⟨(R Z2188 u98 98),Z5807,(R Z2188 u98 98),(R Z2188 u98 98)⟩,⟨Z2853,(R (R Z6993 u34 34) u98 98),Z2853,Z2853⟩⟩,⟨⟨(R Z745 u16 16),Z4183,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u93 Z1485 93),(R (R Z5036 u12 12) u76 76),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2316 109),Z6078,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3035,Z7202,Z3035,Z3035⟩⟩,⟨⟨(R u84 Z1025 84),Z4492,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5290 u103 103),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2505 49),Z6458,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3392,Z7598,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3729,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1198,(R Z4732 u127 127),Z1198,Z1198⟩,⟨Z2032,(R Z5630 u103 103),Z2032,Z2032⟩,⟨Z2750,Z6884,Z2750,Z2750⟩⟩,⟨⟨(R Z483 u12 12),(R (R (R Z4091 u12 12) u76 76) u103 103),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1359,(R (R Z4985 u12 12) u76 76),Z1359,Z1359⟩,⟨Z2223,(R Z5852 u127 127),Z2223,Z2223⟩,⟨(R Z2887 u128 128),Z7055,(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨(R u80 (R (R Z825 u72 72) u76 76) 80),Z4240,(R u80 (R (R Z825 u72 72) u76 76) 80),(R u80 (R (R Z825 u72 72) u76 76) 80)⟩,⟨(R u29 Z1501 29),(R (R Z5052 u12 12) u76 76),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2333 45),Z6138,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3098,Z7317,Z3098,Z3098⟩⟩,⟨⟨(R u84 Z1041 84),Z4540,(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨(R Z1817 u103 103),Z5427,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2522,(R (R Z6536 u34 34) u98 98),Z2522,Z2522⟩,⟨Z3464,Z7662,Z3464,Z3464⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3493,(R (R Z7690 u34 34) u98 98),(R u1 Z18 1)⟩,⟨(R u93 Z1070 93),Z4547,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1826,Z5454,Z1826,Z1826⟩,⟨(R u49 Z2531 49),(R (R Z6548 u34 34) u98 98),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u8 Z259 8),Z3756,(R u8 Z259 8),(R u8 Z259 8)⟩,⟨(R u8 Z1204 8),(R (R Z4909 u12 12) u76 76),(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨Z2038,(R Z5646 u127 127),Z2038,Z2038⟩,⟨Z2764,Z6890,Z2764,Z2764⟩⟩,⟨⟨Z504,(R (R Z4101 u12 12) u76 76),Z504,Z504⟩,⟨Z1370,(R (R (R Z4990 u12 12) u76 76) u127 127),Z1370,Z1370⟩,⟨Z2231,(R (R Z5861 u60 60) u127 127),Z2231,Z2231⟩,⟨Z2893,Z7060,Z2893,Z2893⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4247,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1506 29),Z5067,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2338 45),Z6154,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R Z3103 u128 128),(R (R Z7333 u34 34) u98 98),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩⟩,⟨⟨⟨Z35,Z3543,(R (R Z7745 u34 34) u98 98),Z35⟩,⟨Z1117,Z4595,Z1117,Z1117⟩,⟨(R Z1865 u98 98),(R Z5498 u127 127),(R Z1865 u98 98),(R Z1865 u98 98)⟩,⟨(R u49 Z2590 49),Z6660,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z298,Z3830,Z298,Z298⟩,⟨Z1242,(R (R Z4926 u12 12) u76 76),Z1242,Z1242⟩,⟨Z2073,(R Z5707 u127 127),Z2073,Z2073⟩,⟨Z2783,Z6913,Z2783,Z2783⟩⟩,⟨⟨(R Z560 u76 76),Z4122,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨Z1409,(R (R Z5008 u12 12) u76 76),Z1409,Z1409⟩,⟨(R (R Z2267 u12 12) u60 60),Z5994,(R (R Z2267 u12 12) u60 60),(R (R Z2267 u12 12) u60 60)⟩,⟨Z2982,Z7114,Z2982,Z2982⟩⟩,⟨⟨Z929,Z4354,Z929,Z929⟩,⟨(R u29 Z1554 29),Z5160,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2385 45),Z6252,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R u64 Z3216 64),Z7366,(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3613,Z7797,(R u1 Z91 1)⟩,⟨Z1147,(R Z4644 u103 103),Z1147,Z1147⟩,⟨Z1948,Z5530,Z1948,Z1948⟩,⟨(R Z2651 u20 20),Z6741,(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨(R u8 Z354 8),Z3882,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1310,(R (R (R Z4958 u12 12) u76 76) u103 103),Z1310,Z1310⟩,⟨(R Z2157 u34 34),(R Z5766 u103 103),(R Z2157 u34 34),(R Z2157 u34 34)⟩,⟨Z2840,Z6973,Z2840,Z2840⟩⟩,⟨⟨(R Z695 u16 16),(R Z4160 u103 103),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u84 Z1457 84),(R (R Z5025 u12 12) u76 76),(R u84 Z1457 84),(R u84 Z1457 84)⟩,⟨(R u45 Z2297 45),Z6055,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3012,Z7145,Z3012,Z3012⟩⟩,⟨⟨Z981,Z4414,Z981,Z981⟩,⟨Z1606,Z5229,Z1606,Z1606⟩,⟨Z2466,(R (R Z6412 u34 34) u98 98),Z2466,Z2466⟩,⟨Z3325,(R (R Z7527 u34 34) u98 98),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3684,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1181,Z4714,Z1181,Z1181⟩,⟨Z1980,(R Z5576 u127 127),Z1980,Z1980⟩,⟨(R u84 Z2673 84),(R (R Z6842 u34 34) u98 98),(R u84 Z2673 84),(R u84 Z2673 84)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4075 u12 12) u76 76),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1345,(R (R Z4974 u12 12) u76 76),Z1345,Z1345⟩,⟨Z2199,(R (R Z5827 u103 103) u127 127),Z2199,Z2199⟩,⟨(R u64 Z2860 64),Z7001,(R u64 Z2860 64),(R u64 Z2860 64)⟩⟩,⟨⟨(R u80 Z755 80),Z4210,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u93 Z1490 93),(R (R (R Z5041 u12 12) u76 76) u127 127),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2321 109),Z6096,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R Z3050 u127 127),Z7234,(R Z3050 u127 127),(R Z3050 u127 127)⟩⟩,⟨⟨(R u84 Z1030 84),Z4516,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1770,(R Z5302 u127 127),Z1770,Z1770⟩,⟨(R u113 Z2510 113),Z6472,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3417,Z7638,Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3503,Z7701,(R u65 Z22 65)⟩,⟨(R u93 Z1083 93),(R Z4559 u103 103),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1836,Z5460,Z1836,Z1836⟩,⟨(R u113 Z2553 113),(R (R Z6560 u34 34) u98 98),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z267,Z3762,Z267,Z267⟩,⟨(R u8 Z1215 8),(R (R (R Z4913 u12 12) u76 76) u103 103),(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨(R u8 Z2043 8),Z5675,(R u8 Z2043 8),(R u8 Z2043 8)⟩,⟨Z2771,Z6894,Z2771,Z2771⟩⟩,⟨⟨(R Z509 u76 76),(R (R Z4106 u12 12) u76 76),(R Z509 u76 76),(R Z509 u76 76)⟩,⟨Z1380,(R (R Z4996 u12 12) u76 76),Z1380,Z1380⟩,⟨Z2236,(R (R Z5867 u60 60) u127 127),Z2236,Z2236⟩,⟨(R u113 Z2928 113),Z7083,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4252 u127 127),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1510 29),(R Z5099 u60 60),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2358 109),Z6172,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R Z7343 u34 34) u98 98),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3566,(R (R Z7754 u34 34) u98 98),(R u1 Z41 1)⟩,⟨Z1121,Z4608,Z1121,Z1121⟩,⟨Z1869,(R Z5502 u127 127),Z1869,Z1869⟩,⟨(R u113 Z2604 113),Z6704,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u8 Z308 8),Z3857,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨(R u29 Z1255 29),(R (R Z4931 u12 12) u76 76),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R (R Z2081 u72 72) u103 103),(R Z5726 u103 103),(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,⟨Z2796,Z6946,Z2796,Z2796⟩⟩,⟨⟨Z564,Z4131,Z564,Z564⟩,⟨Z1413,(R (R (R Z5013 u12 12) u76 76) u103 103),Z1413,Z1413⟩,⟨Z2273,Z6008,Z2273,Z2273⟩,⟨Z2986,Z7120,Z2986,Z2986⟩⟩,⟨⟨(R Z957 u20 20),Z4362,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u29 Z1564 29),(R Z5170 u103 103),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2395 45),Z6272,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨(R u64 Z3268 64),Z7498,(R u64 Z3268 64),(R u64 Z3268 64)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3618,Z7804,(R u1 Z101 1)⟩,⟨Z1154,(R Z4664 u60 60),Z1154,Z1154⟩,⟨Z1954,Z5536,Z1954,Z1954⟩,⟨Z2659,Z6770,Z2659,Z2659⟩⟩,⟨⟨(R u8 Z360 8),Z3886,(R u8 Z360 8),(R u8 Z360 8)⟩,⟨Z1322,(R (R Z4962 u12 12) u76 76),Z1322,Z1322⟩,⟨Z2172,(R Z5791 u103 103),Z2172,Z2172⟩,⟨Z2844,Z6978,Z2844,Z2844⟩⟩,⟨⟨(R u80 Z710 80),Z4174,(R u80 Z710 80),(R u80 Z710 80)⟩,⟨(R u29 Z1471 29),(R (R (R Z5029 u12 12) u76 76) u103 103),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u45 Z2303 45),(R (R Z6061 u34 34) u98 98),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R Z3022 u60 60),Z7159,(R Z3022 u60 60),(R Z3022 u60 60)⟩⟩,⟨⟨(R u84 Z1018 84),Z4450,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u80 Z1640 80),(R Z5244 u60 60),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u80 Z2474 80),Z6424,(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨Z3337,Z7570,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u84 Z177 84),Z3708,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨Z1187,(R Z4720 u127 127),Z1187,Z1187⟩,⟨Z1996,(R Z5580 u127 127),Z1996,Z1996⟩,⟨(R u113 Z2713 113),(R (R Z6846 u34 34) u98 98),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4082 u12 12) u76 76),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1349,(R (R (R Z4978 u12 12) u76 76) u127 127),Z1349,Z1349⟩,⟨Z2212,(R (R Z5834 u103 103) u127 127),Z2212,Z2212⟩,⟨Z2870,Z7010,Z2870,Z2870⟩⟩,⟨⟨(R u80 Z759 80),Z4219,(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u93 Z1494 93),(R (R Z5045 u12 12) u76 76),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2325 109),Z6120,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3082,(R (R Z7251 u34 34) u98 98),Z3082,Z3082⟩⟩,⟨⟨(R u84 Z1034 84),(R Z4522 u103 103),(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨Z1799,(R Z5310 u60 60),Z1799,Z1799⟩,⟨(R u113 Z2514 113),(R (R Z6496 u34 34) u98 98),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3454,(R (R Z7646 u34 34) u98 98),Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3528,(R (R Z7735 u34 34) u98 98),(R u65 Z26 65)⟩,⟨Z1099,Z4576,Z1099,Z1099⟩,⟨Z1850,(R Z5470 u60 60),Z1850,Z1850⟩,⟨Z2575,Z6580,Z2575,Z2575⟩⟩,⟨⟨Z290,Z3793,Z290,Z290⟩,⟨(R u84 Z1228 84),(R (R Z4917 u12 12) u76 76),(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨Z2047,(R Z5695 u60 60),Z2047,Z2047⟩,⟨Z2775,Z6904,Z2775,Z2775⟩⟩,⟨⟨Z531,(R (R (R Z4111 u12 12) u60 60) u76 76),Z531,Z531⟩,⟨Z1386,(R (R Z5000 u12 12) u76 76),Z1386,Z1386⟩,⟨Z2240,Z5958,Z2240,Z2240⟩,⟨Z2942,Z7095,Z2942,Z2942⟩⟩,⟨⟨(R Z907 u20 20),Z4332,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u93 Z1530 93),(R Z5114 u127 127),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2362 109),Z6192,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨(R u64 Z3169 64),(R (R Z7355 u34 34) u98 98),(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3581,(R (R Z7760 u34 34) u98 98),(R u65 Z64 65)⟩,⟨Z1137,Z4616,Z1137,Z1137⟩,⟨(R u109 Z1905 109),(R Z5506 u60 60),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2615 113),(R (R Z6721 u34 34) u98 98),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z326,Z3874,Z326,Z326⟩,⟨(R u93 Z1286 93),(R (R Z4935 u12 12) u76 76),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z2110 109),(R Z5735 u60 60),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2817,Z6956,Z2817,Z2817⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4146,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1440,(R (R Z5017 u12 12) u76 76),Z1440,Z1440⟩,⟨Z2280,Z6030,Z2280,Z2280⟩,⟨Z2991,(R (R Z7129 u34 34) u98 98),Z2991,Z2991⟩⟩,⟨⟨(R u84 Z967 84),Z4378,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R u29 Z1568 29),(R Z5184 u60 60),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 Z2409 109),Z6352,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨(R u64 Z3278 64),Z7503,(R u64 Z3278 64),(R u64 Z3278 64)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3651,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1166,Z4696,Z1166,Z1166⟩,⟨Z1966,Z5554,Z1966,Z1966⟩,⟨(R u84 Z2663 84),Z6818,(R u84 Z2663 84),(R u84 Z2663 84)⟩⟩,⟨⟨(R u8 Z369 8),(R (R Z4055 u12 12) u76 76),(R u8 Z369 8),(R u8 Z369 8)⟩,⟨Z1330,(R (R Z4966 u12 12) u76 76),Z1330,Z1330⟩,⟨(R Z2184 u98 98),(R Z5801 u127 127),(R Z2184 u98 98),(R Z2184 u98 98)⟩,⟨(R u64 Z2848 64),Z6984,(R u64 Z2848 64),(R u64 Z2848 64)⟩⟩,⟨⟨Z715,(R Z4179 u60 60),Z715,Z715⟩,⟨(R u29 Z1477 29),(R (R (R (R Z5033 u12 12) u60 60) u76 76) u103 103),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2313 109),Z6070,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3029,(R (R Z7178 u34 34) u98 98),Z3029,Z3029⟩⟩,⟨⟨(R u84 Z1022 84),(R Z4466 u127 127),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R Z1654 u128 128),(R Z5282 u60 60),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u49 Z2490 49),Z6444,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3359,(R (R Z7591 u34 34) u98 98),Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z218,Z3716,Z218,Z218⟩,⟨Z1195,(R (R Z4728 u60 60) u127 127),Z1195,Z1195⟩,⟨Z2002,Z5593,Z2002,Z2002⟩,⟨Z2734,Z6856,Z2734,Z2734⟩⟩,⟨⟨Z465,(R (R Z4087 u12 12) u76 76),Z465,Z465⟩,⟨Z1355,(R (R Z4982 u12 12) u76 76),Z1355,Z1355⟩,⟨Z2217,(R Z5846 u127 127),Z2217,Z2217⟩,⟨Z2879,Z7022,Z2879,Z2879⟩⟩,⟨⟨(R u80 Z813 80),Z4231,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u93 Z1498 93),(R (R Z5049 u12 12) u76 76),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2330 45),(R (R Z6132 u34 34) u98 98),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3092,Z7307,Z3092,Z3092⟩⟩,⟨⟨(R u84 Z1038 84),Z4536,(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨(R Z1813 u103 103),(R Z5423 u103 103),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2518 113),Z6524,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3460,(R (R Z7650 u34 34) u98 98),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3536,(R (R Z7741 u34 34) u98 98),(R u65 Z30 65)⟩,⟨Z1108,(R Z4587 u127 127),Z1108,Z1108⟩,⟨Z1861,(R Z5486 u103 103),Z1861,Z1861⟩,⟨(R u49 Z2579 49),Z6596,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R Z294 u72 72),Z3799,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u84 Z1234 84),(R (R Z4922 u12 12) u76 76),(R u84 Z1234 84),(R u84 Z1234 84)⟩,⟨Z2051,(R Z5701 u127 127),Z2051,Z2051⟩,⟨Z2779,Z6908,Z2779,Z2779⟩⟩,⟨⟨Z555,(R (R Z4116 u12 12) u76 76),Z555,Z555⟩,⟨Z1400,(R (R (R Z5004 u12 12) u76 76) u103 103),Z1400,Z1400⟩,⟨Z2244,Z5984,Z2244,Z2244⟩,⟨Z2975,Z7099,Z2975,Z2975⟩⟩,⟨⟨(R u84 Z923 84),(R Z4340 u103 103),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R u93 Z1534 93),(R Z5145 u60 60),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨Z2381,Z6228,Z2381,Z2381⟩,⟨(R Z3206 u128 128),Z7362,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩⟩,⟨⟨⟨(R Z87 u98 98),Z3591,Z7772,(R Z87 u98 98)⟩,⟨Z1143,(R Z4636 u103 103),Z1143,Z1143⟩,⟨Z1940,Z5522,Z1940,Z1940⟩,⟨Z2628,Z6736,Z2628,Z2628⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3878,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨(R u93 Z1299 93),(R (R Z4954 u12 12) u76 76),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u109 Z2122 109),(R Z5742 u127 127),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R Z2836 u103 103),Z6964,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨Z671,Z4154,Z671,Z671⟩,⟨(R u84 Z1448 84),(R (R (R Z5021 u12 12) u76 76) u103 103),(R u84 Z1448 84),(R u84 Z1448 84)⟩,⟨(R Z2291 u76 76),Z6046,(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨Z2996,(R (R Z7133 u34 34) u98 98),Z2996,Z2996⟩⟩,⟨⟨(R u84 Z971 84),Z4404,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R u93 Z1582 93),(R (R Z5191 u60 60) u127 127),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2435,Z6384,Z2435,Z2435⟩,⟨Z3318,(R (R Z7522 u34 34) u98 98),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3677,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1172,Z4704,Z1172,Z1172⟩,⟨(R Z1973 u98 98),(R (R Z5565 u103 103) u127 127),(R Z1973 u98 98),(R Z1973 u98 98)⟩,⟨Z2668,Z6831,Z2668,Z2668⟩⟩,⟨⟨(R (R u8 Z377 8) u16 16),(R (R Z4066 u12 12) u76 76),(R (R u8 Z377 8) u16 16),(R (R u8 Z377 8) u16 16)⟩,⟨Z1337,(R (R Z4970 u12 12) u76 76),Z1337,Z1337⟩,⟨Z2189,(R Z5810 u127 127),Z2189,Z2189⟩,⟨(R u64 Z2855 64),(R (R Z6994 u34 34) u98 98),(R u64 Z2855 64),(R u64 Z2855 64)⟩⟩,⟨⟨(R Z746 u16 16),Z4184,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1486 93),(R (R Z5037 u12 12) u76 76),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2317 109),Z6080,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3041,Z7224,Z3041,Z3041⟩⟩,⟨⟨(R u84 Z1026 84),Z4500,(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5291 u103 103) u127 127),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2506 113),Z6460,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3393,Z7608,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3733,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1199,(R (R Z4904 u12 12) u76 76),Z1199,Z1199⟩,⟨Z2033,(R (R Z5631 u103 103) u127 127),Z2033,Z2033⟩,⟨Z2752,Z6885,Z2752,Z2752⟩⟩,⟨⟨Z491,(R (R (R Z4092 u12 12) u76 76) u103 103),Z491,Z491⟩,⟨Z1360,(R (R Z4986 u12 12) u76 76),Z1360,Z1360⟩,⟨Z2224,Z5853,Z2224,Z2224⟩,⟨(R Z2888 u128 128),Z7056,(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨(R u80 (R Z826 u76 76) 80),(R Z4242 u60 60),(R u80 (R Z826 u76 76) 80),(R u80 (R Z826 u76 76) 80)⟩,⟨(R u29 Z1502 29),(R (R (R Z5053 u12 12) u76 76) u127 127),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2334 45),Z6140,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R Z3099 u128 128),Z7318,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨Z1042,(R Z4542 u60 60),Z1042,Z1042⟩,⟨Z1818,Z5429,Z1818,Z1818⟩,⟨(R u49 Z2523 49),(R (R Z6538 u34 34) u98 98),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3465,Z7663,Z3465,Z3465⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28546 ok28546)

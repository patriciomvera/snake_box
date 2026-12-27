import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1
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
private def s24333 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 11543085091) (lf 57349) (lf 57349)) (node (lf 1062952877763674276) (lf 16912449566) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 14295916691) (lf 137998105083916) (lf 14295916691) (lf 14295916691)) (node (lf 16175186152) (lf 1071986461069115472) (lf 16175186152) (lf 16175186152))) (node (node (lf 9740205152083657170948) (lf 16107044931) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 93694038668630720082395158) (lf 1080958476085887020) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 14564376776) (lf 16510050422) (lf 14564376776) (lf 14564376776)) (lf 8523849841)) (node (node (lf 47832447049751) (lf 131948912312344) (lf 47832447049751) (lf 47832447049751)) (node (lf 16980091053) (lf 9371909858729212428340) (lf 16980091053) (lf 16980091053)) (node (lf 1925315) (lf 6051171644292049518604) (lf 1925315) (lf 1925315)) (lf 3391803)) (node (node (lf 8412526040113556504708) (lf 1144030862041055260) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 57729796874249) (lf 1080980466318344270) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040960235) (lf 9076770944255903072278) (lf 16040960235) (lf 16040960235)) (lf 3187075))) (node (node (node (lf 1597587) (lf 954870335466537012) (lf 1597587) (lf 1597587)) (node (lf 855780147877691534) (lf 9297978760649094119464) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 134704738771155) (lf 16845537300) (lf 134704738771155) (lf 134704738771155)) (lf 139104664461493)) (node (node (lf 42334217805837) (lf 139646432673816) (lf 42334217805837) (lf 42334217805837)) (node (lf 9076653869361651925142) (lf 819750796135940142) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 2056403) (lf 138001997496390) (lf 2056403) (lf 2056403)) (lf 3260681)) (node (node (lf 48932092846101) (lf 245788) (lf 48932092846101) (lf 48932092846101)) (node (lf 12752224440) (lf 12214452278) (lf 12752224440) (lf 12752224440)) (node (lf 6778560549) (lf 747675608838094862) (lf 6778560549) (lf 6778560549)) (lf 3342663)) (node (node (lf 8486322024707295297670) (lf 963862685005709342) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1053954476615417994) (lf 9298122900026426048596) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 130307900154029) (lf 891802890871013412) (lf 130307900154029) (lf 130307900154029)) (lf 112163272884248))) (node (node (node (lf 11074117765) (lf 1080973874818842696) (lf 11074117765) (lf 11074117765)) (node (lf 8929043885775664726162) (lf 1144006672785342504) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 103367511432038939215151126) (lf 11007123492) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 140204310323383)) (node (node (lf 11745222795) (lf 1144008871808172056) (lf 11745222795) (lf 11745222795)) (node (lf 516139) (lf 116559910174766) (lf 516139) (lf 516139)) (node (lf 14832804045) (lf 78074452492296) (lf 14832804045) (lf 14832804045)) (lf 3490077)) (node (node (lf 34636696838159) (lf 810743593928343580) (lf 34636696838159) (lf 34636696838159)) (node (lf 98530627489893313900199942) (lf 7822338331533634011208) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7986798663) (lf 9002839851673342902292) (lf 7986798663) (lf 7986798663)) (lf 3359063)) (node (node (lf 128105521160359) (lf 98961281417246) (lf 128105521160359) (lf 128105521160359)) (node (lf 1062970472097464460) (lf 17046683744) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 9298240007367613317292) (lf 108863999754296) (lf 9298240007367613317292) (lf 9298240007367613317292)) (lf 112163272884252))) (node (node (node (lf 11208302727) (lf 1335374) (lf 11208302727) (lf 11208302727)) (node (lf 134702322573461) (lf 819749696624312364) (lf 134702322573461) (lf 134702322573461)) (node (lf 1777753) (lf 1269828) (lf 1777753) (lf 1777753)) (lf 8389566573)) (node (node (lf 46731190542357) (lf 13422362648) (lf 46731190542357) (lf 46731190542357)) (node (lf 1400987) (lf 918833285265195060) (lf 1400987) (lf 1400987)) (node (lf 6510338137) (lf 118756383326216) (lf 6510338137) (lf 6510338137)) (lf 3457325)) (node (node (lf 29139809902597) (lf 109956397858844) (lf 29139809902597) (lf 29139809902597)) (node (lf 57729259987013) (lf 13690847308) (lf 57729259987013) (lf 57729259987013)) (node (lf 13282128667113555558440) (lf 9002758787979561713686) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3440993)) (node (node (lf 11745452171) (lf 117653516173342) (lf 11745452171) (lf 11745452171)) (node (lf 62127843434573) (lf 1130522262853320712) (lf 62127843434573) (lf 62127843434573)) (node (lf 1144046262788341934) (lf 135255768875116) (lf 1144046262788341934) (lf 1144046262788341934)) (lf 1597470)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1135014320024813612) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1062952877763625100) (lf 94569274638376) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1744981) (lf 1130531059214909452) (lf 1744981) (lf 1744981)) (lf 16577896691)) (node (node (lf 13490004101) (lf 16912769148) (lf 13490004101) (lf 13490004101)) (node (lf 101717107957927) (lf 131952938975276) (lf 101717107957927) (lf 101717107957927)) (node (lf 1007699) (lf 1130531062167699512) (lf 1007699) (lf 1007699)) (lf 3195139)) (node (node (lf 100065692762246) (lf 16107044888) (lf 100065692762246) (lf 100065692762246)) (node (lf 8523341879) (lf 1144013269855109172) (lf 8523341879) (lf 8523341879)) (node (lf 1597603) (lf 6789140486433576091660) (lf 1597603) (lf 1597603)) (lf 3547567)) (node (node (lf 88859811120682653817520134) (lf 1144031961552699420) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 128106595147913) (lf 117654187327566) (lf 128106595147913) (lf 128106595147913)) (node (lf 16040943787) (lf 11006410788) (lf 16040943787) (lf 16040943787)) (lf 3416479))) (node (node (node (lf 1409359877) (lf 1144013272338382900) (lf 1409359877) (lf 1409359877)) (node (lf 1071961176664227982) (lf 7822338313941447966760) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1098999269854716114) (lf 1098963531162615828) (lf 1098999269854716114) (lf 1098999269854716114)) (lf 1135041812513980596)) (node (node (lf 11610988677) (lf 245784) (lf 11610988677) (lf 11610988677)) (node (lf 31339772813337) (lf 109962840309806) (lf 31339772813337) (lf 31339772813337)) (node (lf 9224371956932425629850) (lf 1071965573368102982) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3162383)) (node (node (lf 10330573028832560988180) (lf 92364211552284) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 680003) (lf 9298113876334496874550) (lf 680003) (lf 680003)) (node (lf 16443613413) (lf 891790796914212878) (lf 16443613413) (lf 16443613413)) (lf 3457357)) (node (node (lf 57727112241189) (lf 918828887084204062) (lf 57727112241189) (lf 57727112241189)) (node (lf 51132727140421) (lf 139652204838996) (lf 51132727140421) (lf 51132727140421)) (node (lf 139104396091597) (lf 8560181053094384680996) (lf 139104396091597) (lf 139104396091597)) (lf 1335320))) (node (node (node (lf 1006706695) (lf 112161125417036) (lf 1006706695) (lf 1006706695)) (node (lf 31339638464533) (lf 6641611587432091074604) (lf 31339638464533) (lf 31339638464533)) (node (lf 135804250415315) (lf 16845684774) (lf 135804250415315) (lf 135804250415315)) (lf 1144050111280234678)) (node (node (lf 1171597) (lf 1144009971319816216) (lf 1171597) (lf 1171597)) (node (lf 1564861) (lf 117659421818926) (lf 1564861) (lf 1564861)) (node (lf 1826911) (lf 7305577260705321746440) (lf 1826911) (lf 1826911)) (lf 3440927)) (node (node (lf 10551960982613777399830) (lf 95663954444316) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 127008023060679) (lf 963880277192065096) (lf 127008023060679) (lf 127008023060679)) (node (lf 16577798375) (lf 891794095449096212) (lf 16577798375) (lf 16577798375)) (lf 3178841)) (node (node (lf 128104447385737) (lf 918834384642424862) (lf 128104447385737) (lf 128104447385737)) (node (lf 44535523139599) (lf 139654889193596) (lf 44535523139599) (lf 44535523139599)) (node (lf 69826438324303) (lf 13288128580) (lf 69826438324303) (lf 69826438324303)) (lf 1335324))) (node (node (node (lf 13355835527) (lf 139651063988302) (lf 13355835527) (lf 13355835527)) (node (lf 134702591025317) (lf 7822338316140471222316) (lf 134702591025317) (lf 134702591025317)) (node (lf 53332287348761) (lf 1269840) (lf 53332287348761) (lf 53332287348761)) (lf 1139548161054703804)) (node (node (lf 98966046916740) (lf 1080976068271767576) (lf 98966046916740) (lf 98966046916740)) (node (lf 1548349) (lf 112162266251316) (lf 1548349) (lf 1548349)) (node (lf 843877) (lf 8707691939896383438856) (lf 843877) (lf 843877)) (lf 3326259)) (node (node (lf 99517413531813) (lf 112156629106716) (lf 99517413531813) (lf 99517413531813)) (node (lf 44535120453641) (lf 116561923440716) (lf 44535120453641) (lf 44535120453641)) (node (lf 132506789404841) (lf 127553416003606) (lf 132506789404841) (lf 132506789404841)) (lf 3342691)) (node (node (lf 24741897609229) (lf 139646433083422) (lf 24741897609229) (lf 24741897609229)) (node (lf 62128917192781) (lf 1130537656016338952) (lf 62128917192781) (lf 62128917192781)) (node (lf 62129856946257) (lf 972886377069330500) (lf 62129856946257) (lf 62129856946257)) (lf 900812295390167080)))) (node (node (node (node (lf 1335429) (lf 819750800632234030) (lf 1335429) (lf 1335429)) (node (lf 11142328850567594852390) (lf 783718700582027304) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 48933972254741) (lf 10403037198) (lf 48933972254741) (lf 48933972254741)) (lf 9224480056519836713138)) (node (node (lf 1006739467) (lf 17046683715) (lf 1006739467) (lf 1006739467)) (node (lf 101717107859607) (lf 7527082325669036064814) (lf 101717107859607) (lf 101717107859607)) (node (lf 1810635) (lf 16844980292) (lf 1810635) (lf 1810635)) (lf 3318163)) (node (node (lf 963870385950048390) (lf 94560953024540) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1564855) (lf 9372080995515052818484) (lf 1564855) (lf 1564855)) (node (lf 7852597349) (lf 8707691942095406694412) (lf 7852597349) (lf 7852597349)) (lf 3260741)) (node (node (lf 127005338443943) (lf 139646433230876) (lf 127005338443943) (lf 127005338443943)) (node (lf 127556839325832) (lf 1144031961552699470) (lf 127556839325832) (lf 127556839325832)) (node (lf 68727060930605) (lf 127554355527716) (lf 68727060930605) (lf 68727060930605)) (lf 3383707))) (node (node (node (lf 2483134469) (lf 1080971125167358006) (lf 2483134469) (lf 2483134469)) (node (lf 7717953587) (lf 11274928168) (lf 7717953587) (lf 7717953587)) (node (lf 1098999269854716052) (lf 137998776172566) (lf 1098999269854716052) (lf 1098999269854716052)) (lf 2023543)) (node (node (lf 918828891447050372) (lf 918826688060915736) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 12416639145) (lf 112161863598126) (lf 12416639145) (lf 12416639145)) (node (lf 8389402717) (lf 138004279394384) (lf 8389402717) (lf 8389402717)) (lf 3277079)) (node (node (lf 237595) (lf 1134999473395925020) (lf 237595) (lf 237595)) (node (lf 46734143692805) (lf 9371909859828724056118) (lf 46734143692805) (lf 46734143692805)) (node (lf 1892455) (lf 90169885884436) (lf 1892455) (lf 1892455)) (lf 3178833)) (node (node (lf 31338833158153) (lf 94564442800158) (lf 31338833158153) (lf 31338833158153)) (node (lf 59928551661581) (lf 9298239994716249522262) (lf 59928551661581) (lf 59928551661581)) (node (lf 139104127590573) (lf 11140726822) (lf 139104127590573) (lf 139104127590573)) (lf 139648916504600))) (node (node (node (lf 1543626759) (lf 13690830915) (lf 1543626759) (lf 1543626759)) (node (lf 64324987297813) (lf 8855220876281263800364) (lf 64324987297813) (lf 64324987297813)) (node (lf 135804250415255) (lf 137999850012710) (lf 135804250415255) (lf 135804250415255)) (lf 2056315)) (node (node (lf 1204243) (lf 100060793061400) (lf 1204243) (lf 1204243)) (node (lf 2056381) (lf 131953073193006) (lf 2056381) (lf 2056381)) (node (lf 6510338079) (lf 90169080578056) (lf 6510338079) (lf 6510338079)) (lf 3195173)) (node (node (lf 319523) (lf 98961281417244) (lf 319523) (lf 319523)) (node (lf 1035945575462789314) (lf 117661166649416) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 16040911047) (lf 738672806824542230) (lf 16040911047) (lf 16040911047)) (lf 3391835)) (node (node (lf 1044928033423917192) (lf 100062001020958) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 43435743043599) (lf 1130485978969063432) (lf 43435743043599) (lf 43435743043599)) (node (lf 140203907735783) (lf 13288210502) (lf 140203907735783) (lf 140203907735783)) (lf 107214597963806))) (node (node (node (lf 7305658333200028598407) (lf 1144030862041055299) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 6936804533563976614036) (lf 9298077842039919706156) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 48933972287513) (lf 15570526312) (lf 48933972287513) (lf 48933972287513)) (lf 2089087)) (node (node (lf 116560313360516) (lf 639000) (lf 116560313360516) (lf 116560313360516)) (node (lf 4094009373) (lf 12080234548) (lf 4094009373) (lf 4094009373)) (node (lf 1990885) (lf 1044909887320522760) (lf 1990885) (lf 1990885)) (lf 3473717)) (node (node (lf 99517413499013) (lf 117653516173340) (lf 99517413499013) (lf 99517413499013)) (node (lf 48933703852101) (lf 1135019264605683788) (lf 48933703852101) (lf 48933703852101)) (node (lf 132506789159081) (lf 972859988790247446) (lf 132506789159081) (lf 132506789159081)) (lf 3309929)) (node (node (lf 11068532857727317475340) (lf 1135023662652096542) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 12396716473473078771784) (lf 698140415009931276) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 7584194665) (lf 1044953867785797700) (lf 7584194665) (lf 7584194665)) (lf 13087604776)))) (node (node (node (node (lf 1597575) (lf 13087653934) (lf 1597575) (lf 1597575)) (node (lf 131403384971431) (lf 98967321215016) (lf 131403384971431) (lf 131403384971431)) (node (lf 102762974726248130400632852) (lf 1130533258372415502) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 139104664576213)) (node (node (lf 13624254603) (lf 117653515763736) (lf 13624254603) (lf 13624254603)) (node (lf 135802505322663) (lf 98967723868206) (lf 135802505322663) (lf 135802505322663)) (node (lf 1827019) (lf 138004547862596) (lf 1827019) (lf 1827019)) (lf 3482023)) (node (node (lf 48929945346057) (lf 112155286552604) (lf 48929945346057) (lf 48929945346057)) (node (lf 17114325175) (lf 112162400469046) (lf 17114325175) (lf 17114325175)) (node (lf 7315693637) (lf 675618014800035854) (lf 7315693637) (lf 7315693637)) (lf 3211591)) (node (node (lf 6715398561535624495238) (lf 783718697226534942) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 5302231115) (lf 16912449614) (lf 5302231115) (lf 5302231115)) (node (lf 132507057873101) (lf 135250937036836) (lf 132507057873101) (lf 132507057873101)) (lf 107213926793240))) (node (node (node (lf 9463472261) (lf 1135007169977540662) (lf 9463472261) (lf 9463472261)) (node (lf 16308936883) (lf 9298122875837170237480) (lf 16308936883) (lf 16308936883)) (node (lf 65426915254295) (lf 972859991139221526) (lf 65426915254295) (lf 65426915254295)) (lf 140204310421719)) (node (node (lf 25840603750407) (lf 963864884028997656) (lf 25840603750407) (lf 25840603750407)) (node (lf 499763) (lf 11677581358) (lf 499763) (lf 499763)) (node (lf 6241820701) (lf 1108013062084804712) (lf 6241820701) (lf 6241820701)) (lf 3375389)) (node (node (lf 10478020865789331144716) (lf 963864884028997660) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 97926681115941660810297348) (lf 138550679928886) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7047274535) (lf 6789149498030877360148) (lf 7047274535) (lf 7047274535)) (lf 3375445)) (node (node (lf 101716168335525) (lf 963865983540641822) (lf 101716168335525) (lf 101716168335525)) (node (lf 130305886871693) (lf 16107044960) (lf 130305886871693) (lf 130305886871693)) (node (lf 9298240007368016167084) (lf 8707691956389057855526) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 94568939094044))) (node (node (node (lf 4764917767) (lf 117660831105102) (lf 4764917767) (lf 4764917767)) (node (lf 93091568025198314593222676) (lf 810742497369554988) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 9076798002144061571222) (lf 1071947981182058534) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 2089211)) (node (node (lf 7748434236364146507923) (lf 918844280247222296) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 2056383) (lf 819754094670823476) (lf 2056383) (lf 2056383)) (node (lf 6375989279) (lf 747672310303211528) (lf 6375989279) (lf 6375989279)) (lf 3227943)) (node (node (lf 1400995) (lf 1144013269854748700) (lf 1400995) (lf 1400995)) (node (lf 1035945575395639430) (lf 139651399532616) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15503777959) (lf 6789149499130388987926) (lf 15503777959) (lf 15503777959)) (lf 3539291)) (node (node (lf 3154485291) (lf 112155421147166) (lf 3154485291) (lf 3154485291)) (node (lf 100949364644900102929465358) (lf 85221278515208) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 140203773452463) (lf 15838576720) (lf 140203773452463) (lf 140203773452463)) (lf 117660831105054))) (node (node (node (lf 9740205143286557491204) (lf 1144031966183538774) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1499191) (lf 963864884700430380) (lf 1499191) (lf 1499191)) (node (lf 12691792317210438467608) (lf 15973179502) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 1148555360443678910)) (node (node (lf 30238650343447) (lf 117654187327512) (lf 30238650343447) (lf 30238650343447)) (node (lf 1548461) (lf 9371900851529957670964) (lf 1548461) (lf 1548461)) (node (lf 1990887) (lf 972852292208951304) (lf 1990887) (lf 1990887)) (lf 3424567)) (node (node (lf 6641602578041397330052) (lf 116554675683356) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 48933166948361) (lf 138552156323916) (lf 48933166948361) (lf 48933166948361)) (node (lf 1080992019110232232) (lf 1062931982679932950) (lf 1080992019110232232) (lf 1080992019110232232)) (lf 3309941)) (node (node (lf 130303739125925) (lf 1144031961552699422) (lf 130303739125925) (lf 130303739125925)) (node (lf 7718215763) (lf 10403020812) (lf 7718215763) (lf 7718215763)) (node (lf 132507124990184) (lf 8781623065464292442182) (lf 132507124990184) (lf 132507124990184)) (lf 918828892922937388))))) (node (node (node (node (node (lf 90119) (lf 11544059948) (lf 90119) (lf 90119)) (node (lf 1062944631225090188) (lf 17046683678) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 16309215443) (lf 891797947766325260) (lf 16309215443) (lf 16309215443)) (lf 16175169768)) (node (node (lf 11342520455) (lf 16107724912) (lf 11342520455) (lf 11342520455)) (node (lf 93696104730989123407855638) (lf 11543511084) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14564360392) (lf 16846340214) (lf 14564360392) (lf 14564360392)) (lf 8523849825)) (node (node (lf 84023517546404981246148614) (lf 786456) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1564735) (lf 1080962874132398132) (lf 1564735) (lf 1564735)) (node (lf 1925283) (lf 6051198665889813790732) (lf 1925283) (lf 1925283)) (lf 3473723)) (node (node (lf 1368103) (lf 1080981565829988380) (lf 1368103) (lf 1368103)) (node (lf 57730333745161) (lf 14227767374) (lf 57730333745161) (lf 57730333745161)) (node (lf 15906726091) (lf 91270471270436) (lf 15906726091) (lf 15906726091)) (lf 3219847))) (node (node (node (lf 7158066364012550996100) (lf 12080930868) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1071961176664260774) (lf 7527172394363048755240) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 119311307530389) (lf 85222083821588) (lf 119311307530389) (lf 119311307530389)) (lf 139104664330421)) (node (node (lf 9887797121270128132100) (lf 5234737176) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 9076653868811560468630) (lf 100067235512366) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1728667) (lf 972886381565771846) (lf 1728667) (lf 1728667)) (lf 3293449)) (node (node (lf 48932092846089) (lf 138546786844700) (lf 48932092846089) (lf 48932092846089)) (node (lf 565315) (lf 1144014369366589494) (lf 565315) (lf 565315)) (node (lf 15906709733) (lf 8781397854696597929998) (lf 15906709733) (lf 15906709733)) (lf 3375437)) (node (node (lf 1384489) (lf 92365419511838) (lf 1384489) (lf 1384489)) (node (lf 1679437) (lf 14227865684) (lf 1679437) (lf 1679437)) (node (lf 139104396091621) (lf 972867685371641892) (lf 139104396091621) (lf 139104396091621)) (lf 13086867480))) (node (node (node (lf 11074183301) (lf 13423108168) (lf 11074183301) (lf 11074183301)) (node (lf 1482805) (lf 131952670539816) (lf 1482805) (lf 1482805)) (node (lf 103367511432038939215052822) (lf 16845668388) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 140204310192311)) (node (node (lf 11745222791) (lf 819750793317302296) (lf 11745222791) (lf 11745222791)) (node (lf 1007679) (lf 9371900848231422787630) (lf 1007679) (lf 1007679)) (node (lf 16980353237) (lf 639585919246123016) (lf 16980353237) (lf 16980353237)) (lf 3522845)) (node (node (lf 52228882882575) (lf 819750793317302300) (lf 52228882882575) (lf 52228882882575)) (node (lf 98531217785703672605851654) (lf 918844281589432392) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7986798631) (lf 9076626827968315326484) (lf 7986798631) (lf 7986798631)) (lf 3408215)) (node (node (lf 128104447402121) (lf 98962489376798) (lf 128104447402121) (lf 128104447402121)) (node (lf 1062970472097464460) (lf 1144052852273938528) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 1957999) (lf 12348686392) (lf 1957999) (lf 1957999)) (lf 13086867484))) (node (node (node (lf 13355786375) (lf 639043) (lf 13355786375) (lf 13355786375)) (node (lf 103916265447589) (lf 100067101294636) (lf 103916265447589) (lf 103916265447589)) (node (lf 53332287348821) (lf 2056260) (lf 53332287348821) (lf 53332287348821)) (lf 8389566525)) (node (node (lf 46732801155093) (lf 112155421147160) (lf 46732801155093) (lf 46732801155093)) (node (lf 2056363) (lf 7822338320538517733428) (lf 2056363) (lf 2056363)) (node (lf 6510321745) (lf 127552476479496) (lf 6510321745) (lf 6510321745)) (lf 3457327)) (node (node (lf 88255274378863047984037892) (lf 109957605818396) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 40136939708425) (lf 7896161338824648720460) (lf 40136939708425) (lf 40136939708425)) (node (lf 13282160193960348811304) (lf 101165136543766) (lf 13282160193960348811304) (lf 13282160193960348811304)) (lf 3473761)) (node (node (lf 15772016811) (lf 6443089950) (lf 15772016811) (lf 15772016811)) (node (lf 53331750412361) (lf 1130531058946473992) (lf 53331750412361) (lf 53331750412361)) (node (lf 1144045712696983726) (lf 1062950674377506872) (lf 1144045712696983726) (lf 1144045712696983726)) (lf 138546787147806)))) (node (node (node (node (lf 1106053) (lf 1144008871808360492) (lf 1106053) (lf 1106053)) (node (lf 1433647) (lf 6715398561528040243240) (lf 1433647) (lf 1433647)) (node (lf 48933972369477) (lf 1130533258238197772) (lf 48933972369477) (lf 48933972369477)) (lf 16443662515)) (node (node (lf 110512261111941) (lf 16912449603) (lf 110512261111941) (lf 110512261111941)) (node (lf 135802102669491) (lf 138550008840236) (lf 135802102669491) (lf 135802102669491)) (node (lf 104576584825608356753915930) (lf 108862053597252) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3219847)) (node (node (lf 117657878806662) (lf 16912449560) (lf 117657878806662) (lf 117657878806662)) (node (lf 4228243487) (lf 131953475846196) (lf 4228243487) (lf 4228243487)) (node (lf 8929278100447367282850) (lf 738667309266403340) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3178821)) (node (node (lf 88859811120685952352403462) (lf 131948912312348) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 128107668906121) (lf 1080981565829988430) (lf 128107668906121) (lf 128107668906121)) (node (lf 9224444023324234301610) (lf 108862657576996) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3506557))) (node (node (node (lf 2483101701) (lf 900819991971561526) (lf 2483101701) (lf 2483101701)) (node (lf 8781505959233624260750) (lf 918826689403387944) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 990910679573217428) (lf 1130537656821645332) (lf 990910679573217428) (lf 990910679573217428)) (lf 1135041812513849524)) (node (node (lf 13758472325) (lf 139646432690200) (lf 13758472325) (lf 13758472325)) (node (lf 31339772715033) (lf 7896125293534955274286) (lf 31339772715033) (lf 31339772715033)) (node (lf 1810525) (lf 1107994370387132486) (lf 1810525) (lf 1810525)) (lf 3211535)) (node (node (lf 10330573028832560988168) (lf 92365419511836) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 1630403) (lf 963870382258569270) (lf 1630403) (lf 1630403)) (node (lf 15906676901) (lf 7969885230639977381902) (lf 15906676901) (lf 15906676901)) (lf 3539277)) (node (node (lf 31338833174537) (lf 94563234840606) (lf 31338833174537) (lf 31338833174537)) (node (lf 59928820162629) (lf 1080981565830070358) (lf 59928820162629) (lf 59928820162629)) (node (lf 139104396091565) (lf 8781623046772594769956) (lf 139104396091565) (lf 139104396091565)) (lf 548888))) (node (node (node (lf 1543577607) (lf 112163272900684) (lf 1543577607) (lf 1543577607)) (node (lf 64325255864357) (lf 6715398563727063498796) (lf 64325255864357) (lf 64325255864357)) (node (lf 122610110881991) (lf 137999849914406) (lf 122610110881991) (lf 122610110881991)) (lf 1112522164304265398)) (node (node (lf 1171593) (lf 963869282075574296) (lf 1171593) (lf 1171593)) (node (lf 1548467) (lf 9371909855430677545006) (lf 1548467) (lf 1548467)) (node (lf 6510338135) (lf 666607517010395144) (lf 6510338135) (lf 6510338135)) (lf 3473695)) (node (node (lf 10551960982613777399822) (lf 1080959575597105180) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 118210990497927) (lf 1080973869248528456) (lf 118210990497927) (lf 118210990497927)) (node (lf 15638257863) (lf 972858889278717972) (lf 15638257863) (lf 15638257863)) (lf 3211609)) (node (node (lf 128105521160329) (lf 100060793061406) (lf 128105521160329) (lf 128105521160329)) (node (lf 61028331806791) (lf 137998641618964) (lf 61028331806791) (lf 61028331806791)) (node (lf 69826438094895) (lf 655428) (lf 69826438094895) (lf 69826438094895)) (lf 548892))) (node (node (node (lf 11208417415) (lf 14227767363) (lf 11208417415) (lf 11208417415)) (node (lf 134702591025301) (lf 7896125292435443646508) (lf 134702591025301) (lf 134702591025301)) (node (lf 48934106505241) (lf 2056272) (lf 48934106505241) (lf 48934106505241)) (lf 1139548161054572732)) (node (node (lf 116558232961156) (lf 13690830872) (lf 116558232961156) (lf 116558232961156)) (node (lf 4094074925) (lf 954862082686828596) (lf 4094074925) (lf 4094074925)) (node (lf 106994141370981130044981282) (lf 891787497708224520) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3375413)) (node (node (lf 95119098552453) (lf 13690830876) (lf 95119098552453) (lf 95119098552453)) (node (lf 57730333745223) (lf 117661435084876) (lf 57730333745223) (lf 57730333745223)) (node (lf 132506789388489) (lf 134150485868566) (lf 132506789388489) (lf 132506789388489)) (lf 3178857)) (node (node (lf 59926403915789) (lf 116554675683358) (lf 59926403915789) (lf 59926403915789)) (node (lf 62128917192777) (lf 1130538755527983112) (lf 62128917192777) (lf 62128917192777)) (node (lf 7584211049) (lf 1044943972181000260) (lf 7584211049) (lf 7584211049)) (lf 918841537642201128)))) (node (node (node (node (lf 1597573) (lf 918829992434565166) (lf 1597573) (lf 1597573)) (node (lf 11142328850567594852366) (lf 8855220874082240544808) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 64327135043605) (lf 16845488142) (lf 64327135043605) (lf 64327135043605)) (lf 2007157)) (node (node (lf 2885804043) (lf 17047249022) (lf 2885804043) (lf 2885804043)) (node (lf 135802102669479) (lf 810743595673223214) (lf 135802102669479) (lf 135802102669479)) (node (lf 2056413) (lf 118757658394692) (lf 2056413) (lf 2056413)) (lf 3326211)) (node (node (lf 13745439023113) (lf 95660598870044) (lf 13745439023113) (lf 13745439023113)) (node (lf 1564847) (lf 109963377180726) (lf 1564847) (lf 1564847)) (node (lf 7047258181) (lf 972854491232206860) (lf 7047258181) (lf 7047258181)) (lf 3293509)) (node (node (lf 100617059360903) (lf 16107044892) (lf 100617059360903) (lf 100617059360903)) (node (lf 1044953874296258696) (lf 786510) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 62129722466349) (lf 129753378816036) (lf 62129722466349) (lf 62129722466349)) (lf 3506559))) (node (node (node (lf 4630618117) (lf 12215148598) (lf 4630618117) (lf 4630618117)) (node (lf 92487031301390908245950482) (lf 116559507521576) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1761367) (lf 891797948437413910) (lf 1761367) (lf 1761367)) (lf 69826975260759)) (node (node (lf 1171471) (lf 963862685005709336) (lf 1171471) (lf 1171471)) (node (lf 12416622761) (lf 963865983540903982) (lf 12416622761) (lf 12416622761)) (node (lf 6510321693) (lf 1130531064315183192) (lf 6510321693) (lf 6510321693)) (lf 3375385)) (node (node (lf 253979) (lf 783720896249823260) (lf 253979) (lf 253979)) (node (lf 97926681115943860034904130) (lf 12214599734) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 7449944167) (lf 6789140490831622602772) (lf 7449944167) (lf 7449944167)) (lf 3211601)) (node (node (lf 57728185999397) (lf 11543085086) (lf 57728185999397) (lf 57728185999397)) (node (lf 100344827939109294114947140) (lf 138552827412566) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 130307497500845) (lf 118758396592166) (lf 130307497500845) (lf 130307497500845)) (lf 13086474268))) (node (node (node (lf 2617368583) (lf 13691805772) (lf 2617368583) (lf 2617368583)) (node (lf 93089501971846011145191444) (lf 95669054717996) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 135804116066455) (lf 1130522264866586662) (lf 135804116066455) (lf 135804116066455)) (lf 1024123)) (node (node (lf 1543675923) (lf 100062001020952) (lf 1543675923) (lf 1543675923)) (node (lf 1564851) (lf 138550143057966) (lf 1564851) (lf 1564851)) (node (lf 6376054863) (lf 8707601867903835865096) (lf 6376054863) (lf 6376054863)) (lf 3309861)) (node (node (lf 417827) (lf 98962489376796) (lf 417827) (lf 417827)) (node (lf 963880284776317062) (lf 13422559304) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 16040911015) (lf 7305649325995941199894) (lf 16040911015) (lf 16040911015)) (lf 3440987)) (node (node (lf 1044936279962468488) (lf 12214255646) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 61028197523471) (lf 1130494775062216712) (lf 61028197523471) (lf 61028197523471)) (node (lf 132507192058031) (lf 118760544075846) (lf 132507192058031) (lf 132507192058031)) (lf 112163272884254))) (node (node (node (lf 1122313) (lf 14362001475) (lf 1122313) (lf 1122313)) (node (lf 9002857885867424759972) (lf 94564443078700) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 53332287234073) (lf 16846225512) (lf 53332287234073) (lf 53332287234073)) (lf 8523800687)) (node (node (lf 1237015) (lf 139646433083416) (lf 1237015) (lf 1237015)) (node (lf 8389107757) (lf 1135006070466002996) (lf 8389107757) (lf 8389107757)) (node (lf 1876163) (lf 891787498379329544) (lf 1876163) (lf 1876163)) (lf 3506485)) (node (node (lf 125906229502117) (lf 6443089948) (lf 125906229502117) (lf 125906229502117)) (node (lf 57729796874309) (lf 1144026463994642508) (lf 57729796874309) (lf 57729796874309)) (node (lf 1080992019110461640) (lf 891795194960723990) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3342697)) (node (node (lf 11068532865973856059404) (lf 117654187327518) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 12396716473473078755400) (lf 738675560435449868) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 62129722695761) (lf 1044943972181082182) (lf 62129722695761) (lf 62129722695761)) (lf 810742501865848876)))) (node (node (node (node (lf 1335435) (lf 1135002771931029550) (lf 1335435) (lf 1335435)) (node (lf 131403384971407) (lf 7896026211044618059816) (lf 131403384971407) (lf 131403384971407)) (node (lf 102762974708232082422267924) (lf 675621316220600340) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 139104664576181)) (node (node (lf 11476787339) (lf 6442680344) (lf 11476787339) (lf 11476787339)) (node (lf 135801968320663) (lf 819750794927980590) (lf 135801968320663) (lf 135801968320663)) (node (lf 2056415) (lf 138004682096708) (lf 2056415) (lf 2056415)) (lf 3514795)) (node (node (lf 48932092846103) (lf 5234737180) (lf 48932092846103) (lf 48932092846103)) (node (lf 17114325167) (lf 963870381587415094) (lf 17114325167) (lf 17114325167)) (node (lf 7315693605) (lf 90169483231246) (lf 7315693605) (lf 7315693605)) (lf 3227975)) (node (node (lf 8486322024707362447522) (lf 900812289282998302) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 15772262603) (lf 17046683726) (lf 15772262603) (lf 15772262603)) (node (lf 132507057873069) (lf 8707691955289546227748) (lf 132507057873069) (lf 132507057873069)) (lf 95668450738200))) (node (node (node (lf 10000343173) (lf 1144014371850010678) (lf 10000343173) (lf 10000343173)) (node (lf 12282388627) (lf 1080956277062631464) (lf 12282388627) (lf 12282388627)) (node (lf 65426780905495) (lf 1044920335768289302) (lf 65426780905495) (lf 65426780905495)) (lf 140204310421687)) (node (node (lf 43433863667727) (lf 94564442800152) (lf 43433863667727) (lf 43433863667727)) (node (lf 499755) (lf 1135002771931119662) (lf 499755) (lf 499755)) (node (lf 8389369933) (lf 1130534364192292972) (lf 8389369933) (lf 8389369933)) (lf 3391773)) (node (node (lf 10478164980977407000588) (lf 94564442800156) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 97926681115943859833552900) (lf 139650191573046) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7986864231) (lf 101165002326036) (lf 7986864231) (lf 7986864231)) (lf 3391829)) (node (node (lf 92919941079177) (lf 95663954444318) (lf 92919941079177) (lf 92919941079177)) (node (lf 129757137707210) (lf 1135039055815114848) (lf 129757137707210) (lf 129757137707210)) (node (lf 8855504637150434525356) (lf 91264834371622) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 107213926793244))) (node (node (node (lf 4765048839) (lf 131948912164899) (lf 4765048839) (lf 4765048839)) (node (lf 101716973740197) (lf 8855247897879028072492) (lf 101716973740197) (lf 101716973740197)) (node (lf 9076770979996205891734) (lf 1130537658029604902) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 2056435)) (node (node (lf 1220629) (lf 109956397858840) (lf 1220629) (lf 1220629)) (node (lf 1466539) (lf 100067638165556) (lf 1466539) (lf 1466539)) (node (lf 8523603999) (lf 8707610875103090622472) (lf 8523603999) (lf 8523603999)) (lf 3309863)) (node (node (lf 1466531) (lf 100062001020956) (lf 1466531) (lf 1466531)) (node (lf 1646665) (lf 963882476215320652) (lf 1646665) (lf 1646665)) (node (lf 1908841) (lf 747680006884605974) (lf 1908841) (lf 1908841)) (lf 3318163)) (node (node (lf 11745468587) (lf 963882476215304222) (lf 11745468587) (lf 11745468587)) (node (lf 100949364644899552838074382) (lf 137997836648456) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1144046262788374758) (lf 15972810832) (lf 1144046262788374758) (lf 1144046262788374758)) (lf 131954482479134))) (node (node (node (lf 9740205152082650513412) (lf 1335392) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 31339772698647) (lf 8855401020266358947884) (lf 31339772698647) (lf 31339772698647)) (node (lf 12691792317210304249880) (lf 16846274670) (lf 12691792317210304249880) (lf 12691792317210304249880)) (lf 1148555360443547838)) (node (node (lf 47830836387863) (lf 1080981565829988376) (lf 47830836387863) (lf 47830836387863)) (node (lf 2072765) (lf 963869282746941492) (lf 2072765) (lf 2072765)) (node (lf 1892547) (lf 1044909887320621064) (lf 1892547) (lf 1892547)) (lf 3473719)) (node (node (lf 8412526040113757855906) (lf 1080980466318344220) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 57729259970569) (lf 139651667968076) (lf 57729259970569) (lf 57729259970569)) (node (lf 1080992018976014504) (lf 8707836062781040951318) (lf 1080992018976014504) (lf 1080992018976014504)) (lf 3211639)) (node (node (lf 130303739125901) (lf 131948912312350) (lf 130303739125901) (lf 130303739125901)) (node (lf 102158438002440724053245970) (lf 16845471756) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 132507124990184) (lf 1044953867785797712) (lf 132507124990184) (lf 132507124990184)) (lf 918841537910636588))))) (node (node (node (node (node (lf 548871) (lf 11543273516) (lf 548871) (lf 548871)) (node (lf 1062952877763674252) (lf 7527046293573482151976) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 14430134419) (lf 137998105182220) (lf 14430134419) (lf 14430134419)) (lf 7986913395)) (node (node (lf 13490004103) (lf 1135039060579942512) (lf 13490004103) (lf 13490004103)) (node (lf 93696104703966975552176150) (lf 1135001672419639340) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 761939) (lf 138001057873976) (lf 761939) (lf 761939)) (lf 8523751521)) (node (node (lf 118209782145171) (lf 138546787385368) (lf 118209782145171) (lf 118209782145171)) (node (lf 4228309039) (lf 12080382004) (lf 4228309039) (lf 4228309039)) (node (lf 1990851) (lf 6051207673089068548108) (lf 1990851) (lf 1990851)) (lf 3506491)) (node (node (lf 30239724216359) (lf 14362001436) (lf 30239724216359) (lf 30239724216359)) (node (lf 128107668906183) (lf 1135023662652096590) (lf 128107668906183) (lf 128107668906183)) (node (lf 15906726059) (lf 8707610890496253411364) (lf 15906726059) (lf 15906726059)) (lf 3375485))) (node (node (node (lf 1089541) (lf 12080144436) (lf 1089541) (lf 1089541)) (node (lf 1071952929991475342) (lf 900812289685913640) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 134705007239381) (lf 137998641954836) (lf 134705007239381) (lf 134705007239381)) (lf 134705544077493)) (node (node (lf 11610988683) (lf 117653515780120) (lf 11610988683) (lf 11610988683)) (node (lf 1515577) (lf 9371765740242601426990) (lf 1515577) (lf 1515577)) (node (lf 2056395) (lf 1044943975603830854) (lf 2056395) (lf 2056395)) (lf 3326217)) (node (node (lf 10330428896601853558792) (lf 783718697226534940) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 581699) (lf 954863183003811894) (lf 581699) (lf 581699)) (node (lf 16443580645) (lf 101164599672846) (lf 16443580645) (lf 16443580645)) (lf 3391821)) (node (node (lf 31338833174565) (lf 11274616862) (lf 31338833174565) (lf 31338833174565)) (node (lf 44535388921925) (lf 131955623329876) (lf 44535388921925) (lf 44535388921925)) (node (lf 132507057823949) (lf 1044925280483311652) (lf 132507057823949) (lf 132507057823949)) (lf 116559171977240))) (node (node (node (lf 738671712145571973) (lf 13422362691) (lf 738671712145571973) (lf 738671712145571973)) (node (lf 29140480991253) (lf 138549740404776) (lf 29140480991253) (lf 29140480991253)) (node (lf 103367511432038389123694614) (lf 90170355908644) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 135805189939383)) (node (node (lf 95667109314694) (lf 95662746484760) (lf 95667109314694) (lf 95667109314694)) (node (lf 417835) (lf 963865984212058158) (lf 417835) (lf 417835)) (node (lf 16980353229) (lf 81372987424776) (lf 16980353229) (lf 16980353229)) (lf 3359007)) (node (node (lf 10551816850382935736334) (lf 95662746484764) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 98531217821732469624815622) (lf 8855355999663247949896) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 6912794663) (lf 891794094777991188) (lf 6912794663) (lf 6912794663)) (lf 3424599)) (node (node (lf 101716168319113) (lf 1080962874132037662) (lf 101716168319113) (lf 101716168319113)) (node (lf 129757137707148) (lf 138554572243056) (lf 129757137707148) (lf 129757137707148)) (node (lf 69826572574799) (lf 127555697705016) (lf 69826572574799) (lf 69826572574799)) (lf 116561319460892))) (node (node (node (lf 10134610055) (lf 1597518) (lf 10134610055) (lf 10134610055)) (node (lf 103916265447573) (lf 9297978762848117375020) (lf 103916265447573) (lf 103916265447573)) (node (lf 48934106603545) (lf 13288824902) (lf 48934106603545) (lf 48934106603545)) (lf 114852565098911132447113276)) (node (node (lf 46732801187861) (lf 954875276826345496) (lf 46732801187861) (lf 46732801187861)) (node (lf 2056347) (lf 7896125296833490157620) (lf 2056347) (lf 2056347)) (node (lf 6510288977) (lf 129751499767816) (lf 6510288977) (lf 6510288977)) (lf 3506479)) (node (node (lf 88255274414891845003001860) (lf 13422362652) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 48933703852103) (lf 954875277631717452) (lf 48933703852103) (lf 48933703852103)) (node (lf 13282160193960214593576) (lf 10066984982) (lf 13282160193960214593576) (lf 13282160193960214593576)) (lf 3514795)) (node (node (lf 8633859947400709554314) (lf 131948912164894) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 62128917192783) (lf 1130533257969762312) (lf 62128917192783) (lf 62128917192783)) (node (lf 1974385) (lf 1062950674377605176) (lf 1974385) (lf 1974385)) (lf 774711505823563816)))) (node (node (node (node (lf 1138821) (lf 810743601377476654) (lf 1138821) (lf 1138821)) (node (lf 61026049777679) (lf 7379481348182792060968) (lf 61026049777679) (lf 61026049777679)) (node (lf 46734814781461) (lf 1107970729880502284) (lf 46734814781461) (lf 46734814781461)) (lf 16577880275)) (node (node (lf 13490266249) (lf 16913031292) (lf 13490266249) (lf 13490266249)) (node (lf 105015777091751) (lf 139649520484396) (lf 105015777091751) (lf 105015777091751)) (node (lf 1827037) (lf 138001997414468) (lf 1827037) (lf 1827037)) (lf 3285391)) (node (node (lf 117659959222418) (lf 17046683672) (lf 117659959222418) (lf 117659959222418)) (node (lf 8523341871) (lf 138550545711156) (lf 8523341871) (lf 8523341871)) (node (lf 1876069) (lf 7969732107153134878732) (lf 1876069) (lf 1876069)) (lf 3195205)) (node (node (lf 100617059377319) (lf 786460) (lf 100617059377319) (lf 100617059377319)) (node (lf 127557845983430) (lf 14362001486) (lf 127557845983430) (lf 127557845983430)) (node (lf 1941613) (lf 11006509092) (lf 1941613) (lf 1941613)) (lf 3539325))) (node (node (node (lf 4630585349) (lf 107214598160438) (lf 4630585349) (lf 4630585349)) (node (lf 1466419) (lf 112161460944936) (lf 1466419) (lf 1466419)) (node (lf 1098997070630109332) (lf 10403102742) (lf 1098997070630109332) (lf 1098997070630109332)) (lf 1103514964915290292)) (node (node (lf 13758734477) (lf 783718697226534936) (lf 13758734477) (lf 13758734477)) (node (lf 31339638497305) (lf 918829987938271278) (lf 31339638497305) (lf 31339638497305)) (node (lf 6510321749) (lf 118757658394704) (lf 6510321749) (lf 6510321749)) (lf 3244303)) (node (node (lf 10330573028832560971784) (lf 1080956277062172700) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 1663171) (lf 117659958689846) (lf 1663171) (lf 1663171)) (node (lf 16443547813) (lf 8781623034677966864398) (lf 16443547813) (lf 16443547813)) (lf 3359055)) (node (node (lf 57728185999399) (lf 954857684640038942) (lf 57728185999399) (lf 57728185999399)) (node (lf 44535388872717) (lf 14362083414) (lf 44535388872717) (lf 44535388872717)) (node (lf 132507057627309) (lf 9076770951952484466724) (lf 132507057627309) (lf 132507057627309)) (lf 1597464))) (node (node (node (lf 2617319431) (lf 1080976068271767619) (lf 2617319431) (lf 2617319431)) (node (lf 64325255864341) (lf 783720898397323308) (lf 64325255864341) (lf 64325255864341)) (node (lf 135804250415303) (lf 891803996086911014) (lf 135804250415303) (lf 135804250415303)) (lf 1144050110474928310)) (node (node (lf 1155209) (lf 98962489376792) (lf 1155209) (lf 1155209)) (node (lf 1548459) (lf 11677728814) (lf 1548459) (lf 1548459)) (node (lf 6510338127) (lf 82472499068936) (lf 6510338127) (lf 6510338127)) (lf 3490079)) (node (node (lf 86441664369572064459407374) (lf 11677319196) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 127007083520135) (lf 13422411848) (lf 127007083520135) (lf 127007083520135)) (node (lf 15638257831) (lf 9002983966861419020308) (lf 15638257831) (lf 15638257831)) (lf 3277145)) (node (node (lf 828755251310133384) (lf 954863182198259742) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 44535523106831) (lf 1269883) (lf 44535523106831) (lf 44535523106831)) (node (lf 140203907735787) (lf 14496235588) (lf 140203907735787) (lf 140203907735787)) (lf 1597468))) (node (node (node (lf 13355901063) (lf 14228676692) (lf 13355901063) (lf 13355901063)) (node (lf 134702859460757) (lf 918828888426643500) (lf 134702859460757) (lf 134702859460757)) (node (lf 53332287332425) (lf 14496784472) (lf 53332287332425) (lf 53332287332425)) (lf 1139548160517701820)) (node (node (lf 116560313360530) (lf 117653516173336) (lf 116560313360530) (lf 116560313360530)) (node (lf 4094074909) (lf 98962489589812) (lf 4094074909) (lf 4094074909)) (node (lf 1892581) (lf 74772159954952) (lf 1892581) (lf 1892581)) (lf 3391797)) (node (node (lf 125905692598437) (lf 1135019264605519900) (lf 125905692598437) (lf 125905692598437)) (node (lf 48933166964745) (lf 1080976068271931468) (lf 48933166964745) (lf 48933166964745)) (node (lf 132506789388457) (lf 7969822184643240591382) (lf 132506789388457) (lf 132506789388457)) (lf 3211625)) (node (node (lf 11068316684945203691532) (lf 1080980466318344222) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 12396644407632502292552) (lf 1130481581190922252) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 62129856913489) (lf 118753162035268) (lf 62129856913489) (lf 62129856913489)) (lf 107213658636328)))) (node (node (node (node (lf 1204359) (lf 11678277678) (lf 1204359) (lf 1204359)) (node (lf 91277957943849737030778894) (lf 95668786282536) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 102762974726248130400632900) (lf 137998239301646) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 68727329169461)) (node (node (lf 9597722763) (lf 2013495320) (lf 9597722763) (lf 9597722763)) (node (lf 135802102669463) (lf 810743596881182766) (lf 135802102669463) (lf 135802102669463)) (node (lf 1810587) (lf 127553751547972) (lf 1810587) (lf 1810587)) (lf 3350935)) (node (node (lf 48929945346069) (lf 98959536406556) (lf 48929945346069) (lf 48929945346069)) (node (lf 2089151) (lf 7896125297933001785398) (lf 2089151) (lf 2089151)) (node (lf 7047258149) (lf 1062926485121794060) (lf 7047258149) (lf 7047258149)) (lf 3342661)) (node (node (lf 127005875364007) (lf 16912449564) (lf 127005875364007) (lf 127005875364007)) (node (lf 1044953874296258696) (lf 139646433230926) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 68726792233005) (lf 130852890460196) (lf 68726792233005) (lf 68726792233005)) (lf 13086474264))) (node (node (node (lf 4630683653) (lf 12214362166) (lf 4630683653) (lf 4630683653)) (node (lf 12282405043) (lf 9298113868637915480104) (lf 12282405043) (lf 12282405043)) (node (lf 65426915254343) (lf 137998776270870) (lf 65426915254343) (lf 65426915254343)) (lf 69826975031351)) (node (node (lf 25840603750411) (lf 11274616856) (lf 25840603750411) (lf 25840603750411)) (node (lf 101717040857256) (lf 95663954706478) (lf 101717040857256) (lf 101717040857256)) (node (lf 6241820749) (lf 1130533263338471512) (lf 6241820749) (lf 6241820749)) (lf 3408153)) (node (node (lf 1269907) (lf 918828887084204060) (lf 1269907) (lf 1269907)) (node (lf 97926090784102505085681668) (lf 1144014369366736950) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7986815079) (lf 7969732111551181389844) (lf 7986815079) (lf 7986815079)) (lf 3244369)) (node (node (lf 57727112224777) (lf 1135001672419213342) (lf 57727112224777) (lf 57727112224777)) (node (lf 100344237589254090412032012) (lf 139652339056726) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 139104127393965) (lf 127554489745446) (lf 139104127393965) (lf 139104127393965)) (lf 92369915805724))) (node (node (node (lf 4764852231) (lf 1144026466477916236) (lf 4764852231) (lf 4764852231)) (node (lf 93091568025198314593337380) (lf 7527082324569524437036) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 9076798002144061571270) (lf 1044926383417786406) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 1040507)) (node (node (lf 10134659219) (lf 12214255640) (lf 10134659219) (lf 10134659219)) (node (lf 1564843) (lf 139649654702126) (lf 1564843) (lf 1564843)) (node (lf 8523604055) (lf 91268592222216) (lf 8523604055) (lf 8523604055)) (lf 3326245)) (node (node (lf 1351843) (lf 1080962874132037660) (lf 1351843) (lf 1351843)) (node (lf 1035937878814244998) (lf 131954818023496) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16577781959) (lf 8781388851895389683734) (lf 16577781959) (lf 16577781959)) (lf 3473755)) (node (node (lf 1044936279962452104) (lf 1135007169977434142) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 100949364644900102929465414) (lf 10402988040) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 140203907735727) (lf 14496235600) (lf 140203907735727) (lf 140203907735727)) (lf 13086867486))) (node (node (node (lf 40134926082057) (lf 14362894422) (lf 40134926082057) (lf 40134926082057)) (node (lf 9002857885867424759956) (lf 11543363628) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 12691792317210438565960) (lf 15838961772) (lf 12691792317210438565960) (lf 12691792317210438565960)) (lf 115457101795695841518534718)) (node (node (lf 17044108140563) (lf 116554675683352) (lf 17044108140563) (lf 17044108140563)) (node (lf 8389107741) (lf 954862083492184116) (lf 8389107741) (lf 8389107741)) (node (lf 1876131) (lf 7969885227341442498568) (lf 1876131) (lf 1876131)) (lf 3359031)) (node (node (lf 125905692565637) (lf 131948912164892) (lf 125905692565637) (lf 125905692565637)) (node (lf 44535120437257) (lf 131955086458956) (lf 44535120437257) (lf 44535120437257)) (node (lf 1080992019110461608) (lf 7969885235038023893014) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3285391)) (node (node (lf 90673421238057828838834188) (lf 1080981565829988382) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1728595) (lf 1130493675819008012) (lf 1728595) (lf 1728595)) (node (lf 7584161873) (lf 8560262136579375169606) (lf 7584161873) (lf 7584161873)) (lf 878300894926897196)))) (node (node (node (node (lf 1597579) (lf 918841538447507508) (lf 1597579) (lf 1597579)) (node (lf 131404458746023) (lf 819747497601056808) (lf 131404458746023) (lf 131404458746023)) (node (lf 102762974726246480931749908) (lf 1130494775867523092) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 134706483601589)) (node (node (lf 7453250302387237781643) (lf 229400) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 7010591510958326464662) (lf 7822239238048180518958) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1826971) (lf 138005219033156) (lf 1826971) (lf 1826971)) (lf 3178761)) (node (node (lf 31337759285257) (lf 6442696732) (lf 31337759285257) (lf 31337759285257)) (node (lf 1564857) (lf 100062001217590) (lf 1564857) (lf 1564857)) (node (lf 7852564549) (lf 738668408778031118) (lf 7852564549) (lf 7852564549)) (lf 3260743)) (node (node (lf 8486285992611741450374) (lf 918826688060915742) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 13758980235) (lf 8855401042256591503444) (lf 13758980235) (lf 13758980235)) (node (lf 139104127639757) (lf 8781478931584518651940) (lf 139104127639757) (lf 139104127639757)) (lf 107214061027352))) (node (node (node (lf 11074084997) (lf 918844288233209928) (lf 11074084997) (lf 11074084997)) (node (lf 16308953267) (lf 11275075624) (lf 16308953267) (lf 16308953267)) (node (lf 103367511432038939215151174) (lf 1130531059885998102) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 135805995245751)) (node (node (lf 9961593097067773902854) (lf 11543085080) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 1007677) (lf 954858784957300782) (lf 1007677) (lf 1007677)) (node (lf 6241755165) (lf 1130537662727225452) (lf 6241755165) (lf 6241755165)) (lf 3440925)) (node (node (lf 10478164998020038606868) (lf 1080958476085461020) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1630279) (lf 9372080996614564446262) (lf 1630279) (lf 1630279)) (node (lf 7449927751) (lf 118757188632596) (lf 7449927751) (lf 7449927751)) (lf 3424597)) (node (node (lf 128104447402149) (lf 11677319198) (lf 128104447402149) (lf 128104447402149)) (node (lf 120960038027404) (lf 1144046255204073568) (lf 120960038027404) (lf 120960038027404)) (node (lf 9298240007368015970476) (lf 972868784883367974) (lf 9298240007368015970476) (lf 9298240007368015970476)) (lf 107214061027356))) (node (node (node (lf 9597689991) (lf 131948912164931) (lf 9597689991) (lf 9597689991)) (node (lf 101716973740181) (lf 98967589650476) (lf 101716973740181) (lf 101716973740181)) (node (lf 9076798002144061472918) (lf 12349300792) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 2056427)) (node (node (lf 46732801122323) (lf 954873077803057176) (lf 46732801122323) (lf 46732801122323)) (node (lf 1466523) (lf 9371765743541136310324) (lf 1466523) (lf 1466523)) (node (lf 17114587351) (lf 101164197019656) (lf 17114587351) (lf 17114587351)) (lf 3326247)) (node (node (lf 1351717) (lf 12214255644) (lf 1351717) (lf 1351717)) (node (lf 44535120453701) (lf 112156629123148) (lf 44535120453701) (lf 44535120453701)) (node (lf 13282160193960349040712) (lf 7969741119849947774998) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3375457)) (node (node (lf 11611234443) (lf 112156629106718) (lf 11611234443) (lf 11611234443)) (node (lf 44535523156041) (lf 85221278613512) (lf 44535523156041) (lf 44535523156041)) (node (lf 1080995317913796782) (lf 127557845188696) (lf 1080995317913796782) (lf 1080995317913796782)) (lf 1335326))) (node (node (node (lf 79791760605869319544422404) (lf 786499) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 65424767508519) (lf 117659287601196) (lf 65424767508519) (lf 65424767508519)) (node (lf 119311441764553) (lf 16375832692) (lf 119311441764553) (lf 119311441764553)) (lf 1148555359906676926)) (node (node (lf 47832447000599) (lf 14362001432) (lf 47832447000599) (lf 47832447000599)) (node (lf 12685058221) (lf 8855401024664405458996) (lf 12685058221) (lf 12685058221)) (node (lf 1892515) (lf 8560262102494514708488) (lf 1892515) (lf 1892515)) (lf 3506487)) (node (node (lf 8412490009117514285188) (lf 14227767324) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 57730333810761) (lf 963886874261880910) (lf 57730333810761) (lf 57730333810761)) (node (lf 1925227) (lf 8781623039076013375510) (lf 1925227) (lf 1925227)) (lf 3252619)) (node (node (lf 130303739076749) (lf 786462) (lf 130303739076749) (lf 130303739076749)) (node (lf 14430150867) (lf 828747552983023628) (lf 14430150867) (lf 14430150867)) (node (lf 132507124990184) (lf 1098997064119550032) (lf 132507124990184) (lf 132507124990184)) (lf 1080958476085649452))))) (node (node (node (node (node (lf 155659) (lf 13087637548) (lf 155659) (lf 155659)) (node (lf 8707709974640019669132) (lf 774711501327269928) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 16309182611) (lf 1044920335097200652) (lf 16309182611) (lf 16309182611)) (lf 7852679251)) (node (node (lf 11342520453) (lf 1144046259834699888) (lf 11342520453) (lf 11342520453)) (node (lf 93696104730989123407757334) (lf 1144008871808598060) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1007709) (lf 138001057972280) (lf 1007709) (lf 1007709)) (lf 8389533793)) (node (node (lf 118209782145159) (lf 139646433230872) (lf 118209782145159) (lf 118209782145159)) (node (lf 4228309023) (lf 1135006070466150452) (lf 4228309023) (lf 4228309023)) (node (lf 1990819) (lf 90169349013516) (lf 1990819) (lf 1990819)) (lf 3350935)) (node (node (lf 88859811084653856798556166) (lf 1135024762163740700) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 119310502125705) (lf 1144030862041055310) (lf 119310502125705) (lf 119310502125705)) (node (lf 16040943819) (lf 101166076067876) (lf 16040943819) (lf 16040943819)) (lf 3391869))) (node (node (node (lf 872488965) (lf 13087703092) (lf 872488965) (lf 872488965)) (node (lf 1071961176664260750) (lf 7896107275837910876200) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 121510599237781) (lf 1130531059751780372) (lf 121510599237781) (lf 121510599237781)) (lf 1135041812513980628)) (node (node (lf 13758472331) (lf 6442696728) (lf 13758472331) (lf 13758472331)) (node (lf 31339772813353) (lf 900815588220796974) (lf 31339772813353) (lf 31339772813353)) (node (lf 1663131) (lf 1130531063107223622) (lf 1663131) (lf 1663131)) (lf 3195149)) (node (node (lf 10330573011789929414664) (lf 918826688060915740) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 614467) (lf 116560447045686) (lf 614467) (lf 614467)) (node (lf 15638241445) (lf 78070694838286) (lf 15638241445) (lf 15638241445)) (lf 3440973)) (node (node (lf 22542605918217) (lf 810742494416699422) (lf 22542605918217) (lf 22542605918217)) (node (lf 42336231399437) (lf 138552693194836) (lf 42336231399437) (lf 42336231399437)) (node (lf 132507057823917) (lf 1107975676206022692) (lf 132507057823917) (lf 132507057823917)) (lf 116561319460888))) (node (node (node (lf 1105927) (lf 13423370312) (lf 1105927) (lf 1105927)) (node (lf 64324987412517) (lf 139649252048936) (lf 64324987412517) (lf 64324987412517)) (node (lf 119311441748167) (lf 11141341222) (lf 119311441748167) (lf 119311441748167)) (lf 1144050111280365782)) (node (node (lf 9597722761) (lf 11677319192) (lf 9597722761) (lf 9597722761)) (node (lf 94905178124558540946620442) (lf 8855401021365870575662) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 138553297895628) (lf 666607516205088776) (lf 138553297895628) (lf 138553297895628)) (lf 3408159)) (node (node (lf 10551960965571011592206) (lf 954858784151683100) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 98531217821735768159698950) (lf 112163608428616) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16040927463) (lf 81369229721620) (lf 16040927463) (lf 16040927463)) (lf 3539287)) (node (node (lf 128105521160357) (lf 12080021534) (lf 128105521160357) (lf 128105521160357)) (node (lf 44535523139655) (lf 139654083887216) (lf 44535523139655) (lf 44535523139655)) (node (lf 62129856700463) (lf 129754720993336) (lf 62129856700463) (lf 62129856700463)) (lf 131954482479132))) (node (node (node (lf 11208351879) (lf 138551552344142) (lf 11208351879) (lf 11208351879)) (node (lf 101716973625493) (lf 7527172396562072010796) (lf 101716973625493) (lf 101716973625493)) (node (lf 53332287348809) (lf 16845946950) (lf 53332287348809) (lf 53332287348809)) (lf 1139548161054703836)) (node (node (lf 117110136283283) (lf 963882476215304216) (lf 117110136283283) (lf 117110136283283)) (node (lf 9224227824150015983770) (lf 918833286473154612) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 12986944728738600517712) (lf 134149546344456) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3309875)) (node (node (lf 88255274414894044026257412) (lf 954875276826345500) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 57729796874311) (lf 8855392030659290234956) (lf 57729796874311) (lf 57729796874311)) (node (lf 132506789404873) (lf 118757322850326) (lf 132506789404873) (lf 132506789404873)) (lf 3195235)) (node (node (lf 1417261) (lf 639006) (lf 1417261) (lf 1417261)) (node (lf 53331750395977) (lf 1130534357481406472) (lf 53331750395977) (lf 53331750395977)) (node (lf 62129856946281) (lf 108857020432452) (lf 62129856946281) (lf 62129856946281)) (lf 878296496611885096)))) (node (node (node (node (lf 1204357) (lf 878300895061114926) (lf 1204357) (lf 1204357)) (node (lf 11142112669538808283150) (lf 783718699374067752) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 64327403610181) (lf 747682759824424974) (lf 64327403610181) (lf 64327403610181)) (lf 16577880243)) (node (node (lf 900812293645844612) (lf 17046986878) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 105015777091735) (lf 6715425586424339398702) (lf 105015777091735) (lf 105015777091735)) (node (lf 1810643) (lf 10402529348) (lf 1810643) (lf 1810643)) (lf 3293443)) (node (node (lf 117659959222406) (lf 92361661333532) (lf 117659959222406) (lf 117659959222406)) (node (lf 8523341855) (lf 139650057355316) (lf 8523341855) (lf 8523341855)) (node (lf 7315726437) (lf 134149814779916) (lf 7315726437) (lf 7315726437)) (lf 3227973)) (node (node (lf 96218610196615) (lf 138546787385372) (lf 96218610196615) (lf 96218610196615)) (node (lf 118760746303624) (lf 1135024762163740750) (lf 118760746303624) (lf 118760746303624)) (node (lf 68727060930637) (lf 118758262374436) (lf 68727060930637) (lf 68727060930637)) (lf 3359103))) (node (node (node (lf 1409392645) (lf 963877534855512118) (lf 1409392645) (lf 1409392645)) (node (lf 3691421747) (lf 92365419823144) (lf 3691421747) (lf 3691421747)) (node (lf 1098999269653364884) (lf 16845553686) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 1135041811574325428)) (node (node (lf 112711552835717) (lf 900812289282998296) (lf 112711552835717) (lf 112711552835717)) (node (lf 12416639157) (lf 8855355985369596788782) (lf 12416639157) (lf 12416639157)) (node (lf 6510321741) (lf 127553751547984) (lf 6510321741) (lf 6510321741)) (lf 3162391)) (node (node (lf 1269787) (lf 11274616860) (lf 1269787) (lf 1269787)) (node (lf 1728707) (lf 9298122883533751631926) (lf 1728707) (lf 1728707)) (node (lf 1099008067021611172) (lf 82473304375316) (lf 1099008067021611172) (lf 1099008067021611172)) (lf 3457359)) (node (node (lf 57727112241161) (lf 963864884028997662) (lf 57727112241161) (lf 57727112241161)) (node (lf 59928820162573) (lf 131955757547606) (lf 59928820162573) (lf 59928820162573)) (node (lf 139104127590605) (lf 101166210285606) (lf 139104127590605) (lf 139104127590605)) (lf 138551552344088))) (node (node (node (lf 4764803079) (lf 1080976073842098252) (lf 4764803079) (lf 4764803079)) (node (lf 33538661720085) (lf 783720899605282860) (lf 33538661720085) (lf 33538661720085)) (node (lf 119311441649815) (lf 91269867634726) (lf 119311441649815) (lf 119311441649815)) (lf 9372058511608756486326)) (node (node (lf 9530605704) (lf 12080021528) (lf 9530605704) (lf 9530605704)) (node (lf 1548443) (lf 1144009971320225838) (lf 1548443) (lf 1548443)) (node (lf 8523620447) (lf 7969669054559328321544) (lf 8523620447) (lf 8523620447)) (lf 3522847)) (node (node (lf 303139) (lf 1144009971319816220) (lf 303139) (lf 303139)) (node (lf 127008023044231) (lf 116561655005256) (lf 127008023044231) (lf 127008023044231)) (node (lf 16577847527) (lf 90170020102166) (lf 16577847527) (lf 16577847527)) (lf 3359067)) (node (node (lf 1044936279962468516) (lf 963870381587218462) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 61028331806735) (lf 1130481580922486792) (lf 61028331806735) (lf 61028331806735)) (node (lf 132507192090799) (lf 15570108484) (lf 132507192090799) (lf 132507192090799)) (lf 138551552344092))) (node (node (node (lf 13356032135) (lf 1135023667417153620) (lf 13356032135) (lf 13356032135)) (node (lf 134702322458773) (lf 112161729380396) (lf 134702322458773) (lf 134702322458773)) (node (lf 53332287332377) (lf 16846094424) (lf 53332287332377) (lf 53332287332377)) (lf 9335178535360133824700)) (node (node (lf 954862087049461892) (lf 131948912164888) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 8389107765) (lf 1080962874132250676) (lf 8389107765) (lf 8389107765)) (node (lf 1925349) (lf 972852292208853000) (lf 1925349) (lf 1925349)) (lf 3424565)) (node (node (lf 99517145063557) (lf 1144026463994478620) (lf 99517145063557) (lf 99517145063557)) (node (lf 57729259986953) (lf 13690994764) (lf 57729259986953) (lf 57729259986953)) (node (lf 128108474212521) (lf 82468741349398) (lf 128108474212521) (lf 128108474212521)) (lf 3228009)) (node (node (lf 11068532865973856059428) (lf 14227767326) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 12396716465226540220488) (lf 698139315498287116) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 7584211025) (lf 127550328799300) (lf 7584211025) (lf 7584211025)) (lf 11275624488)))) (node (node (node (node (lf 1335431) (lf 11677491246) (lf 1335431) (lf 1335431)) (node (lf 96218744414351) (lf 7527082322370501181480) (lf 96218744414351) (lf 96218744414351)) (node (lf 102762089264516544363790356) (lf 137998239399950) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 13724904574675183108148)) (node (node (lf 11476770955) (lf 112155286536216) (lf 11476770955) (lf 11476770955)) (node (lf 135801968418983) (lf 8855247898978539700270) (lf 135801968418983) (lf 135801968418983)) (node (lf 1827027) (lf 138004279394372) (lf 1827027) (lf 1827027)) (lf 3449251)) (node (node (lf 31337759301641) (lf 100059182252060) (lf 31337759301641) (lf 31337759301641)) (node (lf 12819292335) (lf 918834385984782390) (lf 12819292335) (lf 12819292335)) (node (lf 7852630117) (lf 6124994650483552600078) (lf 7852630117) (lf 7852630117)) (lf 3162439)) (node (node (lf 127005338427527) (lf 17046683676) (lf 127005338427527) (lf 127005338427527)) (node (lf 127557845983368) (lf 16107044942) (lf 127557845983368) (lf 127557845983368)) (node (lf 139104396091627) (lf 134151425392676) (lf 139104396091627) (lf 139104396091627)) (lf 94568939094040))) (node (node (node (lf 4630814725) (lf 13087719478) (lf 4630814725) (lf 4630814725)) (node (lf 12148170899) (lf 117659019165736) (lf 12148170899) (lf 12148170899)) (node (lf 48934106488855) (lf 972862741730230294) (lf 48934106488855) (lf 48934106488855)) (lf 13798732086116386390102)) (node (node (lf 43432789794827) (lf 918828887084204056) (lf 43432789794827) (lf 43432789794827)) (node (lf 516157) (lf 1080959575597367342) (lf 516157) (lf 516157)) (node (lf 8389369941) (lf 1130533264412213352) (lf 8389369941) (lf 8389369941)) (lf 3424537)) (node (node (lf 1269899) (lf 94563234840604) (lf 1269899) (lf 1269899)) (node (lf 97926681079912863791333380) (lf 131953610063926) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7047274567) (lf 9076536755975767752724) (lf 7047274567) (lf 7047274567)) (lf 3342675)) (node (node (lf 57728185999369) (lf 95662746484766) (lf 57728185999369) (lf 57728185999369)) (node (lf 100344827939109294114947084) (lf 9372081014206750490710) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 9298240007368016167116) (lf 134151559610406) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 107213658325020))) (node (node (node (lf 2617434119) (lf 1144026463994478659) (lf 2617434119) (lf 2617434119)) (node (lf 93091568025198314593337364) (lf 810742496161595436) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 8191327264458147414166) (lf 1130533259983028262) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 2072827)) (node (node (lf 14161207443) (lf 1135007169977434136) (lf 14161207443) (lf 14161207443)) (node (lf 1564827) (lf 819754093462863924) (lf 1564827) (lf 1564827)) (node (lf 6376054815) (lf 6789149491433807593480) (lf 6376054815) (lf 6376054815)) (lf 3162407)) (node (node (lf 1368227) (lf 12080021532) (lf 1368227) (lf 1368227)) (node (lf 8486466154191170060422) (lf 138551887888456) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16577781927) (lf 91269531746326) (lf 16577781927) (lf 16577781927)) (lf 3490139)) (node (node (lf 1400875) (lf 13422362654) (lf 1400875) (lf 1400875)) (node (lf 100948774286038799349235726) (lf 16845438984) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 140203773485231) (lf 15570108496) (lf 140203773485231) (lf 140203773485231)) (lf 116561319460894))) (node (node (node (lf 9740061028098481635332) (lf 1135024762163740739) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 9002857884217955877012) (lf 116559775957036) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 12691760790363645214744) (lf 16846258284) (lf 12691760790363645214744) (lf 12691760790363645214744)) (lf 1148555360443678942)) (node (node (lf 17044108140551) (lf 14227767320) (lf 17044108140551) (lf 17044108140551)) (node (lf 1548469) (lf 116560312827956) (lf 1548469) (lf 1548469)) (node (lf 1925351) (lf 8560181037701221892104) (lf 1925351) (lf 1925351)) (lf 3408183)) (node (node (lf 125906229436549) (lf 639004) (lf 125906229436549) (lf 125906229436549)) (node (lf 57730333745221) (lf 9372026965513663807564) (lf 57730333745221) (lf 57730333745221)) (node (lf 1049465172316979368) (lf 972859988790345750) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3482023)) (node (node (lf 11068532865973856010252) (lf 14362001438) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 5839167571) (lf 747682759690207244) (lf 5839167571) (lf 5839167571)) (node (lf 132507192107241) (lf 8707836089169320017990) (lf 132507192107241) (lf 132507192107241)) (lf 900827139401121836)))) (node (node (node (node (lf 1335443) (lf 107214463942708) (lf 1335443) (lf 1335443)) (node (lf 131403384938639) (lf 100066832859176) (lf 131403384938639) (lf 131403384938639)) (node (lf 102762974726248130400518164) (lf 10403086356) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 139104664461525)) (node (node (lf 1155085) (lf 138546786828312) (lf 1155085) (lf 1155085)) (node (lf 9076653869361651925158) (lf 7896026214343152943150) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1728715) (lf 108862053679174) (lf 1728715) (lf 1728715)) (lf 3211529)) (node (node (lf 48929945329673) (lf 131948911771676) (lf 48929945329673) (lf 48929945329673)) (node (lf 1548473) (lf 1080963973643878454) (lf 1548473) (lf 1548473)) (node (lf 7852564517) (lf 91268994875406) (lf 7852564517) (lf 7852564517)) (lf 3293511)) (node (node (lf 8486322021408760414342) (lf 92364211552286) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 15772246155) (lf 117661971955796) (lf 15772246155) (lf 15772246155)) (node (lf 139104127639725) (lf 9076626836764408348708) (lf 139104127639725) (lf 139104127639725)) (lf 109955994902552))) (node (node (node (lf 10000375941) (lf 109964249645128) (lf 10000375941) (lf 10000375941)) (node (lf 16308920467) (lf 1134999473396383784) (lf 16308920467) (lf 16308920467)) (node (lf 103366625961301253300994070) (lf 1071941933532561430) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 140204310323415)) (node (node (lf 9961593105863866925062) (lf 1135001672419213336) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 516147) (lf 8855392014166615818286) (lf 516147) (lf 516147)) (node (lf 8389369885) (lf 1108016360619688046) (lf 8389369885) (lf 8389369885)) (lf 3473693)) (node (node (lf 10478164998020038606860) (lf 11543085084) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 98531217821735768226848834) (lf 918844280381472840) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 7449927719) (lf 7305739396888977145876) (lf 7449927719) (lf 7449927719)) (lf 3539285)) (node (node (lf 101716168335497) (lf 918833285130780702) (lf 101716168335497) (lf 101716168335497)) (node (lf 129756131049612) (lf 16912449632) (lf 129756131049612) (lf 129756131049612)) (node (lf 9298226494919463764140) (lf 1071947978161913894) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 107214463729692))) (node (node (node (lf 10134560903) (lf 131954482479182) (lf 10134560903) (lf 10134560903)) (node (lf 134702591025331) (lf 9371756731943835041836) (lf 134702591025331) (lf 134702591025331)) (node (lf 9076798001593970114710) (lf 16845832248) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 2072701)) (node (node (lf 29139004497941) (lf 963880277192015896) (lf 29139004497941) (lf 29139004497941)) (node (lf 2056371) (lf 7527172400960118521908) (lf 2056371) (lf 2056371)) (node (lf 17047478486) (lf 9127460872) (lf 17047478486) (lf 17047478486)) (lf 3391789)) (node (node (lf 29140078370853) (lf 918844280247222300) (lf 29140078370853) (lf 29140078370853)) (node (lf 48933166964805) (lf 1080976068271784012) (lf 48933166964805) (lf 48933166964805)) (node (lf 108807456308923179341512744) (lf 8707610882799672016918) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3408225)) (node (node (lf 15772000427) (lf 13690830878) (lf 15772000427) (lf 15772000427)) (node (lf 53331750412365) (lf 137997836746760) (lf 53331750412365) (lf 53331750412365)) (node (lf 1144046262788374702) (lf 134154915053656) (lf 1144046262788374702) (lf 1144046262788374702)) (lf 548894))) (node (node (node (lf 9740205152083657170950) (lf 1597536) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 65424633159703) (lf 9298122878036193493036) (lf 65424633159703) (lf 65424633159703)) (node (lf 14564376788) (lf 16846323828) (lf 14564376788) (lf 14564376788)) (lf 9408965512754617893054)) (node (node (lf 47830836371475) (lf 1135024762163740696) (lf 47830836371475) (lf 47830836371475)) (node (lf 16980091061) (lf 117659824472116) (lf 16980091061) (lf 16980091061)) (node (lf 1990891) (lf 8707836055084459556872) (lf 1990891) (lf 1990891)) (lf 3359035)) (node (node (lf 8412526037914533249156) (lf 1135023662652096540) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 48933703852041) (lf 116554675683406) (lf 48933703852041) (lf 48933703852041)) (node (lf 7449976939) (lf 9002983967960930648086) (lf 7449976939) (lf 7449976939)) (lf 3449251)) (node (node (lf 846771849111306380) (lf 16107044894) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 16309199059) (lf 85221546950668) (lf 16309199059) (lf 16309199059)) (node (lf 16175186156) (lf 1062977062656868432) (lf 16175186156) (lf 16175186156)) (lf 1080971124496269356))))))
set_option maxRecDepth 524288 in
private def p24333 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x87618b8e0e837f1d94382419f837e01840ab8e9f0aa6086410e819e9e6701840df8efa8dbb1c1c36e4265835a09920cfc19f1e630a241734f2f8b02142a796c0351d0a389476b4e9b9d361582725c1570536392a3c0c3971cb91c5e38b87810d3a044c03c4f2b82ae0a4c2ab819a9df7055c77d473b8f121cea76bc3230a263b5a78fc3251e3d3ca62ab82931cc10ce619183389e4f05440c4426582a214e41324eed82a23c341068eec9e4b045c03f4f238e0e1a9403f476782ae1d9a790c029023e01f278fc43706891d9e14887669e3b01a471f4ef19de21cea78dc5111d7d3bee2ab8efa8d1b0cac2ac868c9e331dc4351c75b0d4601ea78bc06f1c791dce3b986a49e2b1b7427587070ed13b1e0368ec68847108c2544f1388da23da30bc51d0826185a354c7810d511dd601d808e8dff1e4437f82c68d631ac43ba86a09d4706ac7514a718cc229c2788c3d31e0a3c32787c5230b0217dc2dd4f0d8a7a0f4c1a14f0b89fe17721aac32b0a960e241aa443182ae1d9a216c42d091e10c2784c2f903fd3c1e1a18f05817e3c0e356871a9e0315242ba46af85b6088213dc7810d5d099613d818884bb099412e82e6810305440404ec78a960cac1c28ec69dff13ec27e80229dfb0c9413f8ed51dea3b96772871e9cbf0cac2a483851cbd0a6630582e6852f0a5c14c82e69d5b17dc77b471382ae067a348c6910e25150e38680788103150c756407f80fe00040404efb8526067a77cc323005a0ce277bc5810bb93a7635d86c68e1b3a743864ef582a215140c44e6d8a9a39b2779c48b0ea23bc63c4875f09cd3a8e0a8811704f63a8c03f4eef864a05442a28189068a09e4219864a9ddb1c7c77281869dd700fc7404ee9864a150421a83449dcf38d438c4ee58eb61b6a76fc71f1dbe1572771c54f0c9e3b8627f85e29dbf1d6c3b84edd8ac20d0c748876a88bb0c8c28e840f0671116e22d849708b93b6e0378e4c9db30ff422c4ed788220ce2760c27f1d813b562a0843b06893b4e75f804f0ee23b4603e8ecf8eb61a8a766c05f011d3b2e2aa806306ad3b2629285769d83054476046d98db21ab63be86ac9d8f113c1ab4ec5801e002c0844ec38016042a760c53900ae06221a8c32b06a138ce3ba86b08ef701a41aa476780de38ca31bc4eb0c6e1d9c3c1877a821f124c24683190cf504360878015021918be0aa804102f118ae06a80e88b8318bc278862a8b7b170427785bc8dc31ddc3704ebf8a6e158275ec1d904253aee30486289d730c5c14e4eb78a0e008a75ac0d502151dce383877282c7053c01881eb02c503be06a80ee9bb3126c173464d8c1218b2324c64909f219322f3cdd91bb6179c6eb4eb38626391237cc77f0df13ac61ff86109d5f05640ee80229d2f013c74b4ead84fa0622755c20b0bb93aa62a28343864a0d0a753c32500b60d12752c1570aa6142a751c1891d43178434e4e9f837e154c030819c9d3b1e0c34f4e9b8bc21daa74cce910e613a5e192834300f61c5c3c0869c9d2b076c110473d8efe1cf2306c50b0cb618342544e938a8e15d219bc323066d0cfe192833e9d231e0438b4e8f892a129c1de4e8d829e058a745c5470ae53a26191851306e60cda743c1db05cd3a1628983770ac13a0e311866a9d0303540754e7f873212bc1da4e7d89820ef2321c65909ba190c33d4e7b8cf20a4c1144e7982660c1c07c81489cef04cc18580bb029539d630f86190a1519f632c83150cf911062208e738d2e1b22345c681178119b6262866c81e3195c335866d0c1214a428540ed81da003c078468980121a2c3444e718b0e0e821acc06d06b11ade3bf86b686b30cac229855506b139be18d867e9cdb055c14881c1033d39ae28a81629cd30c6433c4e5f889a0d5a002c0050002397a733c23d05cd1d3626083c08d1b113c1ac44778d1a1d3423b467f8cb219fa732c3fd09511de60ed81fe8d231a443bc4e638eb61c4a368c7830da13986304864a91bb152c72e46d58822237234ac6950da9027609b809c9cbf144c2b08e2506711d163ba874c8d8b1d14362435386560d4a72ec32b06a9396e2a88559044539660ab8e589c9b0cac7264e59833e15342ac83929caf134426c8a729cab0c4c1904e479c8e1b121ebc3d71ca71a643654e518cb219f2727c5810bb539362ac83549c97155c0cf41a182ae0682724c0d50211391e3c8875c9c8b076c1134e43898210aa720c2a5064138fe19583589c7b0cac2ac83589c77055c2ac81a08e5b1e443964e398c12189a71bc6570cd938d63c1870c9c6715640cf47418f221d02397c6bb0ebd1a6634c872e8dbf1e2436f47458f221e1234bc6970e8938c6389875b0da538be26283c29c5b0be470d4e2b8e1a1e0c3a54e298dde1dfc35e46798cb219e2713c0050002144c19b85611c4b1c343c1876c9c4716042dc457b83b6088a2bcc57909da15ea710c4ed09de176a70fc58d1c3538760ac815b05cd386e0ed82049c330b3411146bb8f121aea70bc16905fa07fa376c7890dd93856196832f0951384e1fb84409c23096c7064e0f846a38360ed82fd05cd1b5e09884bf027917863c086d68bbf177c27b85e08dc71ddc37147878f121e1a705c7910d891b363b286cc8f1f1e443c74e0985fa0802360c4cd09a2279a34dc69b0d81381e1cd83ba9c0b380c5ba83df172d380e1f283e916c1) (q (ReplayFast.packedGroup 6 0x1440038d0d01220eb40198da8800f01840e1854d033a082c06683cd00a201543898279086e3b946828bf317ea0d0438d871d0d5a38cc05f80070206046c684831f033d10de02a83cd012200cc05f8d530d5a10dc38d834080a301546a880511e060d02354c1211b4601546c683cd005e2d240e18061019a15340ce820b01fe0e2c1ad8dab079a01546aa871b0d5a02fc0488ee5171904866d180551b1a0f340178b4903860184066854d033a082c07f838b06b639b472581211a1a36b404885411e0d04861e68d0b1d6a01541e686a91a12340c09084e50e911aa602a83cd012200cc05f86a90d5a104438d8ee91a6d342e02a8d0b1b4e02447828ee89b5736ac6868eb101223c126d1cb4901fe0e246c54d519b4610dc6a84e7f83f6161474146a981220eb43544e3d86220c82398c033075a0fbc39987311c6a3a4473f4b499b1a03fc1ad8b491c793cd62f68d949c7b03fc71e83871b1538f607f8e3d07193cb611e851a80a3354468580511e693c360f1850a9aab01547588341086e355277acedf06853b9e7738eb09dbb14dc2898edc9c7b00bc0308e3c9d07025c0f2402f9a3600bc6c140bd819a341a017ce831b1a03fc1ad802f1a9e3c341c58d8f1b12033421b8ef50e32054402a83cd064a02f4683809100661a2407a88fc9e1b03fc1ad8e831b1a2d2602a8b48805f3bd438c815100aa0c9402f80cd1a0e024475a810b1a6203440174e839b06363407f8e831b153b4e4848469175d3a0e1ad8389019a018c6c88d891a0e14e46c8879f1c6a1db4289855d0bda1dbc6ca4e7b8a8e148c2fb85748e970eac7444749806a104423d874b0e9238d47488e7b067139ae20883349a030c6417347898a1e17cc2ae476f8aa238fa132c05704c91aae135842886af1c0c35c40ff9a3603fc03083571b1a39ac6c6876f0f1203fc03083571a02070c0478025007215340ce820b1aa600ec35546a9817e1aa419a46ab80a236246838d3101220eb476480bf1b2e1aac209851d1c6a0cea6a9cd531aa234141e6805501220eb46d4ce83017d34066c6876f0f1203fc6a7805100c20d5c6c58b49879a2d22073c0e701b12d266c88537019a0d0c68387191c6a1e7c6c44a278a2215823cfc0331a0103fe68d8d830f3e36341e6876f0f123bd438c87210dba353c06680bd169215140a88055064a03fc0808a2691bf147419c479f8f3e3b4c6c5479f9a361e243b78d8d1daa03347358d4f1b161e7c6c18051017a03ec6c88d071dda36223cfcd8311be1e7c19280511b523bd405e87190e42040407f86dd144f062c05a8d070d1200cc6c448af915e289c07d899a8f13363476a87889b5314e42a28da89dfb15242bb47838f06361a777c41316813bb601985371a023b9c1a2449f893e0ef22b2c7350e1d158e2b284e90ac53b9668284371a193b5603183529da7018c3be4ecd80121b6a765c3ad066d3a0e35586ad1c6a1c6c73fc3371cf713a41a14e6b879a362a3b7c05f0ede003c08540bd80aa3bd438d86ad017a02446834da19c4a36823c8c7911b19369629b83429b43144c2af47918f22362a68ece9907e11dbe02f8d8d06a61dbc76681c31b42362c68e81a3021a09e46c18e9b1dca3aa26d0c05f06a61e266c5835d1b111dbe02f808f00be0d4c3c48d8b019a068c3b78d1d879a346a680c3ad1d111e263c4879186ce0d746d2478980be0d4c6d483731b411dbe6c885f50a6e158c3b5876f1d221cd41a183ef00aa34041d68d1c805f00bc34446d9817e1b640c347839b2206b46c1477f8aa606721abc55906ad1df62a583568eef016c777476986de3b4a3adc3191cf51d6629e8eec8eab016c77e4753864a3b523a8c14f1cd51d3e32b8e828e130f7c73f413d826204f20a2c1330289052e099814a8ccb194c3324167829e059a0b2c14f02c904fe098813e827304c409c413b826204ea199c32306650cd6191833486770c8c19d414d826605320a4c1330291051e0998146831705440c54345864a0d120c3c151030d19d632a867486830c941a04347864a0d1a383c3771d951b3e38486ce8d871c24361468f8e0e1a3a349c7070d251a9638386a480131d6c004471f8eb61c7a394c7770e511bbe3bf86ee8e031e2438046e78f121b9a392c7890e491c0e3c887028deb1e4437a47358efa1cd2353c7830d4d13ae3b484ea89171d6424547378ea6122a382c75509151c0e3a7848a8e031d4424543fb8e6e0fea163c705058d1ba638182c68dcf1c0416342338dce08ca347c6e90465002634780088d271a4c0044ef58a8a016c1e683429d6301547864ea980b63bd23bdc32b0ef5146e32d8eb082c7146c0b14e9b80b63aa2738c32d1ce119b632b866c9cef136473b40d9826a0362308c65b0c2107960ac81e48cef196433b467b8cb219ea0cec1570339066e0ab819a87430cb41d0418182aa06020bfc15502fd05ee0aa817a82fb05540be419982ae06622c5c65d0b1519ae32b866a8cd3195c33446678cae199a1abc32b06ad09060ad824082f305540bc466f8cae19ba725c06b1c9539b60358e6c8c870c643214e3b80de38ea3abc2db05aa0a7a354c6a90e1509861bb8f2c831314e40a88e9b0311082613082e68407080c1668208837f122c16381bf0ead3b5e1bb8ed69e6b024405f4ecb806a3b5a74fc5511cb9383e1c3832b089a3b2a3b2c5810b6d) (ReplayFast.packedGroup 6 0xec60f8411094612542158bf918d23a3c1d68087145101de6308bf905c20b5c03b85470a9a152c63c8c470446319419d8bd5071631a474783ad06ba021c511433b80b604dc1b18d050ff501de630802502c62fe417082cf00ee00ec0218bd503fe310419d8c7918d20dd46818d5118ca1c5476386a51d4230b21e1c35b070a31946818c688677148c25384950bee16040bbc3bd0b7501de630802502c6148c5fc8c1f00ee17dc2c0817706b60e141c58c6518d23a3c5ea8045009e0eb42dd807b02e205ac34f8a17124e38d4072833480ef307c630802502c6148c5fc8c79067600f45ea8c6906ea340c63283850aee01dc0de8c46867701141c581630a46021c2bb41778a46040e2fb857280ef0134763877d1cbe30b42198c810226034c03b827f0d62040a0b7c1350215058e6308bf918ea1fe416782e1040a129c24a84a30a320ec41e1816303d6310401e804317aa307c0b78c6d0856047c20888e482df010c60f803d17aa009424a84a302de05dc19b870b0e2a1784352833b02f614b463e842f08262b8c4b380df0d190cee0218c1f007a2f5409a81a300fe044c08e8c2d18ba3b1408581b904f2113c6238ea918c905de1ad837b06c62374638416f807a2f540b7817706760dec1b18c7117ea319219dc03d17aa009419b87150d4a0cec346c079009e01340258c65188e1a34616433b8086307c01e8bd5022604746168c5d055e3b120b1c495094e0f0c5fc8c7507621fe416782e1040a058c01e804317aa307c19d8c5d023a22da19dc33b183e09a47dd8a548677307c24a84a318fa10bc5344163892a129c1e18bf918ea0ec428c87f9004a0b3c17082051882059c5ea804502c60cec135866f14e231f20b1cbd518820ec428c8c5d0362058c50286d303aa398c19b835b06c6237646e8c6486770ec44d48519116e03b4204833b0e2a1a540b18075034e299c6238e49185a03ec08c8a6b08fa31b20b3cc41126a009401d8c1f1f72059c3698e631f620cea03bc04b022601da7d8cfb112693c8e79187149f7b0d6c1c08e9f19493eee49a8fb981be22da7dbcd0d066d29a62098a689f6b01cc0674fb385223b127d8c0e1116d3ebe2a6819c9f5b0e046474fa9826e03123fdc0c518211fe616782e1040a129c24a8c7517f21fec1e08c4103d61fe41d78c688ff72fe463a82cf05c208142538135092a04dc0aa87fb00460f0c63081a306560ec428c803318ca3eb441e8337011a1c545ea86a51f513eb61b0836318e207245ea47fb826a04dc3fd4fab811a15c41c847fb82fa055427980228ff304d409b87f90ff6008a7d4c04f00f53e9e07d81468e9f130c17f874e9f4b028409f4fa38ba639722ccc5990b4a142a7d0c3df095e028409f8f0b1f29161e32e858709513e7e2598f3c9f3b133c32a813109661c027cdc45b08be0ff42414f9987fa11f42154f97865a0eea7cac4af076d3e4e2d185970a153e4630d86210a150d2627c84ed0c590aee1cb838f0a9638fa0fbc56706920e320f8c1f7057607c27c7cdef19f60d8c6f94f8d87ee119420c422989ba19ea112c22905aa08927c5c58d1c6d3e262d483ba9f0f17547bf4f858c6219ea7c1c18d1f031d5c1114f7f863639427bec55703353dee20280d89ef30bec71b4f7780ce06627bac4dd0cf93dce0c7819305693926148806b1c91084e37282129ee314ac0bd46e58d9a1b92107c185041d3dbe0af81ef058a09527b6c18d04453dae0ec81f2876f0e641db4f698c7619047b3c5a71ecb166c2854f6181523d827b1c54d0ae53d8605280229ebf05a40e64f5d87320eca7adc6f90d913d662a9819a9eaf175418d82231eab019c1134f53834e36d27a8c193018608827a7c6c30e7d3d3626c80bb02993d2e1fe84569e930e641ec4f4780ce008a7a2c6e30df53d0e2d680ad04093d0672983d89e7f15541a84f3d81be04f279dc27705b6080279cc2d504013cde1898226884310842544f21848e07d278fc54d03353c2e39486be9e0f14b40bd46b58d761ad2782ce2904b13c0e02181789dd306341104ee58a4e05ea1a9c06d06a53b5e2938ed5807a05f2765c545030d046e033811a9d43012c03d46e98dc61ba274fc0691d3d39c60148f210e1a3b5a46fc41311bd03fe03380fe9cd714e474247738ee61582725c4f91e1538ce2278e3e91df010c296826f02fd1d0e47783df120110f63a1843c9b5b0264738442780f63b3c21345898b1207926d5c02d00f936a627f84ef0c59112e0dc8766888f112c22384a8884700fc775862b0812090c21183389b4f099c0744da3820610cc71f4da184ce05fa6aac06d11b9354e29083369a0b14fc0138d049aa314847654d038a7a009c6814d378736162a686c7150d4a01ea685c53f009a3416106807b1d42061a681c3cb1d2d2fd62a583850aed2d262ac819c849300d412481648eff113c76a47378e7a1cda3a4c52d02fd1c762768e5c8e3700f404746ad85fa386a354c0ad033d10de293817c884f1dc42b143c5806e14841e2824908471c5434a8164878b104419c421d8e2606740bf821d02f90efe16a820486ab018c1aa41a1807a05e20cfc3bf09220f12090c0351cd5046e10f8553034103fe10f877e817f36843cf4051884e108a017c0591e3d001e68d802f1692070c03080cd0a9a067410580ff07120e2c1ad8d8d1b460f3402a81210d52))) (q (ReplayFast.packedGroup 6 0x10e66408e6d185a1534291849d0946062476485f718f219cc472838518da116421c869091cb31e46408c2d093a128c632845f0e0e10ec5c848dd988e31040d38bd48d2319cc5da46178d22185a46cc52b03fa05f245bc0850ff522c660f841118c1016602c87fb00be30b202cc059001600e40174503859e12542de85bb0a5219aa0a1c135026e1404281802280b3050c0d187fb00c2016473d852300c6018402e86a7010a3bf23fdc0cd005d1a9e24e80f30946117c16b82e1044231a46088c65188e31e464086a7041a10ec559405998e201646234143834614ac0a1817c837f153c2ee414383fa129c24a83bd005e01740318c6918222fe46308c65079a1fea0a0c141028606fa42ac3630685212609a813702ae01bc0114813836e3c923fdc3ad06ba021459f47f99cda153424e84a300de3bec72e8e3f070a116236cc20d0a7e0f3c36c47e5818600ba3dac4db02951e9e1b48fbc8e33159419b450f8a1e06bc2af47178aba38943cf4711893a0b5c728470798d20f2c63246b198e20dbc63246ab944a283405d899a8d4f0f3c1e68ca88d2b01bc5a4464d988e06bc638451580ce033a1ecc3df07b10a562918547020509ee1d38702817f04d401480bf1b4e2fba001c3ad0005028e17082d70529000e1ae803307de1cc439980030d4e028a069c04b01a6044c03c869d04f6368a23bc2cf05ae0c8214ac2231f51073e013802d17fd06260e0857482c7068c2ba40bf8056009c5f9408b81162f741b98bd881170dec7d64077809e0d12018c5811d4900be0b18bf900ee31c4045802f18ba00c45ea8027036e0e0c091807f0d3e3b3c71a8771017e0cac6308c650a6e3a1205fcc610a2611747358e850e6a31f462385310a663204294860902ae3cbc63c403180ee31c4045802f18ba2fe417082cf08ee06240aa815703fe310462381cf006214540d98539017e15843f2876d014238d419b8c60831301dc638808b005e317423b818908c204d409b802306560e34630807718e2022c23b8bf9094e125463483bd075a20f20c4c03d007631846208c1f03660f1205fc1550f6a01660d48c40805f022c03b8c71026a00bc085810904f20a4414a8c471902193423b80590efa062439a804d0eda2f5471a80be8c9b128c230849d08aa0cac09a813708ee008c0aa8c410a2a06a40c4804d00a62f540658c10805f022c616802f0a87118409a8495094604dc630844b183e10ac20881150f4e1e94011444b826a125425180eb0d5603a2017cc2d011601dc6388163005e311c225847786ee3182225c0590a721df42b0876d0ee238d476780bf17aa046403f4059835206bc620803d17a900be6168c71005e00ec79980bf18c2307c640871106ee104408a843908ed00be0178c650ab231c43be8025185a118424e84a317aa0e0c08c8c6100b2116471f40599df6068c0dc807f18821a7c71a86d108ba0ce40b28c7d0812090c294864c805f00946168c710a6e0dac01780590e321c8471a86a5017e2f5408c8078817f00ec6308707183d022e03b8c7117f202fc045844b18ca14dc2a18bd5007a31846208361036606a462e8c4718d23ccc3cf8fb319021c2c6168e9100b210ec1a24543834606d40db836f035e310462e8c4700863bec60f8c81009e00947d98c2d0e2e1d4a225c08b017e009403b8c7117f2150c5ea81b5089631040218c1e8a87022c05f8c6d00ee31c401e8387188206a47268c468897068c0da81b7035e310462e8c4708961a346308c2d06f6044c63485430f3d022e03b8c71011631841b98c68822304d4227810a811701dc63880bf0efa00945fc84a7092a044401e803b18c2310460f8c69077a1e7c1d687150d2a059435880df124e022c4af46b19162022c46c411180ee31c405f802518da2fe45ea81110d6201ea3bec51318c11cd629a85608e1f05c40ff46b18d3e38d4630879f18d1044609a804f009a012c6328c47185a113c088829b18c231a464083ad0a6a389a346c04f009a012c6328c470ece30b22f7c1a3036e06d462e8da118810cee09a81370a0a3ada05fc07718e2058c1708135059e04dc19d802302aa055c27a850303fe31046238539035231a45fc84a7092a31841de8373017e17942dd433b98d201dc6388bf9094e12541958c61077a31941b983ad107a0e442fa879f0e1e1cd41d6837301960fbc1e68c1080ef129c09a8495026e01dc19d802318d20ef45fc8c61075a214a19dc2cf05c205540ff850302ae058c2918bf9094e127416b849518d231841de83ad0b7617dc63c82231ca2204c42a85cb1091048609a81371dfd021e1068c4680ef318403b8bf918d23a3c1d68c6918da13945b74077810e2f5403b81a318c22fe40b18c6906ea04841c28c65009e059e0b38e7b18f1059e1e585ef0e610486043816300ee068c29180cf0aee0b8416b81370a8e153411180c4810f058c03b81a3010e31b41c58c61007a3104290803b183e0b3c17081ff0a462fe46348e8f075a059c0af8bf518ca0d744af812101c22362090c523092a128c5a08adf085e188c76484f70b7d021e630803b183e2fe424a84a308c210442158c691d1e0eb41b88089168101de03b8c6d18c22fe40438bd506f231a41d6833b183e047c791812086770de401280431882354438a86a500fe01ec0918119009a31746168e49188d021e630807718da) (q (ReplayFast.packedGroup 6 0x3a320a0c017003200b46348c7500fa3194045804f004e148c02c82cf092a0f3403d8e970d3e13a429e8e35066e31e41d185810bee0d2a097c027017e02bc630802d18d231d4012807d18ca022c027805905c204d416b81370676050c03d869d0bc23a443bb8c4702ae008c0648c111d620f3463c87ed068217dc2ee84331dd2192a05fcc61005a01f4632808b00b232042a080bf01bb109c63c40bf80b201f4632804f18ea022c634802718c200b403280bf190215042c085f71d2e0f342ee821f182102fe6408541026a311c3aa8c2d02de10cc1a281090e4209e436e8ea880cb32042a0804f00f63a5c34e83cd1d223044032851e815f009c0578c61005a31a463a807d18ca022c027852300b2129c17082cf092a00bc5fc83bd0032005c03d83c3075a1a7c34e8c791c6a17842c085471e1e0cdc285816703fe14740e381bd18fa3174623860901023202057c07d00e60e3a045c36918d101f603e808b18c101f60578069065600944248c47009a009c02c8c7500fa31b41c2829518f20d0c36d80870d4501f6057806d185a046416b832b004a212417080690442311c02680270a9631d402c808700fa1a742f083431d5a31e2057c32b004a2124623804d004e016409a8137005e008c043815518c23104290808b015e31b405f80dd185a046403e869f1c6a1b446a98e8d0746073a06ecc6d18c205546208521005e037462e83c50846307a06ecc6d026a1254085844b1f32307c458811f0f4902fe013832b004a212409b8135004600bc630808b015e31b40aa8c410a42021c0398059092a128c3f481cd01ba108c60f842b017d03766368543185902be62382d705ba397c763838519020a8c616827f10550096630802501170dd46344025801600bc01f8c1f008231046308025004e016463a80dd18ca02bc0978c5d078a022c636804b1d8e30b2057c0dd18ca002c0178025004e016463a8c47015e31e468580c9182102be2a5800b015e00ba06ec00b005e00fc60f8041188231840128c75004e148c02c804f0116317409780dd188e31e40518759182104be0e08efb0871022e045811d1da21b4a088c0c9005d02be29185810bee02ba06ec5810bee151c057c0af0b02004400982cf092a11dc2ed40af8b6e02bc2dc40bf823e1b52045c5210491009e03980270116009c64a8375195d009e0138c70812705540208022804f31a401380bf0a0614540058041007e01640978bcd188231843be8c1f029e0c8c0648c11009201ec738869f18da38d43688e890672059408883a50752103412780e3048a039406e8c2d112a1a2404981408a2b009c2818515017e0cac42480590a7e1a7c71a853a8a2b02fc19588490a06009c02c81370162079c28a87510da63b3c29fc07b009a01240648c0e8a2b31d409b80b103fa3102281c0bf0656009c0398c75004a00b4015802910923114611852b08be07f40c0826703a502fe0138c75017e160402c8c7518ca013c29b808700f61a7c7678e350da21dc428a853b0efa157c2f285028a770e8c6348e8918c1145602c8c7503ce07f43a88c40839f079c05840bf80b2319463c853718ca1c1c74b8087805a3182013c059005e021c7da8067004e1ac405f8bf7189a31646818c4e817f3ed401380870d6231c40e7853900b202fc63284278e0e3a5a05fc02f008e016429c807b0d3a178479382791d220b5c032849d195230fc3aa8345197e10cc7288648804f02fc63a8581005e3ed40328067010e016428a87e5004e329462a8c3b0eaa06fc65c4027810e3ed428a802f008e016401386db1d9e073c03d402780b2021c7da80bf0a2a1f9463a8581005e019403381bf004e31346198ec11955009e0178fb500ca019c0238059084e009c03d869d1d22147e6168753190114563d38caf06de327a213cc0717e22fdc606836f0ea902fe2f2802f1f6a01940338087008e002c02c8515084e009c6038bf117ee0dbc29b8ea3017e2ff2213c059005e011c04385e50a2a31c42f2802f008e01641b784268a2b32946018c9f004e0e04213447781e2127416b867a8877144c19b434b81e216da043c02f00e6021a1a1c53f030e0834608408780d2033a02ccc750346021c02c864d0696117c017806f010e016432681a30696117c017806700d631946088343079a31a21a5cc71036a310202cc05917a90d0e043834b03461ac46168c6518e21a340da853718820d0c295845f0e4200bc5fc86a50016009c03c85ef0226307a1a5cc71036e3172043c1a30876117c017805917aa021c28a853a810f021c0d185230876117c017800b02fe011c24e82d71cf63c0477e8c790bca0d6c72882af0c920d2c3838bf918ca31a43988c60810f021c23b8c80810f01640d1843b08be2f54017806b00da019473d8c790a3e01d46088c65005e019416b806b05c208841e980871189147e63c802f008e311c5fc8c11041a02447888c6488ef11dc2a38c790ce6151c2a582d7093a19fc47244778876068c22f802f001610dc291817f0032055416e84a30a3e11da29dcc470356317228fc2690c223d942ba445f8082236221dc05917aa016446e8c41034606c462e8e7b08720b8416b8f2b1eaa3bea21cc2d7093a39ec7288c791cda30b40a7854d02ae148c16e84a319021fe421c853b0ce6319422f8c7d0c220c9421d86050a3e18dc43c857d0a15) (ReplayFast.packedGroup 6 0x136c189818d056228a4366879306420b2c166829f0d56088a514c2b1061e136c3da8149016603cc5148102989f39dc5394c4d860e1bd47058281028a060c622c0b3044128a616d8140843728a435e409b8436026a61fc22103060a02611c52b184530ee11d82e698670804020852702fd308e01e817e983f3a743da4c1183ae1b9a12ac6ed04a9303e17684b901ca04f201dc03b01d10d1e1838346981b1af43778252980f040426b82831eb60522601c6ef0d912ffe292862897fb075c37f4bf99c52095a3acc4bf05ea1d6406e4bf7840a0804020874897eb1b445f9ce9d030d0f0e2eb83c2944b3a045124bf189b60c3c0a44bef85fe188c261866e8f6b0c3c3da46d392061b4c5a94b6d8b2a2db24f9c0fd01f227ca5eec4ff09ee192a5ecc47d07fa390a5eacf7f0cf213745e6c5570c952d260ac8157044519fe26e867e96833d6c1404a2584e228940be4adf9c4205f2559c6350ce929c61fe847d14d713042144a6985ee3952251c65b094516262608e648137026c2c44405880a12a2533c6c914531adc0944a2584e214b413a499b83b2266a3f4c4d708ca1fa250bc5c30c01049636486b7024928360f282e683e7185c0f94a05860a0c3459a499b8b8e084a4afc61703d924d60d98db48eb31b0c3ac4927862a0c8247cc5290a4a17e2472c4a1092610aa46fc6bf0dc207c246cc1d90dc207b209bc3f709ae04da35ac6b50259225625c88d8836b06d46c88f5319c506d644a81af036a360a46cc0e1027922de35a813a91633ce419048af8cae0bf41fd8201092a09a433741f985fa096c0fc489599a206a466a487989f614042ed48558026008407547218e422cca424c2fd0c4216c4334482b8b5617ea3fcc77d0d911b5e17a86d68fdb15340ea47e987ee04da3f2c4dd1efd1e9e2c083fa8f4b0d84679478d85660c823bec6b702551dde31882288ed3382c36847598f1a19920fcc1f905cd1d565eb8c5f036e31ca3a9c2db03fd1cd607087348ea315d474985490cf11cd67a78f8c8e631bd435c47218556240a38fc1850556335a383cf591efa19e236dc35b0ac1144618d8510868b169c1a246d988ca384a36ac0f905051b4e2388ba28da3136c73c46c59efa38ec0cc806b08b51ac617f85a88d5718c42e186748d4f05a410146a38b1a19a2288c5d90bae1442348c09f027d16a62d4866c8d1f056c28a468d85a609c2344c65d03be0b9a326c6c50cc918de09a82371c19185e37086be8bdf11945d145cf89b239e22bec4c10775150e2c082008a830b6c16682e1096d14fe47c8101114d14ee4698b2b01f62742297c2390c2100d630b80348a3f1644536451d897612fc4b44515846e008a288c2fd1c1a387411c850a842739dc18582128a1f175430045038c2609da1d4c641075113c61118067044d07961cd839d03c912de70e8f0d05cd10de020843680cf019c38944a384720b9a23bc1010289112e312852e888313c4276864a87f70bf41fd443982e6080a030c0610331109e0ed82fd004a38440ff442381360792206c17104050fee10083c584b60b9a1e1c5d90a15081e12d8206875318ec28543a581f205121a5c5d71a6d0d1e08084d702910d1617e81730687076c100433b8b9e174c28542dd86ba1cc2090c3130241022e1b0808a80a7014c36c42958a72143a143c2f11f410a161b38eec849f0d8476e42498a221cd2122c04f10a908ce1ef8f9483fb135c7d341cf85da3cf20e1c32907f506760a982328313054c347418785e2053a06ec2f501b905be01b8d5282cf016c7654035806a237a049c52b012505960e48ed6829f12f47d24143896e038417a813c8283063475c413788820522097c4d701f60522090ce190641040e18b8ee8812b088c11380951e8d037625f813e817f16d433640af8636175433c4093808207f40c0408b805a144c3b485370a263afc016876d0ed638d4748833908ca01da041c287057e0a1202fcd1b1a3e069c660405d81f603f44e94027826a04dc0494025804a2f5402e87fb00c6009c02f8ca3193e0dc4645405f80be324c1b28c8e80bf0d7c1ae8cac80bb009c02c87fb093a128c031808500be020c22b88af1859009e02e802700c61fea013c02700bb00945ea40278ff60164045802705ae0184170805d044231946348c1106ce020c3554027804e31c2045c8b70115028e02d875881170e44013c025004e0e2c5ea40878a8a016c2f08eab030d01f62a68188804f31d4291807d1ec601f463a85231d1601f463a8523004a016417082d704462f546328c47004e021c0178039024215ca043cc6500b631e402e805f18220d0c61683d3041a1b6c4db871f068e03ec462407d804a31d42fb807d0a9a1524043802f17aa017402f86a71859021e012808680fb31d42fb802500b201f404580a318ca31a463c8c4718c2304402d835d0eb1022e5ea802f05c20b5c06381c3044e0672043c0cd17a901f663a8523004a2f54041857680cb06f422f40278a7a151462c402598ea009c291806518f2151c012810280cb021c03e8c650116016429e8426804b31a4012807d18ca022c013805918c200b4057854900ca0482057c0af004e3184016807d18ca022c02c80bf025e05046088067188e151406e8017003231d42918059059e12542c085f70a1603c430485b70b7231f41d181e703fa147462083371c62)))) (q (q (ReplayFast.packedGroup 6 0x1dc476788131862114c10540778a6213a401683ab066e1c5471a86a50eda158c6448ca700de01fc0918117196638cc61e400580022f5c04081bd18e602040dc8c5f038a318c63f804f0346196c32b852d04ca09bc03b80050d3e38d4313840901dd01de045802d06de14dc0278651023a2f2c6cd824f0eda1dac71a8e9101de10ec03b84b507ee10641cc84d30e6d099632d86571971082e32d86590aae0a6c32741c586de14dc04081b903460714513876b0ee23a447678077086601fc642811d022e3094618806b1d6907160d1836f009e00b478c8f1a8103020462441678cb619640b34081800202045eb41678aaa113432340ef8a260dec77c4081810203bc1c08c6a81df068c0408539009a318c2898561005a3c62040c081038e31ca068c3751961024632e82e305b219642a88e9f0442178a040c2d905a20c8202bc00117ad014e32e865b0656185a002c37b1b550006040800101de059c0408001038a06ec0d18063065600f432e82e3094a0b6432c8155019a032c110809d0046034402b800500a5015e1918373186a31446438c05182e015c1328151006602447664053989630046488c1519360244029416780020d6c0b3820b089e0d4a105c001010231bc1bb837d1921059e040800101df03bc6468373194103be1b08367192102060e48c72800307246398719038a06ec0d18000800b15442f140018bc2312462f853904ca30bc28b876d1c6a059c641827d01023aa46338001070e1dfa000cc6f18c6000401e8261000a1174610840918fe09bc07741678bc2317c28b876d1c6a09946178e910cba1294172849b092605546dc8c6f02ce319c195860d0a5614b46318c6b18ee0ccc63f41678cb2059c7548545041609e42198ee318f6028c0658c129b733a442f086591c1e114463381671d523a6c10582791dc631ec1e58c6a8e3306ec0e481a30ed631cc62485178a7215842898c628667145c20783ab066514661d585190e320fca395c72b0d86061a6cdc51306c23afa6c2c5390ac1127e260849f085d33a6070821b1129336e2d685fe933702ec4cd45118cb21442669c0f91cf20aa453345458a8a3a9a46fc15f11bd32b60c281011ab92c0e6568b029477057c1568d86836328ec58141ab8356334c67481a519b506ae6cd81b1035636126cdcd9b034e36e275cc1b11b2522c617c88b09d6f0c5417b83209d6304ec756c72f09cd397e17b8e5f06413aae17d86689d4b12b42658ef11f19081e17e82db040d3a8e36b8e9d02913a860e78e9d025d3a3617d85a886a3152c1a84d378b3a34da745c0bb1e812d26176813c88ef0c1c23b434b83c60d2a28ec4b10a39101e1768f9e847f08fc20340d385c200942c682cf040900ae0158d8c805300a406940959692025267ec2eb1edd33be677837319f93a1645e846914f93a062398f129b630bc409f4cdf99be069c6d84e7b899e134426589f89ce31aec0a14e6b8ab2142a67acde919de33d467e4e6585e204f2731c2ff0cdd397e16982c904e539760aa8e5c880315dc77e854b1f35039e20080e688cf08e42334df586f637b25f7c5ab17dd37a66f48df106c637d272ec159040133d61b08cf49bd30dbc1bd8de89c9b16340124e3181c204a24b3c4b3095e12b44b34e2786162a92712c2ff1f2219ba711cd8f1b66069c6704e19898a0eea11bc0ab0045039e11b80e696a314ac76a496d896212cc257896c88cf187428d442588ce11a42398b5088431094210497f896212cc256897e9c270bf479d4db5863218ec63843c59c8e0522131c2630789340632c82351a01338e6d388fd08c623da66ac5330abd06b60d68daf1b6a06dc66a41ad9c26338c0d68cdc9c2706bc0d58dc4969f11bc2398b4e8a2b387428a82e69c2322a423789ee88cf23f423388e08227359c67081131a79369e234846f173d368e28284fb0c95368674e83469b3f1414279862c91bf02842c988df030d36766ce86731b3d053e0508593029d354e0c28d569aa30c2c0974d1f83b20842685c15f1a6134167b8862f033d28ee51d82ad1201316624a8c5900b1300e7818d3a9683130c73a866a824b08bc06f8c031682069c0924c03845e0bb406f86d11806094a5a0c30f01f22d02681c2b911292d065a086d099af1ae40e74cc1845e327a305c2e70512088229dc53f0a750906120860a994b0c1c6524cbf8a46388a65cc52d0c5127ce29581808a7f27cc29f446595ea23342328afa980f0c1c6034caf826204cc48e4c4d81f23132559c309156525e606f8978995b28ec0af8a8099573c1c7b88668824b0c2426d80f9024a0522306c5550c1932a60718f8c994b1b2437c86d499470c1c1878b34993f076417586e68dab08bc15486d485df0bbc3324b6d89f23b8226fc2a904ad12a626f84a8848f1b7c373824703dd147e28f8b71150a164c5dd451f96da163c28f4b6d96da2a02305c60b0785325618082e6992707fc2c08c8f8a5616da634c2ed18d2303a645c59f0b620ea2640ce9d039d0a0e154828298f313042174c0d85da037c60681ce98eb2fdc3344c71847a0a7a203c4070c210906282802104812ace26a8ab298db1634309866492f3038c4bc40bf860202fa634c0e517f131962f0816698c303ec0944c5d8ae2180a62cc58d1ef1315617d866a94530c4415883208c2f152c285414f9ed6185c0a746ab861e) (q (ReplayFast.packedGroup 6 0x6bc3e342df8b2a0a1a16ec0e11d610a561968f88851b0a3427d84f306560a542b942d985b20f4c1e58d2085b336fc1e68d22853713ec279832b052b0e3c0468574851b0cac1c6827984f2211a13fc87f08e61eb213ec3131d2909e613c832b04fa0d7c1b88dd084fb09e41958dc906ca372a13cc2790656374a13ccdd506ba3732133c4f309f615ca132c0f901fa1f62127cde906da0e0c1bc8dea84930d7c1b58cf084570be472a420d85663ada105c41304a220820e2c37719ed06be1f287c283170dec3d2416781c2352a0a8c0b303f904761958faa822f045c42583e910bd045e1ef83e5109d034642983df10c9022e1c08513005a0cdc386806281030a3479840778b021614113406380920e0403d40579cb20c5c7d7405387d20f9459f404b9bae06cc6e14047806e0ce2014ca470d062912002cb590d062d5a000c07700c60004218827900de1564002805300e6011c16c82df00963b6c71f8397089e113423e8c3d054200a4613826701d9012e0aa807700c6022c296850d000210c402b800500a601cc635804b008e17cc63183ab022e38d43b68c7f01021d541498c830a6a1572040ca2304920e5c0b38c8280c7318c6358057008e014c03b800518e617cc08b8e350eda0a54624405798ee015c635800108be0714631405798c601dc0028c7300a600b40398077000a31ac03183970096011c2898e891c6a1db402b808102a2082c2f28cd48103144c02b80470102361462b408180ae01dc0238155011614b465e824902ce3782031c04b008e0004511805780ee0014029815518e631dc0d7852b00ad014e0298063000a319a031c06300ef014c633406380ee31cc5eb80d104160204068818b00c6082c65a81550cb619741958cbb0aa2142c2968cbd081e0474635804b075a2da2105c32b0cba196c0aa852b0a16154463d418b8656197432d81551932326c29585510a15034663180470a6631ac2f685130aba1db471a879f00020344040411d8002124c25088e511de10a2031c063007a00040c5407780ee2f5c6398c63007a000408e8063031504760aa811d011614b463f8155023a022c29684a1092610a463583ab00962da42078c6e823b31ac1d585f3007a1634195804b008e000432e865b092612840aa8c7b0aa2142c296811d18b6082c6298429081e180c5b3420b98b6018c24984a1070e1dd460e842f1ddd0476031853918fe0474637818b870e023a08ec3331c6a047203bcbd7008e31ac025818b0a5a17a42e1858d0926128463185fd18fe0eac5a2838700ee31ba0c5c03d18d617a42e1858d0096000416c865902aa022c0be8c630bfa15ec1d58b77155e172c5af411d8eda1e2203bc429081e2d9a029cc6b18c6012c32e865b02aa047402985270a8e142c03b8c770756214a03bc65d0cae17dc2db405398c600040c583ab075a014c65b845f1811014e631818b075a0004068811d18c6062c1d680770a6e0eac10585e5008e304c1e680528417012c0a88cb700ee082a0c5cc730096062c0a8811d067a011c00082e305a219641058077013e0814106803d15bd083663b83910be62d12105c65d05c60b6432c85db0bbe154c110418b823a318c02380010bca062c301845f1812082c5f68077800203fc5fd8c4900ee06bc0638bd68417144c29b8edf01dd062e63185e5008e062c63941b980aa0f3416e418b8a6e144c38b411d98f6012c63183cb023a062c0258c7702a3197432b8c8e823b012c631811d0bca0544631800108be06e40e2c3ad17f506e663183cb0002117c025865d0cae14ac2df81e70416144c02381c5066e38d40dc420b800630220e2c00108be00cc5fd41b98796011c39983ee82a3012c63185f9023b0f2c32e865b02aa149c08e85270796197432b81510b6e31dc0c5c3ab0bd22d7a0a8c0470ace2d3208ec8650a1503be02a83cd1b4901de03b8c628123159c048407798d6000403b83ab075a31dc068c45f17f502463f8850a8103033460540778096000451640539832326402a85131de9012e00084a509260ef422f83ba808f011c6338c6b06ba318a023c35b008e014c000804a808f011c0028c97008e0e04648405781163122029cbdb008f0cac32e82e3094a196c172849b05b2124c32c82df02aa0c8c029851306f6015c045860d0a1614c42a88077008e01b40348063069e2f44151822b179e2f4c5f58be704fe08340a88a9f15362a940c585c90c663c5203bc05306f60d6c1b98bdf00021c6a02bc05306ee0dec1ad852d0a5613b428983230ef61c74023806d00de018c5e88bd317c22f945f48bcf0a7202445f3857f041a015c0b38bea80af0544302827f09d61b740c54053800200140688be306b6012e031871a800b0554293805280030204000835b1db60012000cc6b00ae02040dc81bd0002068c0aa807701de0014045850d023a012c2f9855f0eda1dc471a8ecf022e32144098c308097325c61e802d0756012c7db411d80de1564719855900de1e02002c00518cd045e016874a81df03bc2958c7681df0014040815518ce022e32e865b065639aa03bc057000a02040dc81bd0cba196c0aa853100ee022c6538cb7065614ac285408b810206f40dc800500ae01dc29a80050cba1294172849b092605546338c8318ee0cac295860c80ef01dc2f98c7280ef068c03b8c85192e323429a8c9d0ac6) (ReplayFast.packedGroup 6 0x133c0f585e080fb024403e401981220a6c1c5809110fe087428084f30b7613ec00c801d05f63aac7bc84c30aea0fbc2da832106260312048c55301a2004c279811d02fa363443f801d0162008428085ff0b7e024442988070f9a15fc3d680a10e9e17b46894091802613cc08e817d1b1a0e2c048834f0afd0246284850109f613cc00c85050e26337c04845ed88de21b2068c0d110fd16d6009801d0162033a2a9c0210c010cde171833689370d9c1c08cea852b16fc2ff427f99be3632010c02110fd06ee6d781a91b89059e42987cd100e0a1c43240218042059c0dd8021052a154c26785b509360cac3d687cd0fc21614230827f08de211c436838d098617dc7bc458589ce145c3ae88271c160d3c2c245e98bd2212c1f3883e8bd30f7c1f1883c8b6b0a5406845538042059c449436186560f9c6eb8dcb06c237421a7c2f7069d148623782dc87df0acc6cf41d583020752197c4cf0a2d0a56010828d852a09960b381bb91261a0c446402189f613cc195832d051a21e432c802110fe06ec03e84c51c320ef42c685b5013e033401285391c2a137420981af0966201c17d82f10f5a120409f83910d7213a42ba8e0b07ca28a473c8830837721fc08b8020808f398433d402190f21964146802104ca011c2c6847f09ba009470a404784ca06ec43f8f97008d099643f821d004221fc14681bb07de1184262853909ce1d7c35d8853100e061c3e640878a0213cc2a985ba8043008443c8659051a01f419784c31c9a3de203ec21d10fd008643f848d03760084023c50109e616ec7bc821c8043140427d8879051a1374240835b004200640858409062a06ec279832b00260cb473e857d019a16e41c882fb0e9e17242ba8a29030201f40d18d8d04ca35bc6b98521008e1c2c0438d5a84cb137413287ac843b17a410e88848bd31a1c44141bd8166027c06741bb8bd20be40ed88790636196428084fb09e60cac2f681bb072215d42f980ad0192088403e81bd0b9216dc1a145f385f207fc0e383208377032c17c81db037517b617c81db0636196427d84f30ae6211c1af80cb037703340dd82208bd3140427d85dc843b1a1c44641bb89f613cc00c8013005e033c0ff81bb043917863e382f109663ab409f433780020802197c32d065e01442108336829f0bc40a745c985f60c822abc593050d154e26285b889a712cc28b426584ca20bc07d87d088fb0f943d144138fb60f943ea4401860e04de080813687df12cc25687c486bf0cac1af8f8f06c20dbe1b78cec86bf0cac6f3818b1be5092e44a80e10d69082e18d835e82ff3e2c143416787de092c279801302ce249c17c82f7030236340bf8483023a15fa0bfc3ef09e614140b3892705f6189c42a824b0802190c22e8ded1a9637f4209886c82cf0fbc42a824b004200641058e8d08fa059c0bf85570212170c2ea85531aee134c07c883682ff13ac6cf817e82cf21543d987950fae38440b3447d8a723a3424d83ef0496118423f84e709ba1d747c38e0b10ca1f8473b881884170fbc125897f0416118429c84e70ebe1eb444687cd1ce221b2105c3ef09e614143138855049610040bfc4f3002613ac32182b102fe11746c68ded1a96082c6fe440187de092c01080190212154c6ea43ef8a72092c32c84f3004200640098505065e0074200847d01d210bc21583ef0c5211840c08e8d1b1a126c05884e7005e1d7c70a86bb09ba120408e85e10b921f9c3db81870fd5178640e87f5030e1efa2e4c15f0f76101c3cc457f8fe2209c0af880688fb092c0108019003a13ac2ab81090baa03143f08865106e20643d680bb01f23462200c3150a72092c279832b00420064009801d091a12ac26184c10cfa3e1c33d85c3018a15fc17b84eb124e04246d182b31e9611f42008461011e180c27380cf0b1a1d743af809f1c161c942e487d504661f4a2e4c53909a6161673c88368aff14e42798021002614140748629085a1184273875d0ebe382c35d87e109a615fc73c830b1cee20b4097864310b115fe3de8407101d158e34c876309cd158613c8e768abb0b3449345598baa06340904557862a19f433c84dd1b45154e195832f08c2338c26e84568a73133426887d48a2f139c397840684f3391c273424b8a2e034429c86430f9a090c010801301d20a5427985050c52154c23f827908ba090c27985050c52008400980e9003204740bf87ad080e037c35e86b70576353469a8073049604b22a9c32f18f115161858ea08a73145c3e6886507c61eb41218021002603a406f8243108e20dc08e82a9056a34ea28bc517106e13ac41345178a72145c3e6453981a214b62d686a88a2f1eb429680d11d1a202417a85168a5b14b4068453181fa33a2296c2f10a2f1f84259832d09a239e436386bb112a04fc04f83bd098221b2286c2ab02be08bc60644eb855e3ada274c31506420a9426886b90d7a382c35b8e79105a190c157885908ba207c07d80df02510f661cc80bb07b1134e26887a10f3a1e8c250ce77073202ec1ef8f40893712cc25787c089271a34190445d8f5a11a443a4453860216ac3344295898a0a5221dcc0f1e9e1062214c1d9042702ec10943b787c20eda1f7c4f30a0a18a4316836b89860d962d58f7886bf175411343538b560d0a1a7c2af1c790cde261842e86670cb42da80ad1c5d0b960598146835f))) (q (ReplayFast.packedGroup 6 0x1fbc00882f91cba163401285850c1a055c0ac815b02aa00bc0668509063a0732306c15902aa3c24008434382be09620b6c16d0685182e7ac8f7d0ced18160b883ba8bfb12ec1cc848a897309a43a443c5826a0994069404b80963632048c31703b608840c98657060202441328135187502461808657062e076c0698e6701210db623183c482fb12e40be424986da09220c5c37303150fbe0ad83ee8bf317dc65f45f3807e18aa1dcc5251d750b8e16a82e281330ee404c433785a20cda2f8c0011885091e17582468bdb0c5c305424182b609022f5c31b17a907e600081f884c700041314333860e1b52171c2e30665140626e8e6f0a0213a22f4c4dd09d219ea2f3ca430d0a291a2f0c4dd0b6b0bec18a84f389e619f2181c301060516160ac815b0cb20c5417345098cae325221dc31b05cd0d4e2da8010860716ac72e427386020d4a077c3cd01dd03a61fb843a803f134473c401b81f233a200bc0cb03a1004600d8311060603a41898017003e0044159810902ae1fbc3ee88150f5209c60c280f91aad004600d8315005e03a40aa801b0592056c13882730c46004400f80ea86070c0c00d45078bee3652181c311106503a63ee80e900360c544148315062220ec3d882a901f2007c00b8109060503a600d80e906220c4c408880d002e007c084879b01f20c44189881105520c0e18e8d6281d3006c18880e910660c0c4118655026608bc64f880281d3006c363831110661b443d440b18bc617fa017c87b005e222200dc01b0cb202c4017887a8163006c32b8888805f1a0c447401b8022056400b815b003603a417d82e7004a00bc2c6866d016103a6401858501d2056400b815b0ff60b9a074c2f70b0a03a406684f50a0e055431485091a1e07ac6cb45858bc216122ddc1851ab1161607484f502ae0564283815b02aa0b9c19088dd0fde0acc3148c7d0a13198444440e9804a03a470e41a79b2e36dc0d38ce681d30bdc284831f104616ec00f801101d2179c0af85851a75179e0aa8d868bc30bdc2848823063e055c0aa85bb1b0e33740d38dae8b770ab43d445098b761fbc17b87c910f6208c04688430f521f7428483e310c116ee0ab81550fde0c7c0e645b582b2056c17c8e5d1c9a0b9a2ccc63505050d8e2cc83631a920dd46a2436386c60da46a345999992331c1ae8cca824b0ab409245858fe61e5c06f87b88b07134426d84d917290a0e11782828aff165c2bf8e51091a126471b82cd0b1515fe16482d51c6e12442c54553865a39a22a0c63f02cd0f861f08f488a7314e43a188e88a730f941f488e28a2b089c01882208a230924675450b84361b5a284c4d1096611cc28b450588fa1ae2280c1e31a6d13ee2928e3889e70f4c33d44e98c7e18e40f844b78b860062048c1db1c8a088470d809103fd124e533814888fb382c73b445d9d1639da21dc4b901ca10ea209c0fb0fd10fbe2a4860f03e10f4e2a78e370b0203c21e2c3f7099610fa1e1c4d1078a139a1d0c64b1a02191a04cc58301320e82009c0131c490eee009868e8753004c28a438d80262d021b3c01319150d8600983c286bf004c288433b802612da199c0130a810cb600983a88657004c7b4409580260252018c01300610b760098f6685b3004c19d429b80263e4a146c0130b31099e0098f9084cb004c7b0423780263aba10ec0131ce903c600980f083e3004c28540238026008a0ddc2f7092503be1b38d1d01dd06be0d78d2d079a37e20d7c3cb079e34aa0d2ca4914ae02ec4d3417d81c204ea0b3c3150cfd058e16d82cd04e104760af81f0822f004c05382368123004c2958030804f004c013802e80a7003c761402b87460f9c1ef80531695008639e8726803b1d3c23f4013822e004c43f802100560ccc00e867d0fc2214c29c84dd095e1f3422e85850f59007643f80910039045e048801310fe045c199802a81a30c542e440a3862615ea048c87f0056004c01080878b5617fa03ec2f1112901966e38eb919c9013e187812e806f1e0c0dd81a5126900ae132821c803b220c342889280330c5433c4013900e004c00c88828027004c43f801d0d0e1ebc262847d0055007600e80130bca01f443f83e5013e17940d7841309660bc4343813f10ce0bec34284e910d1007600985e500fa027c00e887f065600ac06684ab098213141c7853908c21a1c3e782dd10dd00ae2f28013065a0eec03e801d06b60e8c010832b019a03241c880370056376a01bc32b003a0e4427d84f302c500ae04380651b1a00dc0158ced19863b9c0b7402b8a7a3634027802b1d2e01ec1e9869f1a4e38d40b740378656379c6798d2902de00dc0248d0c810f0cac6e880210122021c66180a319b1021e0168086812336ec0518d26810f013c29e8e9700f6171c16c8c650d390076423801909f613cc0438573003a0d7a043c0130032033403ec32d077a021c0cf401d90fe0f8c1f5885e8033004c146887e802721fc00985e910fe059c00e858d0042179c00e8013004216342fc801910fe0d84427401d8b1a00842ff801304cd00663fb883d0b262102009c4f30656004c0688019072200746c6808d02f9007600c850109e602442dd80d10042004c00e80b100fa38046ff8d150bd6213c3ff80a10f8d01f6010807d0a0213cc04885bb1ef2123433e80d1065600641c6846110fe375c2f888870ffe) (q (ReplayFast.packedGroup 6 0xd9a202c5270ae504d609a84048d53077c102443b8cb2076c21d410786be0252082c107020a008a2d9c4d113b116862d985a102a901c60388f1f07210dbe7c7818b06de379a201c4030c211a962d58e1a8d3b24342378ba88d272e0c23788f0847708ec284445b867a116a347c18505011a367ac8f7d02cd19fe50086778d0e27fa32eca030c671a0c500462b91fa101c57f460f8102154c13382228953026425445e9853602ba2f0c6310645172e5d78685176916d66718bac8b37099c2ff458b8c62020a2bfc5b10b3e055214bc2970c1e2f321ebc3d7176d15d6176813e8ac7134426689e08aa7196c733402180421a4a004c021001114067058e7711d913fe0c681030196074a27cce3f072113865648e77171907062c680250a460be411581db1d66028c2cd81c10a9a019c0aa865b01011246183848581f20384751446d897e073a1d0c4a3074111163418bb4885712cc4c3441f9d3a101a20ec4d9171110563438bae87c303e41e143db8c620cca1ebc683176501061468040876b1524300432989b2171c05d8e771ca60f82193c2ad02be3672192c4cf07be0e6473b80bb0b963d02191cca51cf100863e5887d09660c9c19480211122133c09886550e061ce431986c3064a0f6c74688510646061c402836508a6130c309886b0bc21052010c3b50b860c9417d80210f9621f4259831507ae220428085d10b9a21441ab838d10c616d42a943d7862a0ed4192802110fa1f7c26883d709f213fc1ab838d10d616d4439841d083e315441a829b021d0ed601083b508560f6c18a8019071a0d8431887df10e6111441a442b864a21f43e58e8d085619f424683651ef216344288863050e2012215c7cb10fa12cc0988329064e224432a84cf0c661c0c3618739064a3a3442883b50f9621f425983230652061c402836508a620ac261861310d6107420a846d0ace21121dac32510fa1f2c1da83db0cfa006424684dd17ba3de416e858d0b3a10ac42888630aae2012215c87d0f96213442e82870ff90f6e448857510f90ed627b84ff064a21f474682650afe3aac7bc86130922130c2c581df08560ed426783da8857178443e43db8f9621f4259813106460ca419383b50caa1c0c242886a876b1f2c43e84b306460ca442b8871101610547a78186864b138443e867710c613343e584b302620c942e6867d00321374318888b0ca621cc2f483b4864b00842708315071a21f433b8863099a1f2c259813106520c9c21584e5064a194c24588730d9e0ed43ef86311cee02bc40b43258cee218c27085630b86175440d87e310fa1334192832707b5158e01084e1062a0e3443b887d0856139443184cd06c21f8c20f8838885710ac270c88b10fa1a0c448442b90fa218c26680210f9612cc0988329064a0c9c18a838d1116194c382848b10e61a6436783d50fbe170c1a3836110690d5e17d832a804321f401084e509de13b43e584b306460c9c1ab82fb065621ac20e8eab0b1a16c42d788050c56214220ec7cb10fa12cc30981f1083a20921abc87d0042139427084610f9612cc0988329064a0c9c44588630ca61a0c1ab87051122036c34c83d50b8619f424b848d09ba10ac2da40218f9621f4259813106520c9c32e802110c6133444586531de5008601084ef09da0bec327832b03e2158c435402189de13b433b82fb065621ac0108eab03e2158e2b18824804313bc33b84ed05f60cac435865d0f9616c42d7880510a2028401080e10f5519de43e888b0d0e220232ec65d10c5199e29286028cbb21f41f283df07c6220442885a5108a19462b586028c9f168c75546478986055c33346338f9621f4259813106520c9c32a84cf091518ae39583b2888b21f42658329064a11121edce7701760f6a2b1c87d0f96303c07286bd0e7a158a313c2af14d10d5e3e5813106520c9c1ab4623898619ac33382cb0b5e167414d83610a360b6220ec41d0e7e1b0c6074617880614ba306c5cd0afd10763e583230652039420e43db9ca60f6a222c101068e39cc22245e988d21eaa2f0c7ab08de21aa2dac87308c621aa2bac6851101158e1918329095a105a1ebc2d9102e218c1f283d68a8317442a04553899a0f7c19283270ac60f52280c5a9110112d626184e8887b0614041402186460ca41938020876b0ca4192843c804312d41da8021082d0f5e18583d686af1b5c25f8356887b140421e43d781760f5a242c73908290f5e192832709b20f5c0a5443f81f2142a20fc329064a040421f87470d9e0d1a20dc41b090a107a020c1db059608ec1008e1b0082008a141c1cf0e620a0a280c32706521c0227ecb05174618545df44f5862e0ac47c144f3862a0bec26284f281230c6c2bd4011802202421e2c011078913ce00884f289d300442da43d3802217821c6c0110bd10d9e008850086c300442a94353802213a2196c01107a5045e008811680270044009432b80220e3216ec01106cd0b66008836085370044196429980220caa146c01105b9099e00882d884cb004414d421d80220a320f8c01104cd0566008826482af004410e40f1802203c20aac01103e1008e0088022805f0a643354011802200bc32b8159034613f427a815702aa0d4c18e8575006d0c0e2e58428802300bc18180108b0b0324110402f80220be40ac8e5d0b1a01642c2802e82b7045408f8ccc82b3) (ReplayFast.packedGroup 6 0x2a22225c06100a203ac26e83150cf618c4321871d07b2112c17b84d1167239e407c86c906421be415282b301060614020444b85ee13443438b371cf203e436483210df20a941598083030a290a1ecc4d105c22c341918b3885c313443438b3706462c2a075cbc70d0e2f22028c0eb00a228042ca89e7050e2482028c0eb0cba137433e877507b20bdc49382b3033226944d986590b4e05cc21c82011b5a033417086030a4a15ac70987ad1c46014424143d987b21ebc4d943d98c861972075c0eb0a9a137433e85c311e204d626884a081d70184075879908960bdc268847d09ba0c5433e867b124e04d42e18631054a0acc36386cb0d921aec34c86f9030e257407c8083030a0f64494447d89a22cec4cb845d97e639e2225c7990ee2134426e83150cfa19ec2e18631026a1b1c36586bb0d32061c4ae832307b2254209ac4d10bf903ae030879901d6153426e867d0eea22f417c87af0b4e05cc21c8927019a0acc3018199116a15ac23e827e81d701843cc87c108ba112c26386070cb2137418a867d0eea19ec2d38173087202a46d68603026a03aa303c4d1132e2cec73c86c70d762f240a18ba888bb0bdc2688a63151a39e407c84dd062a19ec49386c90c620a9415986f901060614504444b8616134422e899709ba19f43ba85c30896257473c80f90d9618b434c83d912c11176268845d09ba19f43ba85a702e6189421c8e13013e036c09d86b91c1617f673b87ba88bb0c2c59d80f90c5a134473c86c70f0e1c94367824317920bd475186a7173600d609983990bfa11742e185ff0b1a19947ae860700691f063cc877109a2137418a867b0f5e18c4531832314b91ebe26e87af0cf91e66321834f0a9a1dc64cb86338c662c3a36ec4d30d4f0f7c5cd4633839e1e6435c406180c21a145ba863300c2277c36e84e50e2e1a9c53789df06062d82353cb6911d6133c22985ab12d617fc30180e10a8e1dc458c86d101f21b1c36486bb0d6e334c0be812915d2027c15586a714591dc6338834f1b52178a36ec0610c66277c47584cf0e2e2da423784e70dba1d7238bc9df11d61d3c574896b080e1ae436ece0b1cee2d82319c68300c22de2316c3e70db90186030868513fe0c945cb454388de134a23ec3e707be236a197ce9d0da10c36155843c80c30184454832511e105fe19783c3069e03e459c406180c205c626786331242279c1ef817f1c2227bc26985210e2e271c4d9809f0b56080c35381710ee105fe17d836b098605fc4d9426f8b1a0a1a030c30d099e1a0c3388325173225dc17d87c10d262e0c070847d07ce2d340308a7503b202840c382f10d721afc70586e10da22c841a78a2915e228c40af81ec80c30bec22985ab0bfe180c5b685710a8e14943168a310bc60d3c2a18b2100c209a413782ab030a34e223ec4d308fa0d3c57847c185f61d3c1b584c315e229d471b840705da02842c686bf0dc23daa3dfc4b3095625b41e9896e8f7b2dec3218b188f772e6c4f388f11cf2190c59047b9917a11bc53b47b7899a133c4f447b3952e101c4a547138e2622b236ac6d511891ebe3d787748f63270448d8407114510e62d384388f5f0be42d38927056a15b430147ad93ae11cc45447ab9286061c52547558eaa231a11bc9ab030e246a0bac1590afe081410181df046e05d40aa47a98ace18023d3c8f3119239dc45547a5928a061c52645df969e3a0447045dd8452177c2ee81691b511e8e2378ac112fa29dc0a78ba48e932274484814f117917f632985fc8b330f7c3a4444b8b4e112a26fc2ed09bd0c2618485988d4b0c04352466988d23a922ccc0fd0b3114be30682ff0f3607c424786690b4609941a9852e8f430f7c478479d81be3a8a3cdc2ff03e219aa3ccce0b1cee2e6a23ec4d10786139c07c875d08fa2c823cbcb3700d62e9228bc9210a2e271a3cac46f07851e2642483528a4312bc290478383be0e32290c0a10a411b1617f86210cd1009e0ed80268c17129c2be419989ba190c305406b88de0f82030c6950d8a3ddc0308199090601ac038478183f209a4334477f8c7a31c22eec5430bb91dee486868512111dd62e6873e8a9b242c341890c8337066c7ac854d0bf51dc617c85ab08a6081410182d509720c823b5c9ff0d0a280a3b1cad50d062b4a19bc28d066d1d562398aa88e972c3c60689968e9313347a447478ada0552197c995161a0cbc5e4474396aa1a1c5ab43fb866e0be41fd83208bbf0be42ef8659062a0c8411482b503be1e9a39fc31507191ce63418b788e6f2e6c3418b988e6311bc5b4472f88e600122a1c1df0a851cae34e8683121611bc5d342298bbe06fc114472795a61a1c568471d92121a1c485471b9c6e19a42618348847b2e9c3438ba48083290c3438a44804f064c020802705cd010611e819500811c6613181fe81d713ec0758e128e2f12cc29047139332007c50546a99dee1aa20b1c16902c6385a354c6a90bb916de102852b0b6d10160e98405039906a66c78db303523772386cc33040911566aa845480ef0c4c0ed82f91c5a14ac03b85b68a57081429581fe8e0b154c2d046d59cf22a6a1d9c399095e1c2436a83b289bf08bc06f84de86ef0e0c1bb8cec8dbb11cc1e146d5813e387a361c4dd1f0d167e26e859f0b620d7c1a98e6e889705cc2b5844a8aab15542a483948d6b1314009457385b2))))) (q (q (q (ReplayFast.packedGroup 6 0x2c2c56d84dd096a0fa407c83070f2a2bda05bc1db06260bec19082a50c860d3c00880c3019204440ff850902ba08b43a5406f86260bec19082a5095e1a1405b8b370d560d3c0378a43161607dc54482ed01be1afc35e80a102be1b843778716816f1b4407c86c70d921aec35b81cf16161d3c5d2846f1c6101be1a78011161602cc60f84068057134418985dd01d613747bf86430cf6175c318835307b200ac25081870d72382c73c8b3880570bdc2ee80eb0cb20c4c0ed852b02e618dc05480a501920334100802304fa148c037839100560dbc5ab402189a212bc3618021016e0bec0e38e55054a03de17d845d151a0ec41a78a2905e2028435f86bd161e291c37086ef01be057c351874a816f1b0c5e4402189a205fc17d81c7004202dc3a780f707be29d40c386b91c16045673c8b2081ef0c3c26884af01ee061c29086b90ed22c9a07bc7b907c102de26884af03ee1ae47058e7914c602dc1ef8b20816f13447058e790a422c9c2618e3704de2c82010c1c705f6395415284d1095e1aac1a781f70d721afc35e86bb1c161b84377875f17e203dc07a828909ce11bc08a802105e2028413982870b1a3aac7bc8613098628cc1a18af68043382c3da80b305f6071c1a786ab1956395432b830f0caa04cc21988011412297462c82ed0bda363453a81d702c20e6405b86ff0e06008411881c2851312bc0fb86bd0dde1afc37083df14ea0284139c2f115e21eec51841f7839e061c52e41c785f6395418981db08a609cc2d5867717ee071c301417f861e1b0c26884af17320e641ef817f08c21cbc39581f71516061c14386b90b1a382c39686030bfe39e45f8856b0b86099c59c80f307aa18f422d41f787fa0c3c2688313095e076c115828916721b4436386cd0d761e4c0e78b0d068a0acc0fb84f10b86099c33a861d0c62185a144c1db05f20c4c30780c904fa064c149828905220f146ec8458884f18dc457858d0b62009421384a302b2030c28a470d96760fec56d46a5839e061c4d346778b5622ba1d8c34f076110b61a78b108767004406486a48763073c0c38a5e85c303e4183879c8467014418984af04660ec426e86870cee3dfc321867b132613442eb8b370c620d4c70280f9060e0b843cb8ea30786189406d846108590ec6119865f0d0603aa119c0510d86197c0288683132e19741198a8d0b2a0a1c39b423389a21a0c32f8313095e0be4115873707be1eac230872b04660d3c59d8e7901f20c1c3638ea30d761c9406d80dd0766027c1d888e5084d08ce25783df0f561cbc230822b03b60be42688313161e101c35c86bf1c161ca473c8b3b1452183c04f80cd04660e5c2c6870c8f57134427384d30eba2c3c705834f1cf22cea3d1c3e913c9183e0ed877901a614ac000860e8eab0c140c28d1e8e271a144c946338d0617763428bc487cf235411788ce80a3014455880510c661d5446383e709ba12d432185dd0f561e8c4de84af09a21c4c27347ab8eaa01441ef83e9156d1d561f3844b0c650f9e31980510e4e0f9c5698ab9129a0b7c52947138eba1d7c70586bb1cf21eaa1f3c64309ba19f43ba84af062a19ec31f863905f21ebc21c828d02e6249c066860305663cac2b5875507ce09fc38984cd141d0f9e1f383df154d1c4e273827f0eba382c389463380a22ac425780510c661f06568868515a918ce028876305f62b54463894d137a18cc52980a1030e0bc435c86bf0d7a382c37086ef0da22a8c1888a29069e0c8450a8a99054a1eee0af80df0e2f094c351c259058a184c35181f48c670c3c26788c706d62b04237863307be2ae2319c3c309a603e454c834f154502c625784b312d501460588051095e1c5c4b340b192da0142030c653198101460308051016218cc22587bd11d60c144ef87a789ba12d407c87310d4f0f0c7018b748c6701845bd80b18d4e2484353863300a202c44ff814f0bba26ca353c63309ba19f42e180510c8612d4058830b026a1a9c3a4878987d225d23a4c95d12fa01ac44e46a78c66137433e85c3026a134405880510d4e0fa432185dd1512061c35c8e0b163e39e448446a789ba12d435383fb0e920c2c3218797029e1e8c1f0c3e114c50fee26e83150cf618fc31c83d3092a1e242bf81df07f51a9e32184dd096a17743a4830b09a21e5c0a787a309a629722eec4dd062a19ec31f863907a6125433e8643096a0bec2bf85dd1d5518ce0308a0301620144030899706161dec319874f069e1a7459d80f907860fa45e346338c661dea058c0510162112e26e867d0eea168c333864e81630184501805100c202c435387a7089623023d3c4d106d61a7447987a707be09e2353c6b91c161e9a058c061132e1344028806101621a9c1a7845d9676117454646a789a21a9c3dd8a5f08ba2b723ddc4d1039e1ae47058e771cf22c8a353cb0f05f628a40e786bf0dc20bb45238a8d02be076405081ec81630c2c028806106d6114c2d5869d01621eec07c86a707851eee1a78b3a8f5b2be41a4c0e1092502c61a48da901611e665bc87718d0e2dd2028c05100c22dec26e83150c8619ec47586310c5b25ac5b08b1913be39dc18280f905061b2457486f905ee0c8415282b3010606145164607830e02840f945fd85e61654329818701421ae435f87590dfe1b84790444b830e2282028c051089619fa250ca8b0d0e) (q (ReplayFast.packedGroup 6 0xc9423483cf07be25dc4f380fb15e2037c2a2850b15750f3e23484cb09ce1d743af8e0b0d760f3c2478e7707af2a640e7894c879f11a426589770f62134c097830b15250c964fb84571d3a1382184c0fd0c6a1b6212ac1d903dd03de27383c30ebe0afc12a40e380a2038c19283f5061239ec1928997095e0bec501845d01ee0c44720430980a211a473d832506121d3c1a7847f046a017432483cf1b02013c31a83e10d8d0c2623484af0816139c1ef897705f612bc0fb86b90d7e1af470586f50dc21bbc02789b3138e0bc405080df0612274c1888a29064200ac15283d688171d743af8e0b0d76013c24743f5976a0bec2578a7d13ee26140c380a10d721afc35e8e0b0dc21bbc3688b2d145228dc18882f105f60d3c1908aff054a057c06f83d7981a0964162861303ea163475543b3932a1a0c4cb432584de05c473d865d064a0ecc1a7847c87671a0c0278bf313290c9623484af064a265c36e8b0e864b1a0c18789951d422c320b8c44507ad038e2168051064a0d94261805108fe338c0b88a030b56014473d84af01f6038c0868d7b038e1774705875d09ce0eac6b840e381f60d94261830107660c441a78321054a0fd44c0894f12b20c2c071849287eb03ec1fa82b7061633a456143f581f63a843d6417182e2114c3098365098616ac02786c70d9a1e4c2ff85c31566102c1a783f48817013c363873b095e102c4be8ca912ad102e02786c7061e12bc75083a715ed0c961b284c319c639ec25781c7064a26244fc8acb0616102c1e184d301f22c041a78b30864b27dc5648325171910b6028842c8bbb39e4713812e885b17744ca865d0bba0f5c07d84691cf612bc21683df0e6d10b61e184d3061e0c1c2168b3c8bbb197422286830e6e11a425783df0f56265a2e9c60d0bd2168c71b45b38e9e26b22cfc91f04f627b2271c3df09c508d617b810d00a608d41578a291449166630984c318a9150e1ef8788857b0c1415e45218cb20c6c31b81db05fa082c7ab80c1078a056438783a889e309ec4e644e387d22e2a0f8c45306ca18340f8848d0ba219f214bc1db05f20c5432c85d501221c4433c82970875133e17c81db044217b40c983c484f704c41fb889502fa038413d448f9242073c4e3445b8c26315222cca9301be251222bc62b1309102e1ef8b9087eb2fbc1f0c95d074e2c9a15ec2ab0d1d09ee20b82bd04f50e9e39d86bb08d212bc1fb80e102fa3e741d3841687b311a463043d5953e39e44dc43cf940601744e986351b010f2626685b28763057c2c88d9280a3014401088ea80a30ec401089df00421efc02887710f7a0c1c5bd87a716f10ec6028802106931a145ba4051804223ac010834900a21b0c5bd4349899e0d2402880210762138c272868313be25ac5bc8b1905f6071c73c80f91caa29bc36382a505e21aec67482910e9e2da21d8c051069e133c32a834906260084271868312d62de44ef829115d22d8409882ed01be195c17d81c7061e1aac35c86bd07c639545378a2d1c161e3c3778b47054a31640af87b504b2094c11883cf0792184c11686750e06193c19d863107ea18421a4c02111d60144361802116f602c4267868316f2277c0e3830f14de0d2458c8e7901f21b1c1e186bb0e621d3c1484349838e0bec1a786ab15d228b4655834582be36321a1c919039e26fa148c96b039e2ba2037c08d019d00860378021115101be1a18291004214e402884dd09a212bc38e86430fca01bc1e984b50b86123c17286b90d76382c396875f09ce1184349839907aa0cf422b80f302920c1c46a434380a21b0c148c021121a00843bd802100a20a4425784d106861954099854d117a227417280a10d721afc39488f107320f7c14387090e06139c2c6840b1ef2130c47b43438ebe1aec172c8bd030e2272148c1c70a990a261598e5484e72a343428a8881d718cc075426f951a1a0c545423381e60b920c8c74f06ae06540c882b48463174c3d4416d87be1e8a0b0c0c10186008a013c001004d041e0c38a8880df0c6c26e8f7f0bae0e3433d86390bb2195c0ed830100de15fc0b68c7480df0c0418d81db0c6e01bc24a802501a616340548e090cde02540b9861b05b101be18d81db0b3e1ab470480a902e6041a015c9a502be26ca010c051004200ac33f806f1406137425a8e1113fe248436089e71c0a155c26989b307f6271a037c6710ed500ae36181711405008611984af00a200840158713132e1374321897707be1c4c4cb899512ba12d4183874880571b0c4ca899705f639540e384d1062612bc49f802b12ba1b44705875d00de1d3c4be846f12ee02de1ef84e680df0c3c4ae80f90da21b2437c86cb0d321b3432a82a509a204cc4ab82eb064608bc33982c70502075c0c18977044202cc2cc402b838e24fc17d86ab069e32ac497895702be25dc1ef8d8c804308cc0288021005601bc05b816080370bc400d417f8eba382c73c8b3682c313440288313095e08c40bf845d02c2137425a867d0cf6175c1a98e050d8a163413784e70f720a1c349426f8eba1d7c70586bb1cf2061c531423185f6190c1a78a29178e2c3c54688df148d02de05b8050838703e41838348816f01bc26884af016e05fc38681611cf20fec3a78e0b178e1a743ae83e909cd05fe26884070d72382c73c8b3b166e137425a83e90a862c9a0b0c4af161e) (ReplayFast.packedGroup 6 0x11a432a83a7009e1b1c36486cf16d21aec39d869707ee03840be836d00fa122c20b83c7000506965bd830f02db3a8457441298e722dea083c051006a2daa07bc713132d01de15586c90df210f201ac1a5006a01dc028832501ee041c49083e9095e04a4265846909ce1d743af86bb0e761a940c3827b0b6504a64d7855713c1041e0b689f481ef014419284af09a20d1423480fb01ee0fa427383c30ebe1d8416082b7060e1aec36f86ed0d6e0bec083895d127e164c514892f01a20d3c152895703de04a41288cfc820f12bc0c381f7112a0f5a07bc051064a0d1407b83df09a2150c1cc834f075e1b1c35d810687330f3c0bfc2a501a103de07d846909a204cc17d84af09ce0f0c3ae817f056e0b0c220893d12ee0e6438183f7145225ec068834f125a130c152895502be03da220c4af09ce1d7c35d8441112a061c1ebc74f14ed0d160288325068a29f44c2855717190d1626884af130629ec76981870d761d7c27184e6864b12bc19289f7099611a40b683e909ce1d743af86bb0e760d143a7892104f627ba1a2c469095e132c28b416d82da247c23484cb095e139c269875d0ebe271435d873b0e9e167a192c0d1054a12bc268832508d203ec1a283e909ce0f0c3ae875f056e0c2c1838e0b0d7607f405983d708ae1d3c22cc95d19d22c9a22bc95d09a62b6a1ebc2af00220f5a1a2c4af01a20c941a280fb08d20a942a183cf0e9e0abc23f8445821a359a1e7c3df079e1af435b83d901be2bba1a2c0fb08d2134427383c30eba1d7c18583071c161aec0fe80b3166e0abc00887b2864b12bc1a283e90649107e20f801e864b13444c28325165a007c18380f90d8e0f0c35d8da70e9e18aa192c98501a20abc57f84d31b4e130c62a8f79064a187c30c82dd85ba0b6400c43459da6260c25784e309a2139c269875d15fa382c1a78e79165901de01a81a500ee01441a28236888312bc273875f0d76134c0c38a5a868b128433f8e0501f611a426584af09ce0f0c3af83070d76061c4ae834f068a0f563438994879f0fa41ef84af0a86073c57743af9cf22c7a03bc051046e0c5432c8e0500ed0d1635d8993039e2c2a03bc67f01f611a426584af0786139c15b830b060e1d743af87271c161aec11581fd0166133c03b869112b908de20a8bb2834b014401a80eb046e39ec0d285cb075e0fa45e3876b07d20d121d7c4af075e139c3af86bb132e061c13943af895e1dac1d3c0fb061e0f0a0d2c0350ed6014401a80eb046e069402880eb07d2172c1a28bc68437037c10d4345809e1b1c18784af13260e9c7508ba50e9e2c2a11bc4690b95069673d85cb0ed612bc07d84e707861d74185830f060e382c0fe80b3167600443e040e38b2a0bcc30340b785f2249a01ac0e3034a02dc028810d062a0bdc49382a5056600d411b860d0e9e11fc1e78469099612bc383834507be139c3ae875f0ec2382c35d873b0d6e0ebc1ea80fd1acd0f562788916875f0d1c73b83d9153a03844a1434588d20d144e589b7133e03f40c28d5c868b11a407d8d66846f00d4028834505ee249c1598315021a1c1c11b89e7137a26944e983df030a03f46ad423788d212bc07d823707be0f0c1858307154508de07d846909960acc15282f7095e25dc11b8b21060e39e424986c70d92036c35d87870df22ae40c384af17320bd406e8a3114ea027c1d78185057a034c6af8665045a07e4281423789ce0f0c3ae830b1c161b5201ac2f7124e0acc18a824300a200d4306874f19c611fc11b83cf9f0e1754057848d076a1e6a11bc2a50e0e08dc4e789e1137226841ef81851b7908de2b184af079e0f7c13c8236879f25c458d81c316f900d60288563171a27dc01a8345852e0f3a01ac3df095e08dc3638e0b0d9e1aec39287870eba139c2398bb3130a2b2417a80350dad08de73b83d4816f06940718051016e0344205832508d2132c15284af068a0f7c273875d0ebe382c35d8237091d0d164f3897701f611041838e791d42124c36380e10d762bac1b5834488832b5c2a28a9a8817034417d860d1f0e1754057848d056a03c41f0c5690c0108de23484cb1cf239dc54784d3128502de02880b707c208dc1e7c5d5015e0a565ee8441052908de23484cb095e0f3c1ef897713ce2bc406f854519a62a6a05bc3e1016d06960718051069e0692105c3df0ac1069610582fb01a228a415283f50816132c234842d195606941ef82370f4a26dc22c86bd0d6e0f6211bc445046e27044cf89ab12361afc17680a102be2362222c0fb061604bc24986c70d761b7c1a28937125225440af81d905d607bc1d781ec868b037c0c38a56834b11a426580d1054a12bc273875d0ebe382c35d844507320d140d286a51225069623484af0996139c3af86bb0eba382c09980fb025e07f415b82c30e060fdc22b8941030e069222bc4d31266251c492815f098603de22d80f6868b39dc3528915121e0d1448844458ebe1aec3ae8e0b0f4a35443d8442d8c1a0d942d58453021e199c14d440b864a0fd617d8f87091a174a105c4af07c202dc1fa83df12ee279c57881cf01be151435c86bd1c161adc0fe83d901660a944938ab9059a082a1fac46909960f3c27385d50eba1d7c70586bb091e07f405982df84161d6c2ae40b7895e158c5c684570d761d7c05b8e8517660b7c4c243e1895e0be414b8927054a))) (q (ReplayFast.packedGroup 6 0x17441f082b483ef3a340fb8bc11206263414186b91c161b444fe41f781da32bc746890301a2102c152844b131a14fc08682f1050607dc34d822f159a25e40ec830518360b1a128c11d166507de57a88cd15f6119429841919322061c5b941738baa03c41da80ae823b02c417d8a291956240c08e8a83160a0bec1888321054a3a34175817302be07dc2618f790cd614a42cb86130c320d5c0c88267044a032c13f823104a2037c12c86f30d36061c5b7425192d225cc1ee896283ef05cc0af82eb05f60c4419082a51d1a25e44c682830d7e1af437086ef04a6096416286131d5616340fa80a116dd05ce17d8a291479047605882fb1d1a240c5148cab023a296452789b114da24ec25e8251039d0476746811d152a254c4e1817315cd047617d831106420a9474682eb023a057c19584c303ee3de4335858d0c26099406f82590de21bcc370869b030e0954556426592922644132891c865703b4195411d85f628a47468a111346047435c8e0b1cee28ba195c9791a1507de306812903ed02c60588bb885bb0aa459942c1956a06145174139959e2cd40c28a4081632a0c4fe82c1027202c44818b33131a1b4436386bb00fa1d3c5d140b181622f02160c13901622f044818b0519460bac599898d05521b441a586c6855f0c4c2e44139869e04e2141c07d030e2d9209cc0b107ae2c145e086ab12060bec65582af0cda167409c832b147a2e4c0af85c51b2a151c6c885f51b1904e60768979050504765158187125502c654189fd0162137427982ae8163047409c89030e9e0bfc29d810d055e13143368c550b3a16bc4c6847f0c361e6c05882d9003217ac1128d67019616d42aa825681630fd40588440855f2dbc16e898c8273047415780d0823b2a0c08e8139160a27f42628c550c260f4c4c689031666112436386ed09bd04e6582811d098a0bac4c682fb1ef23154514858d0c2632ac09c88a71346037c156815f04b21bc437986e10d3607bc03e81d913d6091c4dd4139898a31543098f790b1a0bec51483d31206037c09c824701da0a0e6858a3c8273037c175841708ae0ab40af82590dd61bc470586e1025e0b040f7411d9506240c4c68361023a0c541b3828302720aa458b413985e20a0c5ae8b1709b20c1c73c81390d8d0a0e25e82df07922c7426e830701f23e14141411d823a0d821b3c3cf13b90d8657382df15d9047617d8a2916de164c0c380a105be1afc51786e10239091e12386230b3a16bc30c82d906c104e60988138869704c459981391609095e2358b528273037c1178138848f0d2c31186470c3e17641b041eb83d616742d7857306a6186c30b41eb898a398c1a586b50c4217641b341398dda1aec09e813904a6095c24381eb03d2091a22dc0bb0b8e11dc3728ebc883b135c20e407986b601e222bca11133628ba224cb33068e2eb21fac417068e0fd2220cabd13362dfa20bcac513362e2214dc59d0b5e0a6a1facaa113362c721ebcacd13362e4a1d7c5af0d690cb6196867a85471abc151435f87ae2ee2192c50516390c0e16982db85b608e428a40f18c1a02bc7c3848d01e10996181897284a31ae47058c4e83ef183432381570b460ebc1324173864a2bb2087c5410a5d02563068251021e19040fb40138602076c1008e1b0636196431b8173012a17642eb835f092a004a1f4cf4508790f5e5c9832915990f3e4d882df13c50f265398b8907922c7216ec2df172504460ed83010636004406480c3022214ac70d855305b90f266d08186875f0a6c79643a78c6a23520dfce510cf6392c2a781bf0c9611242c34399858a08521a4c1011d450d163618296868702844af8186864b14140c342df897a164c05081871e160eda15bcdef1bf60de467d423b83b60c5c11d427b99ea093c28841c38aa23b6c11241a5872e152c1c7400b801603120bfc46902a303ec10d401d80a200d400e896b09662dac23489df01f6054458c83070d4d0546028803516d6000c0a889df08d225ac259817f069e2ba20bfc0fb02fe086a00ec03512d60144001815101a20a9401a83c9034a043415b874f003a1cc40e1827b1acd070e4ed8b1503862d8a15bc4b3000603441528051006a102c15b846904f6086c57441a58966034415283c90c1a0bec1a7842d07ea28a465582b708d20b7c07d821b15c22a4452a830b092610a40d285c309860d8447c8c5485bf034415289a9137e0d0c4ce82eb01be1af40af86ef1a6209642cc80ec856f276c5558b5b15ca320473b416d855a086a0a8c15100a200d40018b6b12da25ac3cc834f16322d845bc82f7124e0acc152834f04f611a417a850b13be28b467480db060e0d1c5b483c30d8e1b2c36483e30d761b8c35b86f9168e04fc095809f00e6033c059816d15623e1c0578231092e1234155ce61085d05b64ef8307062a0af43168185058a18c425b821482a3014401a8b6b02da0542148c2a9043505b64b6896b13be0c1c0b6415180a200d4001815116d5086e10d81ce82a3277c58c896b12da2ba45bc82910a8a1dc435c8ab11c160544083427b81fa03ec4e442518c1a1e6c094c4ed025107de31d829b04ca1b120d2c0df01c22b8a094c5d106c1041e2ea82de800700d45bd8003006a0d22058ce9d00f9000e0018106809f0b34081400380a239ec01a85e5016204a44b589df034a1d3c5bd80fb0262) (q (ReplayFast.packedGroup 6 0x8f2004c021047600d43a783250066000c1d1802108d2002411d403388661d3c23f810d006a007432b82f7098a19b405f8c550b3a0c5423480fb186e0c2c09786c90d6e0bdc49382a504be04ac17380731cfe00ca01ac34f0866043401a865d062a0834383805d13a6354c4d240358e9e10cc086805d0069053e10e8e7f0945025621988a91216243417f85a9012a1d3c475896711aa338c08087a10785045607d803599c611fc6b340338846033a010c021006600d429680b4817316d447f8ba101722cba05ac01d11f900d60198021047600d44fb834f021a05c41a78315041a1c1c47e8b2d04e228da01ace8d06be00741b088b91132061c28086b8806708ec0108033006a045401a8687176500d64fb80b5074600d447d832911d902d605f835e806708ec0108033074600d447d88b9029e2262019c23b004227dc01981150d0e02d453f4115882a2ec205ac99b0d0e2e3a019cb6b0e9e0bdc262866d18aa163430980b514fa12cc2da84d1022a23ec5ce8b8b045200ca08ac99b171902d64c18939133625c2010c0b50746008205ac27f047602d41a781890229067659d8683167104560288e8d065a06742a683b304de045425982f10d8e1aec09e80db17b2001439782290e6d06760288e8d033908a62688e7707c609e20cec54d076609bc08a86c70d7601f40cccba70d062ea20c4c34f00a23a3417b8659062a1374106867d124e0d2c0cc87750b4a19443018527033e027c06681890bbe120c71188b50616045436386bb033a0374497419d944228d405c89308313182c12b417d89a205f43438993090a2cda0bec995167202e607084d101f2390424940b58476014417b817d0ef602e405a80f58ef611bc34e8685174902e600480b58e9e03aa004c30b09a204cc17b80eb01ee13141288f790cd612cc0ec82f10b1a184c0c480e100fa00cc35c86bd0d76382c39e875f1cee052c0a48e790836106427380b5017203d4198848907f20fac37f819d10b600220c4c15313362e920a9cb810d0a2e1a019c2f103b20c2c09980e100fa1ae435f86bd1c161b8439e814b029239e420d8419016a02e407a848907f21bfc0c4819d02a61c54004816f006607d20bec051062a137427986431eea1c7433d82290c7e0e6c2c081150d8e1aec0be836587aa264a0bec4b302fa08f43a68363813e02b46d884a0822b134473b811482fb01f40be84a1013e1aa213fc05106c63a3432e8051062a190c26e820d0e0e19f43ba85a50ca2180c293819f019a279c4d289d707c609fa1b1c67f00a213141e9876a86c300d4452435f803a239a1a5c2fd1e8602b421c80a2841f0764107406b895a01aa197c571142d0cb617e85ad03bd0cae25884b312450b0e258842a826f18d409b423b84762a6212ac3f701f611bc25684d102660f9427383c30eba1d7c1618e0b0e821c0412a81fc864b3a3400e423b918e08ec1a7801d1d1a26f4268894d09662b4c55182f501f2007c1838ea30d8e036c07086bb0f0e2b0406e8311813e0c260cf8c6d093d08ee39387c10e9e253400e84b3017e13141e98c550c260c245608ac904762ae2184cabf14a22b1c39a807c85bb04046c042d58d0e2c320d6cb0f0d0a2c2a0d0cb0f0d062c3201bc037034206b2163c3cb088508ee1f2823a85071184535426585ea33a212bc4c10b120ff431281e504ba10ba12ac3d106d9094e2528a0c84a30bfc05f85a904e508ee070866883ff061c45c41df99b63d0c30181df0a8e178a0f8c5a50c0504862ea812082eb0c2c7a6416b9ee23b942fd41699b1a3dc40cf415b857e3032006c00d02b305641bb82b682b30dc41be837f19e100366778cf88017003400540b1811202140114011816202fc008411384ae2eb2087c11302b634bc08c8cc4810f02a42064011802202c41808657010e076c5348313084d021e008808702b202c4087874f12062ccc4fe858301f239e436386c90d761be45668a3d131a2e8c68182bc82b302c4087874f1092240c18080d1062a0fec0f880470e0e1d443c0847f023a06a451e410f860205a415983211cbe22c416a861b1c2e15fc06687ed1ebd028e16a8782810f0d3c0084047892a1274196871080232c14481801105ba011c18980b103b62634599822f16de27f425e8c4d19ad004658280470162004406180c1078a08ec01181db060205640ff816b0a56071c189855302ea06540518e931c36308c021815d1cb61424116890304560a941c8898d01be30341b184bd1685011e043810f160a02c4481804705ba2b344c68a05120602c45e0865506ca12ac2d5830104a608bc12842538956274419281ce808f0d9424683010b561c6c22987af062a011a043c0b10602094c08785ab06d6114c38d8da90bc6021a129c0b1085a043a128c0df05da04c4606813d02ba1ae45fe8200823b17bc2da410f93fa0d7c5b740b18162047417f85a9021e2a0a0fbc4d5061106462c18e78821f04743a7834f1206043c4fe81911665043e08e80b103ee043c5e041f7823a240c1a7874f13fa26341418e9d089106460c8898c823b04745414191865e0a0a0abce9d17e1047612880b11d1a240c17d811d03ee130c335861302ae06444a989c315ce2fd45844191920606444c684df0dd61bcc705869b0da2061c4ee4191920626440c88e2909bd055e2618f790b2e0bec335815701a2) (ReplayFast.packedGroup 6 0xc401a80af0baa006c028805d09d60a5202ec243001200c401a80af0baa0bfc1da80f0806b006c00e80510a9a1d3c1a788fd08fe338c4548649021a04dc16e88d48037006c0188243001200d4358854d00ba1754361867d09d6143c05784970a9239841414035803600c412180090d62153445486c31f0e02bc2688497091a18c427580710a1e1524730842f01b600d447e88d5113a0c1c1a4403591ae23fc6d0803480e323dc47e840111a900d645f8071113d006e01882430012006c358805d010a1b0c7c38425092e12642be8231006a0a0a042c4690d6205c439782f7038a395202ec72b0d86338a00dc01b0982017401886b10486002417b8e55069e0a9404280b901f603d40ce895d1f0e02bc28784b3092e12642a48e611cfa10bc04f80db116e0f6207ac08505ee3954152834f00d613042688307003e124c36480db0d6e04ac07a8f87015e143c24b8549055503d635880290c9201d423380c5000902e62608985058605c47c380af0a1e125c24c85491cc239f4217809f01b604ec35c8e0b003e2cb2042c2f71caa0a941a7806b0d621b0c0e28029033a001407c801f00ea1fe200dc05d00621ac4042843308fe017407d80310d62090c00482f71caa0d3c152810d0036143c2ea80af1aee13ec6be86311afe03d4331845901f61344183801f08261b2405c8b8281eb03ec07a895d1652093c53240f581f61344183801f08261b245c280b98d2e0b1a042c4d10062090c00482f7062639541a782a500361b0c4c28085173e12445964085965e0c1c05c401b876609bc0cc801b0339017601886b10486002417b8e55069e0a9432e86c3015e27dc7c3848d092e143c2a48e61010a10bc06d8a01124201742854085810a27bc490805d04c902164f889b5124627541788530806300c4042801d0e39021612180090c4e00c4028874f19c6021206cc0030ef5021600e81891152134429c84e70eba1d7c70586bb010a0d1c46a408580a20d7c0ff88988063090c0048031010a1c7417b8313064211a42378473047a1d0c0e28236810b1d3c67181eb01e900c61218009010a00c433f871d05ee0c4c0358321069e010415281e101f2007c36486b7025601d43a14031898a0bfc335861b010a1d3c241866d0b3a1e6c124824300120c4c03583210c4e15e41528269022a036403980cb027a126427481c304e603dc6ea82f104e2092c0d48031035e054a06cc24300120bfc336859d098a1e6c042874f090619ac30d806b0c4e15e4189832104d2045432b858d004a097c173826b054a036411a810e822b1dec45a85d90bd606a206cc57905fe19b4262866b0c361d3c2418249048600240f5876b0ef609cc07b84d109660bc412b827109ce06a467080751db6085c01881af169902161218009014e02143a7867f0e3a0bdc18983210c4e07140f0810d003e039c36380b10d76065c0df8364810b021412180090cfe1c7411e82f70626189c0be4085834a02241218009014e02141dd80b100e60bfc262866b06260c8431382a504d607cc11a80d90ed61dec08a85ca83e7090c00481eb1ef61dac3bd80f302561acc705801f17e22cea0d2c24300120bdc1898627034a19fc38e823d02fb05f418381e1966e1a1c59c41a585ee19b4262859d0f36078423f81a483c3090c004831305ee195c336858d004a0c84262866b04be0b9c134826b054a189c0f5876b0ef609cc07b84d10966095c27382f10966075c0f9809f03c23dec0798ce917060f945d241f385e207cc6d842718ef61dac5198ce901f2287a12bc75d0ebe382c35d801f00fa2c9a0cbce7d033e033c1cd85b90a46030c27684f881b30c4c17b8321098a19ac27482490c36097c1358269092e0b6406c8197022e078605380b1019e030c0228022814f0784060839d014e0272129c0c305b5065e061819684a3132c2b1424f85e233a2124c4ed09de0eba0fbce070bb50716538826b17b1065e79b8225032e0b8a0c4c4b3095e225a0a7ccf504f6093c12481c4827b03341de4137874e2432062c231043a19442cd409585ca23aa038c2f1096604f2035c2f7051100d630e821c8043076c17e870e801308ec0108009086600d42a6877b0cbe1d3c67188a906160d3c47b88d5026e025201ac4cb08660c54106834f0e0e043401a874f115200cc185890b11aa227447888b5068e040417a80bb030a1b1c7518d170f0e036c064806b09ca356a035c30b07860f7c18488ea806b10cc086820d08fe338c45488d5195a22d2019c4b10966227a004c34f004208ec01a830b025e1b1c35d80fb08d210cc0868009003a00cc324819d00d60ecc25980e7086601c424080051b0208a431a8b9a80e312cc075852d04de0bc46d8813d013e036c73e819f093e0e741cd85a50c3a02c40aa80cf0ace0314034839080d70c2c09786c90d2e1b1c07d813308d2132c219847f033230e425683f706da07dc0358701078e2e6a019c01d0866043401a830b025e1b2435b80fb08d20bdc2658315006608340c4852d124e0a9424980db1ace039c17b8481029e045c0648c2d00e1053e7478e7d093e097c129407185ee0a94095807300e20d341c2814f0c050626219810d022900ce219810d006a0c2c09786c701f611a417b8033062a007435d8365037e06246b341bf89660d8a0c4c4c11cfa3a3c24c81be80670c54185846902fa)))) (q (q (ReplayFast.packedGroup 6 0x17403e8e770d8e1aec09f8407013e05a4459407d80122e3202ec00913ed001e0658006809f002453e4033801202d2018c009159100be175815f055a0962015ca391342286c17088b2801300ac004802f01ee03ac18984b305f60c84152801b0ed61dec0bf81ac805f0024015802f006200cc00d8957119e271c57884b308d2007412a80fb07ca2bdc1e1824701e900ce38e805d00c100c6017802b00362c2a017c009063600ac2198243009e00c4017802b0e3a11a40194031809e12cc018800904860c6c2198ce301da11fc01980d101d20a940a888f701ca34f2027c031001200ac2658365124225dc17d889d003a0954336859d12fa0d5c12385d912ba178400c40318012090c18d802b086600c40278ed3006600be17d80d1098612d43358e37005e1264294861905b200647948223044a078c0648176806712cc004802b0e3a00cc33f80fb080e05b435c80411c1628a40c681fd059a3112027c0310966090c01580b901da013c06882a513fe0544484404f886611fc05c82430e3a170411e80df1a9a18545e240318056264a004c02b001200c407b877b035a12cc03e8685009e2b5203ec031005603dc3bd8009035a12cc568804f8a8a1daa018c009005600c404882fb009e08ec467801d017e19b414d80190b8601f452e8af11336271a03ec9c514b610a4577404f805600c404882fb1452013c259809501d201f4234854501f605b450a407d80560244027809500fa03a626588a908d2134c1f289e6812b00ac018809108660bec514804f09663b4c4ff80950a8a03ec0b68a12812b00ac4844091801200ac38e83650e4e018425985450cfd00c6004802b006208ec03088cf003a02fc5858adb138e2974578830708b5018616a8b0a806300ac01980610966024401889d30a8a2a8a048c8a9121201f646388f10652266c47580bf11790186019804f929a227400e80bf12ee24844c9899b127d00ce38e81e106ca00c6259846901f900ae0188e8d003a006c46780311d1a007401582fb02e622740e3804f145222a415782ed003a23ac00d82fb0cae132c21988bd121a025445a80a1061e1ae435f8c5902be382c370814b016617b40eb81e303ea1634755871b0c8e184c019404f803a06ba018c02b00620be41a281db1e8600742a64031805600c42348061076612cc02e81a1039e037c07e86b90d7a067470586b70cba03ec0fe83d902da02cc1528029009e3952030c01d015e175431886010bfe01742a4821d0c7601844ab89c700ba2b6c03e801e80c311a4265818901f60c8c4ae8b210966134c0b683e3143e15c45894031805600c42a6889d117a045405785d511e218ec2ff858d043a0a1c47540318a9a00ac219850f015e18c42a4864b0c12043444e88a90062006c46740318996235411783070202301c4858ea3049a35aa015c009005614b400e803108a60dac30988cf086600ce671889d01d223da018c02b0a5a007445480310a9a23ac47888c7026a170c083801880630024467802b115204cc17c80090a9a069444e88c712160f9c36382ed061600c43298c111e8500c601588a90012132c21980b711e2024415a88c711d604d4197842480570024019801d1d1a06f40048033005603ec00e8e8d08d2018426580310352253426981cf01be05b410d86b90d7a28541528e0b0d6e051c0938ab9016601cc1f180cf155202ac0a9857103a906a600e8e8d006203ec2348433061615141e183b3127e04544bb822912ca06fc0ec813b125e057c0d4402b801200cc00e8e8d08d201841958921039e1af437786bf0dc2132c26989e707c6037c176843313ae26f401581bf856202342b883911e2e074a015c9b303b228044d2802b055a096433081ee80c30024019801d1d1a01840dec9570476271c185812f00fb1b1c3c386bb0966297458682f11cca01f46d880db06222bda030c18901f611a40188061129a0a445514061806204cc1858545025e25744ca893f00c21b1a0c4c4690656248407e89d2806700cc17d81bd1452233c74688eb113a22f446381891169024646388f11152024447541bd80663a340d7c8d51152368404a4033919e23c444e88bd115200cc4638e770d8e1aec6078b490aea061c04f88eb01b61e1c175890b061223da0b4c1d90346057c09d8169035302ec1098d1b07963c746c5418982be07640c441a5868e234473b88c2822308742ff40fd81fa0a42083c2990bfd0246257820a808f02cc083402f82220c6c18081db008e38dc335843b005e16c412085eb012106663c2878b1c161a6c0a581bd0ae9004e32c831b004218dc00981610b1a16c418180251c1900de0d18036832f0c5c7c0418985e20d0a01cc039033d05f6343868a82b30c1410741538b4a194208ecda7023904f62308158827714b468241378bee0702095c5df0da500860548020808f0b3c023412989a2107208ac4f70251043e11d8a948013090c004402f8cb600ba07ac30715b503c629486288173118c5d240ad8ece39b41c9401b8486006a042c4d10f6d01c61368208806312c425989948037002400d805d00e200c42a6871d00a20a5a038ca6906260bf40ed8657084d017600d8243001200c400e40358cb20c6c31b82fd015a00d4069843a806b0bf40ed80ad014e0084102852b04a6008a018c2fd03b60c4c53480ad01a61c6200dc2430012) (q (ReplayFast.packedGroup 6 0x43e19082cb05420a7c17d8d0502a203b475a84c10c86043a0a8c15d0c863c5c013817f055a28ec0b9893f02e207ac25f80df02a2350c21a8d3e82bb393c120815d147606ac5858681035109060de818904820ec40d0415d82e60574340805c850f0c5c7a8421984321d5a141c317054509fe1d6879f0aca088a0d7c5690e8d062e07081ae814b02941b7818b093509ee6f18de5075a3442052c36f014a0dd41ae8cf6814b33c41b48dea813b0774052809d073e16da13cc0db0a1509ce0c48681034907de0a5815f004d043e72781f6812b02540e280bb021d09c6138817f055207fa138c2a5124e0bdc01340a985fa0b9c1d4860501520b2c3a9426f9cee024212bc37504ad09b6016825684d30c6416c8f6c8007000c4bc41138006044a132c003058104e600181388023000c008425f800613f2077c00301dd06c600181b084af000c28c425580062c0a129c0030a7509460018cae849f000c651424d8006147a124c0030e41091e0018b2a8487000c4534241800622ea11ec003149d08ee00189ba846f000c1f6423580062eea119c003177d08c60018b70845f000c4c7422980062d72113c00316dd089600184788447000c1f9421d80060fc2109c00308e9083e001847a8417000c55042098006256a100c00315b107fe0018b3283fb000c59a41f3800623d20f8c003164907be0018abc83db000c5d141eb800629e20f4c0031711078e0018bac83c3000c5d541d5800624720e7c00313b9071e00189d0838b000c4e141c3800627ea0e0c00314b106fe0018ae6837b000c46641af80062bd20d6c00315f506ae0018b068353000c58441a78006234a0d2c003120d06860018900833b000c44d4189800624120bfc003120505de0018a6082e7000c5424171800626c20b6c00314e505a60018a6c82bb000c540414b80062a0a09ec003140d04d600189a2825b000c50e4127800628fa08ac0031321041e00189688203000c4a940fd8006263207dc003148103de001892a81eb000c51540eb800628f2074c00312e503660018b7e81a3000c58e40bf80062ab205cc003156902d6001898a815f000c5dc409580062bb2048c003172502160018bbc80fb000c5b9407380062f0a030c0031781017e0018ace80bb000c543405180062d4a00fc58d0b4e009400f404f83b6324c70d404184ce0b8c1134037830a04046ab4033880a15e2018c2c9077d0036006813d00620adc1ba8df080630e046fa402b80062b32014c00313f9009e0018b04803f076c18b855304ce076c18b85530af60654013828d040100760ed82f91c5a034c382401b9d3a11b2004c6130eb100160f486e68007002400d8003000a01840d688cf003a13cc26e8afe800b000c002801f01d603643bd82fb098a28a407b866b012a0bb420380df0c2608bc1548bf8803f007c01483d3098a0142014c005003e0bec51480b500ba01cc20f8090803f0c540018033015e1c741b284dd03c2101c33d86b90c621bd4199867e8007006c0018037000600c400d804f0055000e0048041003e3a340018028803f01042a683b3080e1ae4705805f0062153418980850cba007c0ce8a290562063416582cd053a08cc110405f808215341d984070d72382c3b1865d1cee1cda020c0310082013e7ba80510eea011e2b681f0808300244c28031016a101c35c8e0b00fa13340208b2d056201742ac84e0808339e44fb4031800a006c018803783423a34028802a8063002400d800500623a3400e8051119500c600d80051432001401880b70036233c015801d138e1b0c3218f750d1a04ec11d8775006e1694292819f0192033402f81ab034e02ec3308af28063001400d802b0c860ad2015c00915fd0016002802b0062179c06c877b017e0ab407b8273017212cc2868094806300ac01880d08057001401880eb008200cc057831509ba078433d822f054e18fc31c871d00a20d942598c0d0a1a057425085a11161001600480051d1a0c94014c05111f900160188243001200ac0b8854d00520ecc02882ad080e037c296813b0d7a09bc35b86ef02be00bc6c68d330c2613940768a71025a01d4002402b8012011c0748047134a134451888b5001203d401584070d861ae47058e77003e2a8a023c031016e002407d864300ba26141618251009e057c3218bb311fa11b415686b9181a382c15f84e1008e052a07dc031016e0c5412180f501f61b0c0288f7509ba1a3409d85c30eea19ec01b85a50772067c06681ab034e19845008a8b173210a456940fb896600240278b2d0a1a23f207ac315001225dc4ae889d130a24842668777064500c61218009054a00c415a80b90bce03a63218a36817302bc17d80b901b21dec05f84c501ee09cc33582ed080e037c0af86131e0902e6057864300e602d400e840701be02fc26286bd009e31543778613005d02d600488fc815f03ac3218032812b2cec3428b3681230024596407380122612019c009046d00c615282430062014415a8e8d0a5a04ec32183b304de1534014865d09660bb40af840701be30342688d8d0d721afc35e82c5057e139470586e10d6e052c09680b300e6033c04f81ec8063002401881711d1a000c47e40318486196418a8031015e175438882b5022a18ec145831f067617fc29186008063090c00482b5022a00cc746852d130a0b0c01882ed009e) (ReplayFast.packedGroup 6 0x87205cc35b067102d61ad8334815f0d6c10940ab86b6083a03fc35b00fd02a61ad833e814f0d6c1a0405186f20142052c37500a102761b98050811f0da4028408986ba0142042c38300a102061be805080fb0dcc13f403b805a095a007c00f007501ee1b8805080ef173c05c40759db20ff422a404188e2014200ac041015d003e0078015011d0036006839700a1012e016851306f61dcc03d4041802208cc0208315009603ac03a82f70f1901d6013802901fa02440bf846d09b20b8435c81ff1c16007473b802a8097012c013802901fa12fc03a801d0c8600ac0f1854502fd01d6014804b0122136401380fd03fe0b840bf404b83460c5417b834f064200a40bf80fd03fe0c1c07c804b002600ac3838185188e355c0868f7509ba170c33d8631061a1bdc37d86bb0dc60374108809f03ae1c62025c5e5005205fc1a781ff01f20c1c07e82f5097e052c025809109b20b7c0a48ea30922089c36380db03da1aec3c380dd0cca027c309849e80e7037c18380f900d3160c75140418bca0102019c2b501da170412f803300063502032c12b09061704076825f0006353202ec07500a101661ca814f00a1013e089817e80870e440528050807301dc0ba4003800606740de80e503e5000e001818b020100d673b80d0804301a43b740138042196418d863702c2076c1108013006a0bf4290809d00860a1c722804f013e060c01c8a6902fe0a94048802909b207fc029c30701f239e436386c90d761be406e828104620ae425e813e8073148405780210cb20c6c31b816103b60884009803505fa02740218287031e3914027809f01d2041c11780f70412075425d858f060e01641db843b0e4608b4124819d01f200e2021c3c5015100e670586f5187e02cc0a684d901d100be18381330dfe075c626401f862a13747ba867b0b8618c41f487548037006c73b401d80a60074021801f007a00bc313805d007203f41288631097e052c0758061005207dc0bf84db061e11b46068ea10d720b140f1878f0bfa18f43228675044e170c088403983b608ac143803880bb189c0134053803a010601e817d015d0076021801f0c4e007411580eb02fe03f4013814b03ee037c0208d86803b00440178293003a00f40bf805d01f9012e0a58591015d010e158818d005e189c189832104560b2c166814102063db41ac80cb0a9e074c0e685270302014c3bf845104ce0e3c202401f8c4e007c019c02702fe0ab4075401f80520a9400f86ab00c1007e0c6802f02421904514818d1b6a0b34081826909fe032c2b78032803b00bc18982f903b609f42bd80c90182153c716852b003a007c3b240418346079c601403d802208ca017c011005e08ca01cc31f0626076c03285850c1d00be0bf86270086009c0be80fd08da1ae4705802900c20c3c5f887b501e602cc01e8283015e065401c82b1054a03f417a84bf0c4e009c06f846d0d7a1bbc07586bf0dc2012c098831700ca052c0fb802f181a184c33082c51e5a07d42fe8041013e089c2d2819e80cb065418b81db05f20f142a983370101010e07e8039008605fc02ec643097e0ac41528627004e03ac01481e303ee056c750404b81fa00e40bf81ed0c4e197c12f85c101da0bd415882a5062e03846148c2b02860c7c35e86ef004e03ac6348259045a3a1c0fb404383b60be418b8287078a154c01c8659003217b416c80c90a5500f601c86271ee6030c14140398072189c008803d008606ac5858681003206a2021c03d002200e4313804b0456010c0d0801904e5010e27a8317008608d412a81c3036212fc2368c0d0d7208b415f8e0b054204bc07981e117e2059c042404381be13d418b8065008601cc340867914760172039c0190d0203ea021c179008603ac1568d3a80cb049c0b982ad180628ea025c03d007202d402580190229012e0088681045d00f60088039032e06540c984f5062e189c1158679064205ac16582e9059a0a8479b80f3019603242ff858d007a04440858613009606ac0e28101035212fc3268bf080970044025819d0312090c0d284bf0b060c3c0cc82ee8097019402580f7064e0452025c0df009601cc07d846d1c5200ba025c327024e01f409a403d82fe019401e804b024e03dc09a80fb00fb037c2c1830f1d45012e156815f1a12367408a80a100f900f60e28101037e06a40ab81868073189c18b822b06420bec16582a101e60a7c0c6821f01d600e40bf804b0baa019401e8a3b004d01960b9893f02e2070402e8e57061e1e7201ec1790c5e00f4067404b82fe012c0bc817b00a6190c710404b8b7a093403280cd004e0ab451d827b02d100e618b862704320a1c115832105960a7c0c68195043e043c0a8813b0bca029c15082fb01123e8c05580cf011e00e42fc804b03ee0572055c5f30156045c08280d70902390a044c3170c4e0864143822b06420b2c14f818d032a087c0878151098204ec2ea85e5014e0a8416882cf06b603141ff80890bee067c066806503ee36246c6826d19a102262f286030112033c1cb8391089e12a2044c35b0746012c11187331c6a0224082876f000e03bc0b781b282a30c5c19082cb053e06343138219050e08ac0ca810f05420bec0a841b38366373a077cdc51b8203bc692415d9b121e44683827f1b21054612f85c10216031409584831bbd042e201823f0215))) (q (q (ReplayFast.packedGroup 6 0x1cc0bf4013803a00f42ff86010b1a004c01481ff049e05fc00c80eb00ae009c03980fc80af03e407e805700c3036c0344057897e0bd417b82b306420b4c0dd82750392184c3ac8665013e1e140678e0b0166010200cc01d002600f40bf81ff005203e412785ff0b1a180407e82f5097e006401581370b06052c2488e791d461b1c06d86bb0f0e03740c38665013e089c309849f03d9006600e801301fa015c18e803d02fe006417b824903fe00a412785ff01de061425f82f501f2163401280410d8e1b2c36486bb0f0e1b8c37c86d70cca056414080db0c26052c116805d83f209da02bc01d002605fc00c82f70492068c0ff86011caa00ac78f801f830a36ba00cc1ff0052009c07e812500c1004e00185ff0b1a00943008523003a00f40088315003219f47ba80fd0c622f741f78549092e123426481550c1209c40bf8253021a007c073820d05ee3adc2bb83a100b616fc00981f903ba07ec13b80b1019e036c05986d70d72382c37a802d028e020c02b805480b729ac217846104f1007e7ba801d04e2094c086801f1ac5013e02784811ad9007e7ba801d021a094c30082b5039615c400f804f00b312040224057830a04d2016c02d038d015603b823a80a339e40ba84c904ca162c33d4033839e08a407c8174803b0d3c00e802b004e03f401e817f08da1ae40488e0b0065006e0d6801b03d101360e88e3b00b1012e62e82b4809305945a8860280872ffc078860280830c1c1d2403f85f2076c534831304c61de2019ce770051007e7ba8f3f003100362408113007d000e006800304a611fc222811d02fd000e01e865f001a11fc275817f04be0474001400d807a003426e83151f0e190c17b820d06420a9407e80eb003e04ac01989ef03e607bc06c805d1cee1b240f880f90ef900ce17a804102fd007e26e867d0eea15ac30185a7001a0c5417b8321054a13747c38643041a05fc01481ff005603e40a5801f01d5003632f84dd062a19ec3218065006615c40468043089a003201fc03f19fd01166ba8d77011e333a01fc08f1bed00ee6b48d650102359a01ac09f08720552016c0350415000e2e0800301da3532011c15f000d008678e8058800f001c66880231a9e00846c7811902fd008e0038cd1004600846c78d89071e0142011c0211b1e001c6688d890be231040368d8d008a047c0918d311b0e008c68383ad0059008e06a803f0be6008c04b8087021100b60038cd10042363c6c4805100da0aec0038cd10042363c02281231b0e047c6988d8900a200b4219803b0812103c6cb826b01d901160108d8f000e33446c4805100da00b4022805b00f101162f880630346001c66880491a36012c6c8854b009a360c0338c4100da3ebc10b80211b1e362402880571b1a015468383ad005a030478b8433020a00ec0228409081e365c03880ec80ab362402a800719a200b40108d8f00a201e402480c91a3501560108d8f000e33446c480510d421d1402a80aa80c700846c7800719a23624036805100fe016e3508745018a10cc15d404b800e33440108d8f1b12018c03d82611a62016c6c1804d0095016e0038cd10042363c724805a80f7001c66880211b1e02142ad81a3036a06dc0568d8680c7156c003802119a2363c04283930a6a0d646cc405b9b0e048c0bf4055881210447758d30800f001c6c4403b80c602ba003c0071b1a016c06580cd1a36341c1d6807b00aa362c1c4803a80ab01541e680a5014d01ee6c6805b037201f46c583891b21001e219800680c738ac05a405b9b1a00846c7807b1b1100ee2fa8d908043018c6c4803b1b223634010876d1c6a1e7c061402180c6027402d8d8b007636446c485131b1a02240458d99089a008479a8d950a66037a045c03b1b223624289809d011214d436d4063813a3624044805b1b160e1c668802d007636442898d8d0be2310468d808b00c60e8c1d5869f0022033c6c98e350172102423f8099098e111a04ec08900b6362c1c3803b034606d434a801d0861016e01d833d0086001c01d833d00860224046803b067a010c2198d891b1a364402d8d1b00aa0a1405e405b811210cc01d8d910a6e031c683879f050a1c2c02d8e911b0602a407f83cb1b29022601d8d911b1a02746c4403b807633441c580a31b1636240448d8c807700ec6c640c38192341a052ce9901ad00ee00a80a31b1636242f2803b014a364c29e8506814b1794047803b1b2617dc6ca83cb01863a6412240a3870a0d546688d8d014a3622043c28f04b9017e0f28e830781014e17c820b038e0c2c0d3803d025e082436384bf1d421aec10080dd00a6027c0758087040a080c21c80a30972043412981ff007a066c02f81850055017e6af86611ac1014e07282b301d6039418e82f900a6033430185ff01a6081c2a386890bc5014e0bf82f903be0d3c12780e505660a9417c8053013e08140eb80e900be04e40fe80f90bfe033c2e180b3028a1b9410a40e9805603a40ff80f90da21b2c36486e30df2020c339821501df02ec04840e9830a07fa029c34f01ca0acc152801100a603a401540538022045409c81fd0b06014a072c2f91caa0c84018809f01ca00a2074c4db03fe03f40c2805281cb03f401e802b01ba1ae4705826e81c3071c11d813500ba1c7a020c04100ba092a06fc35b0abd035e1ad8236818b0d6c11240c386b6) (ReplayFast.packedGroup 5 0x2615a80b6800f001400e8007040214b40bb80090276008c09640098002007400380fd00261754002802b038e0c2c06884d9040200f402381a70eea094c3ce40078026000400e800704e2011c3ba8253021a05fc004857106a2044c240804f03960112004c0010006004c2e685d1000e011c0aa83ff003a00f42ea80050eea05fc086825301fa09c429684c10c061634005800f090201bc02d809f0011003e00780cf01260132007c08d0075002e301801d000a004c00085d50236002c4f98016800f000418a80130baa00747ac800504e2003c26e80070cf5003e15a802b01d6094c08685ba800f007400282b5000209c407e80130baa3d642e68003007a004439f83fd0c72054c0218a6b18f2118406d800f02fe10fc0704005802600042e685d5000619642e1801d007a001418a820d1d6e03f400c800709ba1cfc1fe867b0c4a18c401284c10b4a31e402f857d094e0972012c17f005e009400fc1d9003e038c019402f82e208f40b6813d01f200e2003c01d0026170c00085d5000a001c00c402580aa2fcc05f401f8d8e1b2c35d86e3030e1d5407a4019838e05dc105842901a1001e000801d021a004c2ea820d1eb200a407581e3006e00aa002c17f000e0014014400780023adc1068315000603f417e80130ba217342ea801d007a00b436386bb01ba1b5c04f80db0872034c3ba8155048e08e430e805d00a5001600080130baa001c002802a800f000407e80130b9a00f437b86fd0d761b3406e8e79013e04a421c873e800b03e40028001003a09c41068315000603f400985d10b9a175401e8051087a1b1c31886bb08ce00d406e4005800208340754001803a006400080fd03fe00a401e817f01f2093c00985c30122160c73c86c70d961b2435d86e30df23a8c06e80db013e034c01f802b0176001407582b302c500160c283990579000600c800101d601ac015814b0052004c2e184290121000600e801905ee07fc00981a30492000472a802b1eb2007a000c001003a00f40a5817f03fe00a407e84bf004a16343018005013e36c400386b8804b007401e80fd097e0bcc0ff802902fe19943c280079c160642002c001007a004c2fb80fd0296001c3ac85950009001e0a580a1000b067c1134001834600f40a5801905ee004c3308025000a000412d8007063a0b9c04d8049019d001e22f84370c05001607e8613000e007400c81ff005200f40bf80f905ee093c002822d00c209da002c01d049200f4179817f0052093c09981ff0026170c329800500561d540ec86e8800b00f4179824f0266194c189802f0b061ae473c80dd000a1b1a00cc01d005207fc01e802701fa)) (q (ReplayFast.packedGroup 3 0x72c0898058801b002400e80130002000c003800b00220434129817f04e200f428e80fd0baa00142e8800d0bee003c230821b004d003e00780cb00410036004801d00260004001800700160044086825302fe02dc00286031af2012c1a881cb001900462e6873f0b4e13742e686590c0615b42b881af071a0d4c16982d70062146c03a8dad0841002e003801300021754002802b003a00f418a80fd0a3a05fc00580290a8a11b400d86b909ba382c37a867b07b600b2005c0fd037e08040e2809503822fcc02040098016004c00085d5000e00ac2e1803d001203f40bf801f029500260028001003a0022005c01d03fd) (ReplayFast.packedGroup 1 0xa801d002600040018005000e002400580b702fe0044129810d001a1634301804b06a2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24333 : (runProg 6 (evenMask 217) (s24333,get4 s24333 0) p24333).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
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
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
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
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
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
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4633 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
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
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [9] [12, 60] 0 1 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6171 := (m.poolC false [9, 10] [60] 0 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6267 := (m.poolC false [10, 43] [60] 0 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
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
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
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
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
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
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  intro h24 h60 h64 h72 h76 h80 h88 h96 h98 h103 h104 h124
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u16 := (R u80 Z777 80)
  have u79 := (R u96 (R u80 (R u72 Z811 72) 80) 96)
  have u78 := (R u96 (R u80 (R u72 Z817 72) 80) 96)
  have u112 := (R u96 (R u80 (R u72 Z823 72) 80) 96)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s24333 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4357 u60 60) u124 124),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z1143 u88 88),(R (R (R Z5310 u60 60) u79 79) u124 124),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u109 Z2116 109),(R Z6064 u98 98),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R (R (R Z2891 u88 88) u104 104) u128 128),(R Z7808 u104 104),(R (R (R Z2891 u88 88) u104 104) u128 128),(R (R (R Z2891 u88 88) u104 104) u128 128)⟩⟩,⟨⟨(R Z167 u8 8),(R (R Z4711 u60 60) u124 124),(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z1381,(R Z5499 u112 112),Z1381,Z1381⟩,⟨(R (R (R Z2293 u76 76) u112 112) u124 124),(R (R Z6486 u24 24) u88 88),(R (R (R Z2293 u76 76) u112 112) u124 124),(R (R (R Z2293 u76 76) u112 112) u124 124)⟩,(R u64 Z3266 64)⟩,⟨⟨Z531,(R (R Z5047 u76 76) u112 112),Z531,Z531⟩,⟨(R u93 Z1535 93),Z5642,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2516 113),Z6887,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3591⟩,⟨⟨Z934,(R Z5177 u78 78),Z934,Z934⟩,⟨Z1837,(R Z5819 u103 103),Z1837,Z1837⟩,⟨(R u113 Z2708 113),Z7381,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4444,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1195 u88 88),Z5361,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2165,(R (R Z6188 u24 24) u88 88),Z2165,Z2165⟩,Z2990⟩,⟨⟨Z267,(R (R Z4920 u76 76) u78 78),Z267,Z267⟩,⟨Z1409,(R Z5527 u112 112),Z1409,Z1409⟩,⟨(R u109 Z2323 109),(R Z6572 u104 104),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3355⟩,⟨⟨Z581,(R (R (R (R Z5070 u60 60) u78 78) u79 79) u124 124),Z581,Z581⟩,⟨(R (R u96 (R Z1654 u88 88) 96) u128 128),(R (R (R Z5684 u60 60) u103 103) u124 124),(R (R u96 (R Z1654 u88 88) 96) u128 128),(R (R u96 (R Z1654 u88 88) 96) u128 128)⟩,⟨(R u49 Z2532 49),(R Z7099 u104 104),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3651⟩,⟨⟨Z988,(R Z5202 u79 79),Z988,Z988⟩,⟨(R Z1920 u103 103),Z5841,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2770,(R Z7522 u98 98),Z2770,Z2770⟩,(R Z4088 u76 76)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4576,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1304,(R Z5411 u112 112),Z1304,Z1304⟩,⟨Z2212,(R (R Z6354 u24 24) u88 88),Z2212,Z2212⟩,Z3043⟩,⟨⟨(R u72 Z329 72),(R Z4965 u76 76),(R u72 Z329 72),(R u72 Z329 72)⟩,⟨(R u29 Z1474 29),(R (R Z5569 u60 60) u124 124),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2360 109),(R (R Z6736 u24 24) u88 88),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3456⟩,⟨⟨Z741,(R Z5102 u78 78),Z741,Z741⟩,⟨Z1787,Z5754,Z1787,Z1787⟩,⟨(R u49 Z2589 49),Z7245,(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3716⟩,⟨⟨Z1024,(R (R Z5239 u79 79) u103 103),Z1024,Z1024⟩,⟨(R Z1974 u104 104),(R (R (R Z5867 u60 60) u112 112) u124 124),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2786,(R (R Z7634 u24 24) u88 88),Z2786,Z2786⟩,(R Z4156 u78 78)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R (R Z4638 u60 60) u103 103) u124 124),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1343,(R Z5449 u112 112),Z1343,Z1343⟩,⟨Z2242,(R (R (R Z6454 u24 24) u88 88) u98 98),Z2242,Z2242⟩,(R u64 Z3169 64)⟩,⟨⟨Z472,(R (R (R Z5018 u60 60) u76 76) u124 124),Z472,Z472⟩,⟨(R u93 Z1496 93),(R Z5617 u103 103),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u64 Z2441 64),(R (R Z6822 u24 24) u88 88),(R u64 Z2441 64),(R u64 Z2441 64)⟩,Z3531⟩,⟨⟨Z897,(R (R Z5149 u78 78) u103 103),Z897,Z897⟩,⟨Z1821,(R (R (R Z5793 u60 60) u103 103) u124 124),Z1821,Z1821⟩,⟨(R Z2652 u60 60),Z7329,(R Z2652 u60 60),(R Z2652 u60 60)⟩,Z3760⟩,⟨⟨(R u93 Z1082 93),(R (R Z5286 u79 79) u103 103),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z2033,Z6004,Z2033,Z2033⟩,⟨(R Z2838 u103 103),(R (R Z7680 u24 24) u88 88),(R Z2838 u103 103),(R Z2838 u103 103)⟩,(R (R (R Z4244 u60 60) u79 79) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4364,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1147 u88 88),(R (R Z5324 u60 60) u124 124),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2136,Z6080,Z2136,Z2136⟩,(R u113 Z2921 113)⟩,⟨⟨(R u72 Z180 72),(R (R Z4722 u60 60) u124 124),(R u72 Z180 72),(R u72 Z180 72)⟩,⟨Z1388,(R (R Z5503 u60 60) u124 124),Z1388,Z1388⟩,⟨(R u45 Z2307 45),Z6512,(R u45 Z2307 45),(R u45 Z2307 45)⟩,Z3319⟩,⟨⟨(R (R Z559 u76 76) u79 79),(R (R (R Z5051 u60 60) u76 76) u124 124),(R (R Z559 u76 76) u79 79),(R (R Z559 u76 76) u79 79)⟩,⟨(R u29 Z1566 29),(R Z5646 u112 112),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2520 113),Z6948,(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3620⟩,⟨⟨Z960,(R Z5182 u78 78),Z960,Z960⟩,⟨Z1854,(R (R Z5823 u103 103) u112 112),Z1854,Z1854⟩,⟨(R u113 Z2720 113),(R (R (R Z7502 u24 24) u88 88) u98 98),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3875⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4466,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1199 u88 88),Z5383,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R Z2183 u98 98),Z6222,(R Z2183 u98 98),(R Z2183 u98 98)⟩,(R Z2994 u124 124)⟩,⟨⟨(R u72 Z285 72),(R (R (R (R Z4934 u60 60) u76 76) u79 79) u124 124),(R u72 Z285 72),(R u72 Z285 72)⟩,⟨Z1416,(R (R Z5548 u60 60) u124 124),Z1416,Z1416⟩,⟨(R u109 Z2328 109),Z6586,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3382⟩,⟨⟨(R Z588 u16 16),(R (R Z5080 u78 78) u103 103),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5691,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2553 113),(R Z7137 u104 104),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3675⟩,⟨⟨Z993,(R Z5213 u79 79),Z993,Z993⟩,⟨Z1935,(R (R Z5851 u60 60) u124 124),Z1935,Z1935⟩,⟨Z2774,Z7533,Z2774,Z2774⟩,(R (R (R Z4110 u60 60) u76 76) u124 124)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4590 u103 103),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1321,Z5418,Z1321,Z1321⟩,⟨Z2218,(R (R Z6404 u24 24) u88 88),Z2218,Z2218⟩,(R Z3048 u124 124)⟩,⟨⟨(R u80 (R u72 Z381 72) 80),(R Z4978 u76 76),(R u80 (R u72 Z381 72) 80),(R u80 (R u72 Z381 72) 80)⟩,⟨(R u93 Z1484 93),(R (R Z5574 u60 60) u124 124),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2382,Z6755,Z2382,Z2382⟩,Z3463⟩,⟨⟨(R Z747 u16 16),(R (R Z5110 u78 78) u112 112),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1799,(R Z5762 u103 103),Z1799,Z1799⟩,⟨(R u113 Z2603 113),(R Z7257 u104 104),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3725⟩,⟨⟨Z1031,(R Z5249 u79 79),Z1031,Z1031⟩,⟨Z1981,(R (R Z5872 u60 60) u124 124),Z1981,Z1981⟩,⟨Z2801,(R (R (R Z7643 u24 24) u88 88) u98 98),Z2801,Z2801⟩,(R (R (R Z4178 u60 60) u78 78) u124 124)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4648 u103 103),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1348,Z5474,Z1348,Z1348⟩,⟨Z2249,(R (R (R Z6462 u24 24) u88 88) u104 104),Z2249,Z2249⟩,(R Z3206 u128 128)⟩,⟨⟨(R (R Z506 u76 76) u78 78),(R Z5025 u76 76),(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨Z1500,(R (R Z5622 u60 60) u124 124),Z1500,Z1500⟩,⟨(R u49 Z2490 49),Z6834,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3561⟩,⟨⟨Z920,(R (R Z5160 u78 78) u112 112),Z920,Z920⟩,⟨Z1825,(R (R Z5799 u60 60) u124 124),Z1825,Z1825⟩,⟨Z2661,(R (R Z7337 u24 24) u88 88),Z2661,Z2661⟩,Z3774⟩,⟨⟨Z1101,(R (R Z5291 u79 79) u103 103),Z1101,Z1101⟩,⟨Z2044,Z6020,Z2044,Z2044⟩,⟨Z2843,(R Z7734 u98 98),Z2843,Z2843⟩,Z4274⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4374,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1170 u24 24),(R Z5335 u112 112),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z2151,(R (R Z6122 u24 24) u88 88),Z2151,Z2151⟩,Z2942⟩,⟨⟨(R u1 Z195 1),(R (R Z4727 u60 60) u124 124),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1394,Z5512,Z1394,Z1394⟩,⟨(R u109 Z2315 109),(R (R Z6540 u98 98) u104 104),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3326⟩,⟨⟨(R Z564 u79 79),(R (R Z5058 u78 78) u79 79),(R Z564 u79 79),(R Z564 u79 79)⟩,⟨(R u96 (R u93 Z1580 93) 96),Z5652,(R u96 (R u93 Z1580 93) 96),(R u96 (R u93 Z1580 93) 96)⟩,⟨(R u49 Z2524 49),Z6987,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3637⟩,⟨⟨Z969,(R (R Z5186 u78 78) u112 112),Z969,Z969⟩,⟨(R (R Z1867 u98 98) u104 104),(R Z5827 u103 103),(R (R Z1867 u98 98) u104 104),(R (R Z1867 u98 98) u104 104)⟩,⟨Z2749,(R (R Z7506 u24 24) u88 88),Z2749,Z2749⟩,Z3881⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4500,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u29 Z1261 29),(R (R (R Z5394 u60 60) u103 103) u124 124),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R Z2188 u98 98),(R Z6256 u98 98),(R Z2188 u98 98),(R Z2188 u98 98)⟩,Z2999⟩,⟨⟨(R Z298 u78 78),(R Z4943 u76 76),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u96 Z1444 96),(R (R Z5556 u60 60) u124 124),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u45 Z2332 45),(R Z6608 u104 104),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3427⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z5086 u78 78),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1727,Z5697,Z1727,Z1727⟩,⟨Z2575,(R (R Z7203 u24 24) u88 88),Z2575,Z2575⟩,Z3689⟩,⟨⟨Z1003,(R (R Z5217 u79 79) u112 112),Z1003,Z1003⟩,⟨Z1943,Z5858,Z1943,Z1943⟩,⟨Z2778,(R (R (R Z7570 u24 24) u88 88) u104 104),Z2778,Z2778⟩,(R Z4118 u76 76)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z4611 u60 60) u124 124),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1327,Z5427,Z1327,Z1327⟩,⟨Z2225,(R Z6420 u104 104),Z2225,Z2225⟩,Z3105⟩,⟨⟨Z406,(R (R Z4994 u76 76) u103 103),Z406,Z406⟩,⟨(R u93 Z1488 93),(R (R Z5581 u60 60) u124 124),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2386 45),(R (R Z6794 u24 24) u88 88),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3489⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5119 u78 78) u103 103),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1812 u103 103),(R (R Z5776 u60 60) u124 124),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2613 113),(R Z7310 u98 98),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3735⟩,⟨⟨(R Z1038 u88 88),(R (R Z5253 u79 79) u112 112),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1990,Z5968,Z1990,Z1990⟩,⟨Z2818,(R (R (R Z7652 u24 24) u88 88) u104 104),Z2818,Z2818⟩,(R Z4208 u79 79)⟩⟩,⟨⟨⟨Z139,Z4671,Z139,Z139⟩,⟨Z1354,Z5479,Z1354,Z1354⟩,⟨Z2257,(R (R Z6470 u24 24) u88 88),Z2257,Z2257⟩,Z3211⟩,⟨⟨(R (R Z511 u76 76) u78 78),(R (R (R (R Z5033 u60 60) u76 76) u103 103) u124 124),(R (R Z511 u76 76) u78 78),(R (R Z511 u76 76) u78 78)⟩,⟨(R u29 Z1508 29),(R (R (R Z5629 u60 60) u103 103) u124 124),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2508 113),(R Z6842 u98 98),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3568⟩,⟨⟨Z926,(R (R Z5166 u78 78) u103 103),Z926,Z926⟩,⟨Z1829,(R Z5809 u112 112),Z1829,Z1829⟩,⟨Z2673,(R Z7355 u98 98),Z2673,Z2673⟩,Z3799⟩,⟨⟨(R Z1118 u24 24),(R Z5296 u79 79),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R Z2055 u8 8),Z6038,(R Z2055 u8 8),(R Z2055 u8 8)⟩,⟨(R u64 Z2851 64),(R Z7748 u98 98),(R u64 Z2851 64),(R u64 Z2851 64)⟩,(R (R Z4304 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4412 u60 60) u124 124),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1187,(R (R Z5349 u60 60) u124 124),Z1187,Z1187⟩,⟨Z2159,Z6152,Z2159,Z2159⟩,Z2978⟩,⟨⟨(R u65 Z227 65),(R (R Z4915 u76 76) u78 78),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1404,(R (R Z5518 u60 60) u124 124),Z1404,Z1404⟩,⟨(R u109 Z2319 109),(R Z6552 u98 98),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3335⟩,⟨⟨Z574,(R (R Z5064 u78 78) u79 79),Z574,Z574⟩,⟨(R u93 Z1592 93),(R (R Z5677 u60 60) u124 124),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2528 49),(R Z7060 u104 104),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3644⟩,⟨⟨Z983,(R Z5194 u79 79),Z983,Z983⟩,⟨(R u45 Z1873 45),(R (R (R Z5835 u60 60) u103 103) u124 124),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2763,(R (R Z7510 u24 24) u88 88),Z2763,Z2763⟩,(R Z4064 u76 76)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4507,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u93 Z1287 93),Z5406,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2199,Z6267,Z2199,Z2199⟩,Z3037⟩,⟨⟨Z317,(R Z4960 u76 76),Z317,Z317⟩,⟨(R u29 Z1469 29),(R (R (R Z5563 u60 60) u103 103) u124 124),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2336 45),Z6666,(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3451⟩,⟨⟨(R Z692 u16 16),(R Z5096 u78 78),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1736,(R (R Z5705 u60 60) u124 124),Z1736,Z1736⟩,⟨(R u49 Z2579 49),Z7216,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3707⟩,⟨⟨Z1017,(R Z5229 u79 79),Z1017,Z1017⟩,⟨Z1960,(R (R (R Z5863 u60 60) u112 112) u124 124),Z1960,Z1960⟩,⟨Z2782,Z7583,Z2782,Z2782⟩,(R Z4130 u78 78)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4628 u103 103),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1333,(R Z5438 u112 112),Z1333,Z1333⟩,⟨Z2238,Z6434,Z2238,Z2238⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨Z455,(R Z5012 u76 76),Z455,Z455⟩,⟨(R u93 Z1492 93),(R Z5593 u112 112),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2397 45),(R Z6810 u104 104),(R u45 Z2397 45),(R u45 Z2397 45)⟩,Z3501⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5126 u78 78),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1817 u103 103),(R (R Z5787 u60 60) u124 124),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2617 113),Z7321,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3741⟩,⟨⟨(R u29 Z1044 29),(R (R Z5277 u79 79) u103 103),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z2001,(R Z5990 u98 98),Z2001,Z2001⟩,⟨Z2831,(R (R (R Z7662 u24 24) u88 88) u104 104),Z2831,Z2831⟩,(R Z4232 u79 79)⟩⟩,⟨⟨⟨(R Z163 u8 8),Z4692,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1360,(R Z5494 u112 112),Z1360,Z1360⟩,⟨(R Z2267 u60 60),(R (R Z6478 u24 24) u88 88),(R Z2267 u60 60),(R Z2267 u60 60)⟩,(R Z3259 u128 128)⟩,⟨⟨Z518,(R (R Z5042 u76 76) u112 112),Z518,Z518⟩,⟨(R u96 (R u93 Z1528 93) 96),Z5637,(R u96 (R u93 Z1528 93) 96),(R u96 (R u93 Z1528 93) 96)⟩,⟨(R u113 Z2512 113),(R Z6856 u104 104),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3575⟩,⟨⟨Z930,(R (R Z5173 u78 78) u112 112),Z930,Z930⟩,⟨Z1833,(R (R Z5814 u60 60) u124 124),Z1833,Z1833⟩,⟨(R Z2679 u124 124),(R Z7372 u104 104),(R Z2679 u124 124),(R Z2679 u124 124)⟩,Z3848⟩,⟨⟨Z1128,(R Z5302 u79 79),Z1128,Z1128⟩,⟨(R u45 Z2089 45),(R (R Z6054 u24 24) u88 88),(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨(R (R Z2887 u104 104) u128 128),Z7778,(R (R Z2887 u104 104) u128 128),(R (R Z2887 u104 104) u128 128)⟩,Z4334⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4358 u60 60) u124 124),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z1144 u88 88),(R (R (R Z5311 u60 60) u79 79) u124 124),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u109 Z2121 109),Z6066,(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R (R (R Z2892 u88 88) u104 104) u128 128)⟩,⟨⟨(R u72 Z173 72),(R (R Z4712 u60 60) u124 124),(R u72 Z173 72),(R u72 Z173 72)⟩,⟨Z1383,(R (R (R Z5500 u60 60) u112 112) u124 124),Z1383,Z1383⟩,⟨(R (R (R Z2294 u76 76) u112 112) u124 124),(R (R Z6488 u24 24) u88 88),(R (R (R Z2294 u76 76) u112 112) u124 124),(R (R (R Z2294 u76 76) u112 112) u124 124)⟩,(R u64 Z3267 64)⟩,⟨⟨Z536,(R (R (R (R Z5048 u60 60) u76 76) u112 112) u124 124),Z536,Z536⟩,⟨Z1553,(R Z5643 u112 112),Z1553,Z1553⟩,⟨(R u113 Z2517 113),Z6903,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3594⟩,⟨⟨Z936,(R Z5179 u78 78),Z936,Z936⟩,⟨Z1838,(R (R (R Z5820 u60 60) u103 103) u124 124),Z1838,Z1838⟩,⟨(R u113 Z2713 113),(R (R Z7489 u24 24) u88 88),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4458 u60 60) u124 124),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1196 u88 88),Z5373,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2166,(R Z6194 u98 98),Z2166,Z2166⟩,Z2991⟩,⟨⟨(R Z270 u8 8),(R (R (R Z4929 u76 76) u79 79) u103 103),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1412,(R (R Z5529 u60 60) u124 124),Z1412,Z1412⟩,⟨(R u109 Z2324 109),Z6574,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3357⟩,⟨⟨Z585,(R (R Z5071 u78 78) u79 79),Z585,Z585⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5686 u103 103),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2549 113),Z7103,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3671⟩,⟨⟨Z989,(R (R Z5203 u79 79) u112 112),Z989,Z989⟩,⟨Z1924,(R (R (R Z5844 u60 60) u112 112) u124 124),Z1924,Z1924⟩,⟨Z2771,(R Z7524 u98 98),Z2771,Z2771⟩,(R (R Z4092 u76 76) u103 103)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4578 u60 60) u124 124),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1307,(R (R Z5412 u60 60) u124 124),Z1307,Z1307⟩,⟨Z2214,(R (R Z6356 u24 24) u88 88),Z2214,Z2214⟩,Z3044⟩,⟨⟨(R u72 Z332 72),(R Z4967 u76 76),(R u72 Z332 72),(R u72 Z332 72)⟩,⟨(R u29 Z1476 29),Z5571,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2361 109),(R Z6740 u104 104),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3458⟩,⟨⟨Z742,(R Z5103 u78 78),Z742,Z742⟩,⟨Z1788,(R Z5756 u112 112),Z1788,Z1788⟩,⟨(R u49 Z2590 49),Z7246,(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3718⟩,⟨⟨Z1025,(R (R Z5242 u79 79) u112 112),Z1025,Z1025⟩,⟨(R Z1975 u98 98),(R Z5868 u112 112),(R Z1975 u98 98),(R Z1975 u98 98)⟩,⟨Z2787,(R (R (R Z7635 u24 24) u88 88) u104 104),Z2787,Z2787⟩,(R (R Z4160 u78 78) u103 103)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R (R Z4639 u60 60) u103 103) u124 124),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1344,(R (R Z5451 u60 60) u124 124),Z1344,Z1344⟩,⟨Z2243,(R (R (R Z6456 u24 24) u88 88) u98 98),Z2243,Z2243⟩,(R u64 Z3171 64)⟩,⟨⟨Z475,(R (R Z5021 u76 76) u103 103),Z475,Z475⟩,⟨(R u93 Z1497 93),Z5618,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u64 Z2449 64),(R (R Z6823 u24 24) u88 88),(R u64 Z2449 64),(R u64 Z2449 64)⟩,Z3540⟩,⟨⟨Z906,(R (R Z5152 u78 78) u112 112),Z906,Z906⟩,⟨Z1822,Z5796,Z1822,Z1822⟩,⟨(R Z2653 u60 60),(R (R Z7332 u24 24) u88 88),(R Z2653 u60 60),(R Z2653 u60 60)⟩,Z3761⟩,⟨⟨(R u93 Z1083 93),(R (R (R Z5287 u79 79) u103 103) u112 112),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z2035,Z6008,Z2035,Z2035⟩,⟨(R Z2839 u103 103),(R Z7692 u98 98),(R Z2839 u103 103),(R Z2839 u103 103)⟩,(R Z4247 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4367,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1148,Z5328,Z1148,Z1148⟩,⟨Z2138,Z6084,Z2138,Z2138⟩,(R u113 Z2928 113)⟩,⟨⟨Z183,(R (R Z4723 u60 60) u124 124),Z183,Z183⟩,⟨Z1390,(R (R Z5506 u60 60) u124 124),Z1390,Z1390⟩,⟨(R u45 Z2312 45),(R Z6534 u98 98),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3320⟩,⟨⟨(R (R Z560 u76 76) u79 79),(R (R (R Z5054 u60 60) u76 76) u124 124),(R (R Z560 u76 76) u79 79),(R (R Z560 u76 76) u79 79)⟩,⟨(R u29 Z1567 29),(R (R Z5647 u60 60) u124 124),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2521 113),(R Z6949 u98 98),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3632⟩,⟨⟨Z962,(R (R Z5183 u78 78) u112 112),Z962,Z962⟩,⟨Z1864,(R Z5824 u103 103),Z1864,Z1864⟩,⟨Z2731,(R (R Z7503 u24 24) u88 88),Z2731,Z2731⟩,Z3878⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4474,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1200,(R Z5385 u112 112),Z1200,Z1200⟩,⟨(R Z2184 u98 98),Z6224,(R Z2184 u98 98),(R Z2184 u98 98)⟩,(R Z2995 u124 124)⟩,⟨⟨(R u72 Z286 72),(R (R Z4936 u76 76) u79 79),(R u72 Z286 72),(R u72 Z286 72)⟩,⟨Z1421,Z5553,Z1421,Z1421⟩,⟨Z2329,Z6594,Z2329,Z2329⟩,Z3384⟩,⟨⟨(R Z590 u16 16),(R (R Z5083 u78 78) u112 112),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5693 u112 112),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2555 113),Z7138,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3679⟩,⟨⟨Z997,(R (R Z5214 u79 79) u103 103),Z997,Z997⟩,⟨Z1936,(R Z5853 u112 112),Z1936,Z1936⟩,⟨Z2775,Z7548,Z2775,Z2775⟩,(R (R (R Z4111 u60 60) u76 76) u124 124)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4592 u103 103),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1322,Z5419,Z1322,Z1322⟩,⟨Z2220,(R Z6412 u98 98),Z2220,Z2220⟩,(R Z3049 u124 124)⟩,⟨⟨(R u80 (R u72 Z384 72) 80),(R Z4985 u76 76),(R u80 (R u72 Z384 72) 80),(R u80 (R u72 Z384 72) 80)⟩,⟨(R u93 Z1485 93),Z5576,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2383 45),(R Z6756 u104 104),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3464⟩,⟨⟨(R Z748 u16 16),(R Z5111 u78 78),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1800,(R Z5764 u103 103),Z1800,Z1800⟩,⟨(R u113 Z2604 113),(R Z7265 u104 104),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3726⟩,⟨⟨Z1035,(R (R Z5250 u79 79) u103 103),Z1035,Z1035⟩,⟨Z1983,Z5886,Z1983,Z1983⟩,⟨Z2807,(R (R (R (R Z7644 u24 24) u88 88) u98 98) u104 104),Z2807,Z2807⟩,(R (R (R Z4179 u60 60) u78 78) u124 124)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4663 u60 60) u124 124),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1349,Z5475,Z1349,Z1349⟩,⟨Z2251,(R (R (R Z6464 u24 24) u88 88) u104 104),Z2251,Z2251⟩,(R Z3207 u128 128)⟩,⟨⟨(R (R Z507 u76 76) u78 78),(R (R (R Z5026 u60 60) u76 76) u124 124),(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,⟨(R u29 Z1505 29),(R Z5625 u103 103),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2505 49),(R Z6839 u98 98),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3563⟩,⟨⟨Z921,(R (R (R Z5162 u60 60) u78 78) u124 124),Z921,Z921⟩,⟨Z1826,(R (R Z5804 u60 60) u124 124),Z1826,Z1826⟩,⟨Z2666,(R (R Z7340 u24 24) u88 88),Z2666,Z2666⟩,Z3793⟩,⟨⟨Z1114,(R (R Z5293 u79 79) u112 112),Z1114,Z1114⟩,⟨Z2047,Z6024,Z2047,Z2047⟩,⟨(R u64 Z2845 64),(R Z7735 u98 98),(R u64 Z2845 64),(R u64 Z2845 64)⟩,Z4280⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4386,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1172 u24 24),Z5336,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z2156,(R (R Z6124 u24 24) u88 88),Z2156,Z2156⟩,Z2946⟩,⟨⟨(R u1 Z206 1),(R (R Z4728 u60 60) u124 124),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1395,(R Z5513 u103 103),Z1395,Z1395⟩,⟨(R u109 Z2316 109),(R Z6542 u98 98),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3327⟩,⟨⟨Z567,(R (R Z5059 u78 78) u79 79),Z567,Z567⟩,⟨(R u96 (R u93 Z1581 93) 96),(R (R Z5669 u60 60) u124 124),(R u96 (R u93 Z1581 93) 96),(R u96 (R u93 Z1581 93) 96)⟩,⟨(R u49 Z2525 49),(R Z7009 u104 104),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3639⟩,⟨⟨Z979,(R (R (R Z5187 u60 60) u78 78) u124 124),Z979,Z979⟩,⟨(R Z1868 u98 98),(R (R (R (R Z5829 u60 60) u103 103) u112 112) u124 124),(R Z1868 u98 98),(R Z1868 u98 98)⟩,⟨Z2750,(R (R Z7507 u24 24) u88 88),Z2750,Z2750⟩,Z3885⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4502 u60 60) u124 124),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1278,(R (R Z5400 u60 60) u124 124),Z1278,Z1278⟩,⟨Z2189,Z6258,Z2189,Z2189⟩,Z3011⟩,⟨⟨Z300,(R Z4946 u76 76),Z300,Z300⟩,⟨(R u96 Z1450 96),(R Z5560 u103 103),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u45 Z2333 45),Z6632,(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3432⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z5088 u78 78),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1733,(R (R (R Z5699 u60 60) u112 112) u124 124),Z1733,Z1733⟩,⟨(R u49 Z2576 49),Z7204,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3690⟩,⟨⟨Z1004,(R (R (R Z5219 u60 60) u79 79) u124 124),Z1004,Z1004⟩,⟨Z1945,(R (R Z5860 u60 60) u124 124),Z1945,Z1945⟩,⟨Z2779,(R (R Z7571 u24 24) u88 88),Z2779,Z2779⟩,(R (R Z4124 u78 78) u79 79)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4612 u60 60) u124 124),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1328,(R (R Z5428 u60 60) u124 124),Z1328,Z1328⟩,⟨Z2235,Z6424,Z2235,Z2235⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨(R u1 Z408 1),(R (R Z4997 u76 76) u112 112),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 Z1489 93),(R (R Z5584 u60 60) u124 124),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2393 45),Z6801,(R u45 Z2393 45),(R u45 Z2393 45)⟩,Z3495⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z5122 u78 78) u112 112),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1813 u103 103),(R (R (R Z5780 u60 60) u112 112) u124 124),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2614 113),Z7311,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3737⟩,⟨⟨(R Z1040 u88 88),(R (R (R Z5255 u60 60) u79 79) u124 124),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1996,Z5980,Z1996,Z1996⟩,⟨Z2820,(R (R Z7653 u24 24) u88 88),Z2820,Z2820⟩,(R Z4220 u79 79)⟩⟩,⟨⟨⟨Z141,(R (R Z4683 u60 60) u124 124),Z141,Z141⟩,⟨Z1355,(R (R Z5483 u103 103) u112 112),Z1355,Z1355⟩,⟨Z2260,(R (R Z6472 u24 24) u88 88),Z2260,Z2260⟩,(R u64 Z3216 64)⟩,⟨⟨Z512,(R (R Z5035 u76 76) u103 103),Z512,Z512⟩,⟨(R u29 Z1509 29),(R Z5630 u103 103),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2509 113),(R Z6848 u104 104),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3569⟩,⟨⟨Z927,(R (R (R Z5167 u78 78) u103 103) u112 112),Z927,Z927⟩,⟨Z1830,(R Z5810 u112 112),Z1830,Z1830⟩,⟨(R Z2675 u124 124),(R Z7362 u104 104),(R Z2675 u124 124),(R Z2675 u124 124)⟩,Z3800⟩,⟨⟨(R Z1119 u24 24),(R (R Z5298 u79 79) u112 112),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R Z2056 u8 8),Z6046,(R Z2056 u8 8),(R Z2056 u8 8)⟩,⟨Z2852,(R Z7770 u104 104),Z2852,Z2852⟩,Z4318⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4415,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1190,Z5357,Z1190,Z1190⟩,⟨Z2160,Z6171,Z2160,Z2160⟩,Z2979⟩,⟨⟨(R u65 Z232 65),(R (R (R Z4916 u76 76) u78 78) u112 112),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1406,(R Z5524 u103 103),Z1406,Z1406⟩,⟨(R u109 Z2320 109),(R Z6556 u98 98),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3337⟩,⟨⟨Z575,(R (R (R Z5065 u78 78) u79 79) u103 103),Z575,Z575⟩,⟨(R u93 Z1594 93),(R Z5681 u103 103),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2529 49),(R (R Z7083 u24 24) u88 88),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3645⟩,⟨⟨Z984,(R Z5198 u79 79),Z984,Z984⟩,⟨(R u109 Z1905 109),(R (R (R Z5836 u60 60) u103 103) u124 124),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2764,Z7517,Z2764,Z2764⟩,(R Z4066 u76 76)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4510,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u93 Z1292 93),(R Z5408 u112 112),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2209,Z6270,Z2209,Z2209⟩,Z3038⟩,⟨⟨Z320,(R (R Z4961 u76 76) u112 112),Z320,Z320⟩,⟨(R u29 Z1470 29),(R Z5564 u103 103),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2337 45),Z6676,(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3452⟩,⟨⟨(R Z693 u16 16),(R (R Z5097 u78 78) u112 112),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1737,(R (R Z5706 u60 60) u124 124),Z1737,Z1737⟩,⟨(R u49 Z2586 49),(R (R Z7227 u24 24) u88 88),(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3708⟩,⟨⟨Z1018,(R (R Z5230 u79 79) u112 112),Z1018,Z1018⟩,⟨(R (R Z1971 u98 98) u104 104),(R Z5864 u112 112),(R (R Z1971 u98 98) u104 104),(R (R Z1971 u98 98) u104 104)⟩,⟨Z2783,(R (R Z7589 u98 98) u104 104),Z2783,Z2783⟩,(R Z4132 u78 78)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4633 u103 103),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1335,Z5439,Z1335,Z1335⟩,⟨Z2239,Z6440,Z2239,Z2239⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨Z459,(R (R Z5013 u76 76) u103 103),Z459,Z459⟩,⟨(R u93 Z1493 93),(R (R Z5595 u60 60) u124 124),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2398 45),Z6813,(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3505⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5133 u78 78) u112 112),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1818,(R Z5790 u103 103),Z1818,Z1818⟩,⟨Z2628,(R Z7324 u104 104),Z2628,Z2628⟩,Z3756⟩,⟨⟨(R u93 Z1070 93),(R Z5279 u79 79),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z2003,(R Z5992 u98 98),Z2003,Z2003⟩,⟨(R Z2834 u103 103),(R (R (R Z7663 u24 24) u88 88) u104 104),(R Z2834 u103 103),(R Z2834 u103 103)⟩,(R Z4240 u79 79)⟩⟩,⟨⟨⟨(R Z164 u8 8),(R (R (R Z4698 u60 60) u112 112) u124 124),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1368,Z5495,Z1368,Z1368⟩,⟨(R Z2268 u60 60),(R (R Z6480 u24 24) u88 88),(R Z2268 u60 60),(R Z2268 u60 60)⟩,(R Z3260 u128 128)⟩,⟨⟨Z519,(R Z5043 u76 76),Z519,Z519⟩,⟨(R u96 (R u93 Z1530 93) 96),(R Z5638 u112 112),(R u96 (R u93 Z1530 93) 96),(R u96 (R u93 Z1530 93) 96)⟩,⟨(R u113 Z2513 113),(R Z6857 u104 104),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3577⟩,⟨⟨Z931,(R Z5174 u78 78),Z931,Z931⟩,⟨Z1834,(R (R Z5815 u60 60) u124 124),Z1834,Z1834⟩,⟨(R Z2680 u124 124),Z7378,(R Z2680 u124 124),(R Z2680 u124 124)⟩,Z3852⟩,⟨⟨Z1131,(R (R Z5303 u79 79) u112 112),Z1131,Z1131⟩,⟨Z2107,(R (R Z6056 u24 24) u88 88),Z2107,Z2107⟩,⟨(R (R Z2888 u88 88) u128 128),(R Z7797 u104 104),(R (R Z2888 u88 88) u128 128),(R (R Z2888 u88 88) u128 128)⟩,Z4336⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4359 u60 60) u124 124),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z1145 u88 88),Z5318,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u109 Z2122 109),(R Z6072 u104 104),(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R u49 Z2895 49)⟩,⟨⟨(R u72 Z174 72),Z4716,(R u72 Z174 72),(R u72 Z174 72)⟩,⟨Z1384,(R Z5501 u112 112),Z1384,Z1384⟩,⟨(R u45 Z2298 45),(R Z6496 u98 98),(R u45 Z2298 45),(R u45 Z2298 45)⟩,(R u64 Z3272 64)⟩,⟨⟨Z554,(R (R Z5049 u76 76) u112 112),Z554,Z554⟩,⟨(R u29 Z1564 29),(R (R (R Z5644 u60 60) u112 112) u124 124),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2518 113),Z6918,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3595⟩,⟨⟨Z941,(R (R (R Z5180 u60 60) u78 78) u124 124),Z941,Z941⟩,⟨Z1852,(R Z5821 u103 103),Z1852,Z1852⟩,⟨(R u113 Z2714 113),Z7496,(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3873⟩⟩,⟨⟨⟨Z35,(R (R Z4459 u60 60) u124 124),Z35,Z35⟩,⟨(R Z1197 u88 88),(R Z5374 u103 103),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2174,(R Z6196 u98 98),Z2174,Z2174⟩,Z2992⟩,⟨⟨(R u72 Z276 72),(R (R Z4931 u76 76) u79 79),(R u72 Z276 72),(R u72 Z276 72)⟩,⟨Z1413,Z5531,Z1413,Z1413⟩,⟨(R u109 Z2325 109),Z6578,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3359⟩,⟨⟨(R Z586 u16 16),(R Z5074 u78 78),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5688 u112 112),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2550 113),(R (R Z7107 u24 24) u88 88),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3672⟩,⟨⟨Z991,(R (R (R Z5205 u60 60) u79 79) u124 124),Z991,Z991⟩,⟨Z1925,(R (R Z5847 u60 60) u124 124),Z1925,Z1925⟩,⟨Z2772,(R Z7525 u98 98),Z2772,Z2772⟩,(R Z4094 u76 76)⟩⟩,⟨⟨⟨(R Z87 u98 98),(R (R Z4579 u60 60) u124 124),(R Z87 u98 98),(R Z87 u98 98)⟩,⟨Z1315,(R (R Z5415 u60 60) u124 124),Z1315,Z1315⟩,⟨Z2215,(R Z6362 u98 98),Z2215,Z2215⟩,Z3045⟩,⟨⟨(R (R Z352 u79 79) u103 103),(R (R Z4971 u76 76) u103 103),(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,⟨(R u29 Z1477 29),(R Z5572 u112 112),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2363 109),(R (R Z6752 u24 24) u88 88),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3460⟩,⟨⟨(R Z745 u16 16),(R (R Z5107 u78 78) u103 103),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨Z1789,Z5757,Z1789,Z1789⟩,⟨(R u49 Z2591 49),(R Z7248 u98 98),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3719⟩,⟨⟨Z1029,(R Z5243 u79 79),Z1029,Z1029⟩,⟨(R (R Z1976 u98 98) u104 104),(R (R Z5869 u60 60) u124 124),(R (R Z1976 u98 98) u104 104),(R (R Z1976 u98 98) u104 104)⟩,⟨Z2795,(R (R Z7637 u24 24) u88 88),Z2795,Z2795⟩,(R Z4164 u78 78)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R (R Z4640 u60 60) u103 103) u124 124),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1345,Z5452,Z1345,Z1345⟩,⟨Z2246,(R (R Z6458 u24 24) u88 88),Z2246,Z2246⟩,Z3183⟩,⟨⟨Z478,(R Z5022 u76 76),Z478,Z478⟩,⟨(R u93 Z1498 93),Z5619,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u64 Z2452 64),(R (R Z6824 u24 24) u88 88),(R u64 Z2452 64),(R u64 Z2452 64)⟩,Z3542⟩,⟨⟨Z907,(R (R (R Z5154 u60 60) u78 78) u124 124),Z907,Z907⟩,⟨Z1823,(R Z5797 u112 112),Z1823,Z1823⟩,⟨(R Z2654 u60 60),(R (R (R Z7335 u24 24) u88 88) u104 104),(R Z2654 u60 60),(R Z2654 u60 60)⟩,Z3763⟩,⟨⟨Z1091,(R (R Z5288 u79 79) u103 103),Z1091,Z1091⟩,⟨Z2038,Z6012,Z2038,Z2038⟩,⟨Z2840,(R Z7707 u104 104),Z2840,Z2840⟩,Z4254⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4370,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1167,Z5330,Z1167,Z1167⟩,⟨Z2145,Z6094,Z2145,Z2145⟩,(R u113 Z2933 113)⟩,⟨⟨(R u72 Z186 72),(R (R Z4724 u60 60) u124 124),(R u72 Z186 72),(R u72 Z186 72)⟩,⟨Z1391,(R (R Z5507 u60 60) u124 124),Z1391,Z1391⟩,⟨(R u109 Z2313 109),(R Z6536 u98 98),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3324⟩,⟨⟨(R (R Z561 u76 76) u79 79),(R (R (R Z5055 u60 60) u76 76) u124 124),(R (R Z561 u76 76) u79 79),(R (R Z561 u76 76) u79 79)⟩,⟨(R u29 Z1568 29),(R (R Z5650 u60 60) u124 124),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨Z2522,Z6952,Z2522,Z2522⟩,Z3633⟩,⟨⟨Z967,(R (R (R (R Z5184 u60 60) u78 78) u112 112) u124 124),Z967,Z967⟩,⟨(R (R Z1865 u98 98) u104 104),(R (R (R Z5825 u60 60) u103 103) u124 124),(R (R Z1865 u98 98) u104 104),(R (R Z1865 u98 98) u104 104)⟩,⟨Z2734,(R (R (R Z7504 u24 24) u88 88) u104 104),Z2734,Z2734⟩,Z3879⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4484 u103 103),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1254,(R (R Z5387 u60 60) u124 124),Z1254,Z1254⟩,⟨(R Z2186 u98 98),(R (R Z6246 u24 24) u88 88),(R Z2186 u98 98),(R Z2186 u98 98)⟩,(R Z2996 u124 124)⟩,⟨⟨(R u72 Z289 72),(R Z4938 u76 76),(R u72 Z289 72),(R u72 Z289 72)⟩,⟨Z1427,(R Z5554 u112 112),Z1427,Z1427⟩,⟨(R u45 Z2330 45),(R Z6602 u104 104),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3385⟩,⟨⟨(R Z591 u16 16),(R Z5084 u78 78),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5695 u60 60) u124 124),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2557 113),Z7154,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3680⟩,⟨⟨Z998,(R Z5215 u79 79),Z998,Z998⟩,⟨Z1937,(R (R (R Z5854 u60 60) u112 112) u124 124),Z1937,Z1937⟩,⟨Z2776,Z7550,Z2776,Z2776⟩,(R (R (R Z4112 u60 60) u76 76) u124 124)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4607,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1323,(R Z5423 u103 103),Z1323,Z1323⟩,⟨Z2223,Z6414,Z2223,Z2223⟩,(R Z3050 u124 124)⟩,⟨⟨(R u80 (R u72 Z390 72) 80),(R (R Z4986 u76 76) u112 112),(R u80 (R u72 Z390 72) 80),(R u80 (R u72 Z390 72) 80)⟩,⟨(R u93 Z1486 93),(R (R (R Z5578 u60 60) u112 112) u124 124),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2384 45),(R (R Z6767 u24 24) u88 88),(R u45 Z2384 45),(R u45 Z2384 45)⟩,Z3465⟩,⟨⟨Z750,(R (R (R Z5112 u60 60) u78 78) u124 124),Z750,Z750⟩,⟨Z1801,(R (R (R Z5765 u60 60) u103 103) u124 124),Z1801,Z1801⟩,⟨(R u113 Z2605 113),Z7275,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3729⟩,⟨⟨(R Z1036 u88 88),(R Z5251 u79 79),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1984,(R (R Z5907 u24 24) u88 88),Z1984,Z1984⟩,⟨Z2815,(R (R (R Z7645 u24 24) u88 88) u98 98),Z2815,Z2815⟩,(R (R (R Z4180 u60 60) u78 78) u124 124)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4664 u60 60) u124 124),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1352,(R Z5476 u112 112),Z1352,Z1352⟩,⟨Z2253,(R (R Z6466 u24 24) u88 88),Z2253,Z2253⟩,(R Z3208 u128 128)⟩,⟨⟨(R (R Z508 u76 76) u78 78),(R (R Z5030 u76 76) u103 103),(R (R Z508 u76 76) u78 78),(R (R Z508 u76 76) u78 78)⟩,⟨(R u29 Z1506 29),(R (R Z5627 u103 103) u112 112),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u113 Z2506 113),(R (R Z6840 u98 98) u104 104),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3564⟩,⟨⟨Z922,(R Z5163 u78 78),Z922,Z922⟩,⟨Z1827,(R Z5807 u112 112),Z1827,Z1827⟩,⟨Z2667,Z7346,Z2667,Z2667⟩,Z3794⟩,⟨⟨(R Z1116 u24 24),(R Z5294 u79 79),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R Z2052 u8 8),Z6032,(R Z2052 u8 8),(R Z2052 u8 8)⟩,⟨Z2846,(R (R Z7741 u98 98) u104 104),Z2846,Z2846⟩,(R Z4284 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4410 u60 60) u124 124),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1174,(R (R Z5337 u60 60) u124 124),Z1174,Z1174⟩,⟨Z2157,(R Z6132 u98 98),Z2157,Z2157⟩,Z2965⟩,⟨⟨(R u65 Z221 65),(R (R (R Z4904 u76 76) u78 78) u79 79),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1396,(R Z5516 u112 112),Z1396,Z1396⟩,⟨(R u109 Z2317 109),(R Z6546 u98 98),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3328⟩,⟨⟨Z569,(R (R Z5060 u78 78) u79 79),Z569,Z569⟩,⟨(R u96 (R u93 Z1583 93) 96),Z5674,(R u96 (R u93 Z1583 93) 96),(R u96 (R u93 Z1583 93) 96)⟩,⟨(R u49 Z2526 49),(R Z7011 u104 104),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3641⟩,⟨⟨Z980,(R (R (R Z5190 u60 60) u78 78) u124 124),Z980,Z980⟩,⟨(R Z1869 u104 104),(R (R Z5831 u103 103) u112 112),(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨Z2754,(R (R Z7508 u24 24) u88 88),Z2754,Z2754⟩,(R (R Z4056 u76 76) u79 79)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4503 u60 60) u124 124),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u93 Z1281 93),Z5401,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2197,(R Z6264 u104 104),Z2197,Z2197⟩,Z3018⟩,⟨⟨Z314,(R (R (R Z4949 u60 60) u76 76) u124 124),Z314,Z314⟩,⟨(R (R Z1463 u76 76) u124 124),(R (R Z5561 u103 103) u112 112),(R (R Z1463 u76 76) u124 124),(R (R Z1463 u76 76) u124 124)⟩,⟨(R u45 Z2334 45),Z6636,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3433⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z5093 u78 78),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1734,(R Z5701 u112 112),Z1734,Z1734⟩,⟨(R u49 Z2577 49),Z7208,(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3691⟩,⟨⟨Z1005,(R Z5220 u79 79),Z1005,Z1005⟩,⟨Z1946,(R (R Z5861 u60 60) u124 124),Z1946,Z1946⟩,⟨Z2780,(R (R Z7572 u24 24) u88 88),Z2780,Z2780⟩,(R Z4126 u78 78)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4618,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1329,Z5434,Z1329,Z1329⟩,⟨Z2236,Z6426,Z2236,Z2236⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨(R u65 Z434 65),(R (R (R Z4999 u60 60) u76 76) u124 124),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1490 93),(R (R Z5585 u60 60) u124 124),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2394 45),(R (R Z6806 u24 24) u88 88),(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3496⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5123 u78 78),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1814 u103 103),(R (R Z5783 u60 60) u124 124),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2615 113),Z7316,(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3738⟩,⟨⟨(R Z1041 u88 88),(R Z5256 u79 79),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1998,(R (R Z5982 u24 24) u88 88),Z1998,Z1998⟩,⟨Z2822,(R (R (R Z7660 u24 24) u88 88) u104 104),Z2822,Z2822⟩,(R (R Z4224 u79 79) u103 103)⟩⟩,⟨⟨⟨Z161,(R (R Z4684 u60 60) u124 124),Z161,Z161⟩,⟨Z1356,(R (R (R Z5485 u60 60) u103 103) u124 124),Z1356,Z1356⟩,⟨(R Z2263 u60 60),(R (R Z6474 u24 24) u88 88),(R Z2263 u60 60),(R Z2263 u60 60)⟩,Z3237⟩,⟨⟨Z513,(R (R Z5037 u76 76) u112 112),Z513,Z513⟩,⟨(R u29 Z1510 29),(R Z5633 u112 112),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u113 Z2510 113),Z6849,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3572⟩,⟨⟨Z928,(R (R Z5168 u78 78) u103 103),Z928,Z928⟩,⟨Z1831,(R (R Z5811 u60 60) u124 124),Z1831,Z1831⟩,⟨(R Z2676 u124 124),Z7363,(R Z2676 u124 124),(R Z2676 u124 124)⟩,Z3823⟩,⟨⟨Z1120,(R Z5299 u79 79),Z1120,Z1120⟩,⟨Z2083,Z6048,Z2083,Z2083⟩,⟨(R u64 Z2857 64),Z7776,(R u64 Z2857 64),(R u64 Z2857 64)⟩,Z4320⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4436,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1192,(R Z5358 u112 112),Z1192,Z1192⟩,⟨Z2161,Z6184,Z2161,Z2161⟩,Z2982⟩,⟨⟨Z244,(R (R (R (R Z4918 u60 60) u76 76) u78 78) u124 124),Z244,Z244⟩,⟨Z1407,Z5525,Z1407,Z1407⟩,⟨(R u109 Z2321 109),(R Z6564 u98 98),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3351⟩,⟨⟨Z579,(R (R (R Z5068 u78 78) u79 79) u112 112),Z579,Z579⟩,⟨(R u96 (R u80 Z1638 80) 96),(R (R Z5682 u103 103) u112 112),(R u96 (R u80 Z1638 80) 96),(R u96 (R u80 Z1638 80) 96)⟩,⟨(R u49 Z2530 49),(R Z7085 u98 98),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3647⟩,⟨⟨Z985,(R Z5199 u79 79),Z985,Z985⟩,⟨(R u109 Z1906 109),Z5839,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2768,Z7518,Z2768,Z2768⟩,(R Z4068 u76 76)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4556,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u93 Z1293 93),(R (R (R Z5409 u60 60) u112 112) u124 124),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2210,Z6272,Z2210,Z2210⟩,Z3041⟩,⟨⟨(R Z322 u8 8),(R (R (R Z4963 u60 60) u76 76) u124 124),(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R u29 Z1472 29),(R Z5567 u112 112),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u45 Z2338 45),Z6680,(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3454⟩,⟨⟨(R Z694 u16 16),(R Z5098 u78 78),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1765,Z5707,Z1765,Z1765⟩,⟨(R u49 Z2587 49),(R (R Z7231 u24 24) u88 88),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3710⟩,⟨⟨Z1019,(R (R (R Z5232 u60 60) u79 79) u124 124),Z1019,Z1019⟩,⟨(R (R Z1972 u98 98) u104 104),(R Z5865 u112 112),(R (R Z1972 u98 98) u104 104),(R (R Z1972 u98 98) u104 104)⟩,⟨Z2784,(R Z7605 u104 104),Z2784,Z2784⟩,(R Z4136 u78 78)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4635 u103 103),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1336,(R (R Z5440 u60 60) u124 124),Z1336,Z1336⟩,⟨Z2240,(R (R Z6450 u24 24) u88 88),Z2240,Z2240⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨Z469,(R Z5014 u76 76),Z469,Z469⟩,⟨(R u93 Z1494 93),Z5597,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2420 109),(R (R Z6818 u24 24) u88 88),(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3506⟩,⟨⟨Z883,(R (R (R Z5135 u60 60) u78 78) u124 124),Z883,Z883⟩,⟨Z1819,(R (R Z5791 u103 103) u112 112),Z1819,Z1819⟩,⟨(R Z2649 u60 60),Z7325,(R Z2649 u60 60),(R Z2649 u60 60)⟩,Z3758⟩,⟨⟨(R u93 Z1076 93),(R (R Z5280 u79 79) u112 112),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z2031,(R Z5998 u104 104),Z2031,Z2031⟩,⟨(R Z2836 u103 103),(R (R Z7667 u24 24) u88 88),(R Z2836 u103 103),(R Z2836 u103 103)⟩,(R (R (R Z4242 u60 60) u79 79) u124 124)⟩⟩,⟨⟨⟨Z165,(R (R (R Z4699 u60 60) u112 112) u124 124),Z165,Z165⟩,⟨Z1369,(R (R Z5496 u60 60) u124 124),Z1369,Z1369⟩,⟨Z2270,(R (R Z6482 u24 24) u88 88),Z2270,Z2270⟩,(R Z3261 u128 128)⟩,⟨⟨Z522,(R (R (R Z5044 u60 60) u76 76) u124 124),Z522,Z522⟩,⟨(R u93 Z1531 93),Z5639,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2514 113),Z6863,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3578⟩,⟨⟨Z932,(R (R (R Z5175 u60 60) u78 78) u124 124),Z932,Z932⟩,⟨Z1835,(R Z5817 u103 103),Z1835,Z1835⟩,⟨Z2681,Z7379,Z2681,Z2681⟩,Z3854⟩,⟨⟨Z1140,(R (R (R (R Z5304 u60 60) u79 79) u112 112) u124 124),Z1140,Z1140⟩,⟨(R u109 Z2110 109),Z6058,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R (R Z2889 u88 88) u104 104),(R Z7800 u104 104),(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩,Z4355⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4360 u60 60) u124 124),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1146,(R Z5322 u112 112),Z1146,Z1146⟩,⟨(R u109 Z2128 109),Z6078,(R u109 Z2128 109),(R u109 Z2128 109)⟩,(R u49 Z2901 49)⟩,⟨⟨(R u72 Z179 72),Z4720,(R u72 Z179 72),(R u72 Z179 72)⟩,⟨Z1385,(R Z5502 u112 112),Z1385,Z1385⟩,⟨(R u45 Z2300 45),(R Z6504 u104 104),(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R u64 Z3278 64)⟩,⟨⟨Z558,(R (R Z5050 u76 76) u112 112),Z558,Z558⟩,⟨(R u29 Z1565 29),(R Z5645 u112 112),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2519 113),(R (R Z6947 u24 24) u88 88),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3613⟩,⟨⟨Z959,(R Z5181 u78 78),Z959,Z959⟩,⟨Z1853,(R Z5822 u103 103),Z1853,Z1853⟩,⟨(R u113 Z2719 113),(R (R Z7501 u24 24) u88 88),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3874⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4460 u60 60) u124 124),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1198 u88 88),Z5376,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2175,Z6212,Z2175,Z2175⟩,(R Z2993 u124 124)⟩,⟨⟨(R u72 Z277 72),(R (R (R Z4932 u76 76) u79 79) u112 112),(R u72 Z277 72),(R u72 Z277 72)⟩,⟨Z1415,(R Z5543 u103 103),Z1415,Z1415⟩,⟨(R u109 Z2326 109),Z6580,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3373⟩,⟨⟨(R Z587 u16 16),(R Z5079 u78 78),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5690 u60 60) u124 124),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2552 113),(R (R Z7129 u98 98) u104 104),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3674⟩,⟨⟨Z992,(R Z5209 u79 79),Z992,Z992⟩,⟨Z1931,(R (R Z5850 u60 60) u124 124),Z1931,Z1931⟩,⟨Z2773,(R Z7529 u98 98),Z2773,Z2773⟩,(R Z4096 u76 76)⟩⟩,⟨⟨⟨Z88,(R (R Z4580 u60 60) u124 124),Z88,Z88⟩,⟨Z1316,(R (R Z5416 u60 60) u124 124),Z1316,Z1316⟩,⟨Z2217,(R (R Z6402 u24 24) u88 88),Z2217,Z2217⟩,(R Z3046 u124 124)⟩,⟨⟨(R u72 Z380 72),(R (R (R Z4976 u60 60) u76 76) u124 124),(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R u29 Z1483 29),Z5573,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R (R Z2381 u78 78) u112 112),(R Z6754 u98 98),(R (R Z2381 u78 78) u112 112),(R (R Z2381 u78 78) u112 112)⟩,Z3462⟩,⟨⟨(R Z746 u16 16),(R Z5108 u78 78),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1791,(R (R Z5758 u60 60) u124 124),Z1791,Z1791⟩,⟨(R u113 Z2602 113),(R (R Z7249 u98 98) u104 104),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3724⟩,⟨⟨Z1030,(R (R (R Z5244 u60 60) u79 79) u124 124),Z1030,Z1030⟩,⟨Z1978,(R (R Z5870 u60 60) u124 124),Z1978,Z1978⟩,⟨Z2797,(R (R Z7638 u24 24) u88 88),Z2797,Z2797⟩,(R Z4176 u78 78)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4644 u103 103),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1347,Z5464,Z1347,Z1347⟩,⟨Z2247,(R (R Z6460 u24 24) u88 88),Z2247,Z2247⟩,(R Z3205 u128 128)⟩,⟨⟨Z495,(R Z5023 u76 76),Z495,Z495⟩,⟨(R u93 Z1499 93),(R Z5620 u112 112),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R Z2457 u16 16),(R (R Z6826 u24 24) u88 88),(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3560⟩,⟨⟨Z908,(R Z5158 u78 78),Z908,Z908⟩,⟨Z1824,Z5798,Z1824,Z1824⟩,⟨Z2660,(R (R Z7336 u24 24) u88 88),Z2660,Z2660⟩,Z3767⟩,⟨⟨Z1095,(R (R (R (R Z5289 u60 60) u79 79) u103 103) u124 124),Z1095,Z1095⟩,⟨Z2041,Z6016,Z2041,Z2041⟩,⟨Z2841,(R (R Z7733 u98 98) u104 104),Z2841,Z2841⟩,Z4256⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4372,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1169 u24 24),(R Z5332 u103 103),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z2150,Z6118,Z2150,Z2150⟩,(R u113 Z2934 113)⟩,⟨⟨(R Z191 u76 76),(R (R Z4726 u60 60) u124 124),(R Z191 u76 76),(R Z191 u76 76)⟩,⟨Z1392,Z5509,Z1392,Z1392⟩,⟨(R u109 Z2314 109),(R (R Z6538 u98 98) u104 104),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3325⟩,⟨⟨(R (R Z563 u76 76) u79 79),(R (R Z5057 u78 78) u79 79),(R (R Z563 u76 76) u79 79),(R (R Z563 u76 76) u79 79)⟩,⟨(R u29 Z1569 29),(R (R Z5651 u60 60) u124 124),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 Z2523 49),(R (R Z6979 u24 24) u88 88),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3635⟩,⟨⟨Z968,(R (R Z5185 u78 78) u112 112),Z968,Z968⟩,⟨(R (R Z1866 u98 98) u104 104),(R Z5826 u103 103),(R (R Z1866 u98 98) u104 104),(R (R Z1866 u98 98) u104 104)⟩,⟨Z2748,(R (R Z7505 u24 24) u88 88),Z2748,Z2748⟩,Z3880⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4492,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u29 Z1255 29),(R (R Z5392 u103 103) u112 112),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R Z2187 u98 98),(R (R Z6248 u24 24) u88 88),(R Z2187 u98 98),(R Z2187 u98 98)⟩,(R Z2998 u124 124)⟩,⟨⟨Z292,(R Z4942 u76 76),Z292,Z292⟩,⟨(R u96 Z1440 96),Z5555,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u45 Z2331 45),(R Z6606 u104 104),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3422⟩,⟨⟨Z618,(R (R (R Z5085 u60 60) u78 78) u124 124),Z618,Z618⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5696,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2574 u98 98),(R (R Z7176 u24 24) u88 88),(R Z2574 u98 98),(R Z2574 u98 98)⟩,Z3684⟩,⟨⟨Z999,(R Z5216 u79 79),Z999,Z999⟩,⟨Z1940,(R (R Z5857 u60 60) u124 124),Z1940,Z1940⟩,⟨Z2777,(R (R Z7567 u24 24) u88 88),Z2777,Z2777⟩,(R Z4116 u76 76)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4608,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1324,(R Z5426 u112 112),Z1324,Z1324⟩,⟨Z2224,(R Z6418 u104 104),Z2224,Z2224⟩,Z3051⟩,⟨⟨(R (R (R u72 Z402 72) u88 88) u104 104),(R (R (R Z4988 u60 60) u76 76) u124 124),(R (R (R u72 Z402 72) u88 88) u104 104),(R (R (R u72 Z402 72) u88 88) u104 104)⟩,⟨(R u93 Z1487 93),(R Z5580 u112 112),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2385 45),Z6772,(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3467⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5114 u78 78),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1811,(R (R Z5771 u60 60) u124 124),Z1811,Z1811⟩,⟨(R u113 Z2612 113),(R (R Z7308 u24 24) u88 88),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3733⟩,⟨⟨(R Z1037 u88 88),(R Z5252 u79 79),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1987,Z5960,Z1987,Z1987⟩,⟨Z2817,(R (R (R Z7646 u24 24) u88 88) u98 98),Z2817,Z2817⟩,(R Z4184 u78 78)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4668,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1353,(R (R Z5478 u60 60) u124 124),Z1353,Z1353⟩,⟨Z2255,(R (R Z6468 u24 24) u88 88),Z2255,Z2255⟩,Z3209⟩,⟨⟨(R Z509 u76 76),(R (R Z5032 u76 76) u103 103),(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R u29 Z1507 29),(R Z5628 u103 103),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2507 113),(R Z6841 u98 98),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3566⟩,⟨⟨Z923,(R Z5164 u78 78),Z923,Z923⟩,⟨Z1828,(R (R (R Z5808 u60 60) u112 112) u124 124),Z1828,Z1828⟩,⟨Z2670,(R (R Z7354 u98 98) u104 104),Z2670,Z2670⟩,Z3795⟩,⟨⟨(R Z1117 u24 24),(R (R (R Z5295 u60 60) u79 79) u124 124),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R Z2053 u8 8),Z6034,(R Z2053 u8 8),(R Z2053 u8 8)⟩,⟨(R u64 Z2848 64),(R (R Z7742 u98 98) u104 104),(R u64 Z2848 64),(R u64 Z2848 64)⟩,(R (R Z4302 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4411 u60 60) u124 124),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1186,Z5343,Z1186,Z1186⟩,⟨Z2158,(R Z6140 u104 104),Z2158,Z2158⟩,(R Z2970 u60 60)⟩,⟨⟨(R u65 Z226 65),(R (R Z4912 u76 76) u78 78),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1401,Z5517,Z1401,Z1401⟩,⟨(R u109 Z2318 109),(R Z6548 u98 98),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3333⟩,⟨⟨Z573,(R (R Z5061 u78 78) u79 79),Z573,Z573⟩,⟨(R u93 Z1590 93),(R Z5675 u112 112),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2527 49),Z7055,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3642⟩,⟨⟨Z981,(R (R (R Z5191 u60 60) u78 78) u124 124),Z981,Z981⟩,⟨(R (R Z1870 u98 98) u104 104),(R (R (R Z5832 u60 60) u103 103) u124 124),(R (R Z1870 u98 98) u104 104),(R (R Z1870 u98 98) u104 104)⟩,⟨Z2762,(R (R Z7509 u24 24) u88 88),Z2762,Z2762⟩,(R Z4062 u76 76)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4504 u60 60) u124 124),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u93 Z1286 93),(R (R Z5405 u60 60) u124 124),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2198,Z6266,Z2198,Z2198⟩,(R Z3020 u60 60)⟩,⟨⟨Z315,(R Z4957 u76 76),Z315,Z315⟩,⟨(R u29 Z1468 29),(R Z5562 u103 103),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2335 45),Z6656,(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3434⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z5094 u78 78) u103 103),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1735,(R (R Z5702 u60 60) u124 124),Z1735,Z1735⟩,⟨(R u49 Z2578 49),Z7213,(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3706⟩,⟨⟨Z1009,(R (R Z5227 u79 79) u103 103),Z1009,Z1009⟩,⟨Z1948,Z5862,Z1948,Z1948⟩,⟨Z2781,(R (R Z7575 u24 24) u88 88),Z2781,Z2781⟩,(R Z4128 u78 78)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4619,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1330,(R Z5435 u103 103),Z1330,Z1330⟩,⟨Z2237,Z6432,Z2237,Z2237⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨(R u65 Z447 65),(R Z5000 u76 76),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u93 Z1491 93),(R Z5590 u103 103),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2395 45),Z6807,(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3498⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R (R Z5124 u60 60) u78 78) u124 124),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1815,(R (R Z5786 u60 60) u124 124),Z1815,Z1815⟩,⟨(R u113 Z2616 113),(R (R Z7320 u24 24) u88 88),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3739⟩,⟨⟨Z1042,(R (R (R Z5274 u60 60) u79 79) u124 124),Z1042,Z1042⟩,⟨Z1999,(R (R Z5984 u24 24) u88 88),Z1999,Z1999⟩,⟨Z2828,(R (R (R Z7661 u24 24) u88 88) u104 104),Z2828,Z2828⟩,(R Z4228 u79 79)⟩⟩,⟨⟨⟨(R Z162 u8 8),Z4687,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1358,(R (R Z5491 u60 60) u124 124),Z1358,Z1358⟩,⟨(R Z2266 u60 60),(R (R Z6476 u24 24) u88 88),(R Z2266 u60 60),(R Z2266 u60 60)⟩,(R Z3258 u128 128)⟩,⟨⟨Z517,(R (R (R Z5039 u60 60) u76 76) u124 124),Z517,Z517⟩,⟨(R u96 (R u93 Z1527 93) 96),(R (R Z5635 u60 60) u124 124),(R u96 (R u93 Z1527 93) 96),(R u96 (R u93 Z1527 93) 96)⟩,⟨(R u113 Z2511 113),Z6850,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3574⟩,⟨⟨Z929,(R (R (R (R Z5169 u60 60) u78 78) u103 103) u124 124),Z929,Z929⟩,⟨Z1832,Z5813,Z1832,Z1832⟩,⟨(R Z2678 u124 124),(R Z7370 u104 104),(R Z2678 u124 124),(R Z2678 u124 124)⟩,Z3830⟩,⟨⟨(R Z1121 u24 24),(R (R (R Z5300 u60 60) u79 79) u124 124),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R u45 Z2084 45),Z6050,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2867,Z7777,Z2867,Z2867⟩,Z4332⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4440 u103 103),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1193,(R (R Z5360 u60 60) u124 124),Z1193,Z1193⟩,⟨Z2162,(R (R Z6186 u24 24) u88 88),Z2162,Z2162⟩,Z2989⟩,⟨⟨Z247,(R (R Z4919 u76 76) u78 78),Z247,Z247⟩,⟨Z1408,Z5526,Z1408,Z1408⟩,⟨(R u109 Z2322 109),(R Z6570 u104 104),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3352⟩,⟨⟨Z580,(R (R Z5069 u78 78) u79 79),Z580,Z580⟩,⟨(R u96 (R u80 Z1644 80) 96),(R Z5683 u103 103),(R u96 (R u80 Z1644 80) 96),(R u96 (R u80 Z1644 80) 96)⟩,⟨(R u49 Z2531 49),(R (R Z7095 u24 24) u88 88),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3649⟩,⟨⟨Z986,(R (R Z5200 u79 79) u103 103),Z986,Z986⟩,⟨(R u109 Z1917 109),(R (R Z5840 u60 60) u124 124),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2769,Z7520,Z2769,Z2769⟩,(R Z4081 u76 76)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4560 u103 103),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u93 Z1299 93),(R Z5410 u112 112),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2211,Z6278,Z2211,Z2211⟩,Z3042⟩,⟨⟨(R Z323 u8 8),(R Z4964 u76 76),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u29 Z1473 29),Z5568,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2339 45),Z6694,(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3455⟩,⟨⟨(R Z695 u16 16),(R (R (R Z5099 u60 60) u78 78) u124 124),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1786,(R Z5753 u103 103),Z1786,Z1786⟩,⟨(R u49 Z2588 49),Z7239,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3715⟩,⟨⟨Z1023,(R Z5238 u79 79),Z1023,Z1023⟩,⟨(R (R Z1973 u98 98) u104 104),(R (R (R Z5866 u60 60) u112 112) u124 124),(R (R Z1973 u98 98) u104 104),(R (R Z1973 u98 98) u104 104)⟩,⟨Z2785,(R Z7608 u104 104),Z2785,Z2785⟩,(R Z4140 u78 78)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4636 u103 103),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1337,Z5442,Z1337,Z1337⟩,⟨Z2241,(R (R Z6452 u24 24) u88 88),Z2241,Z2241⟩,Z3158⟩,⟨⟨Z471,(R Z5015 u76 76),Z471,Z471⟩,⟨(R u93 Z1495 93),Z5608,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R (R (R Z2433 u79 79) u103 103) u112 112),(R (R (R Z6821 u24 24) u88 88) u104 104),(R (R (R Z2433 u79 79) u103 103) u112 112),(R (R (R Z2433 u79 79) u103 103) u112 112)⟩,Z3528⟩,⟨⟨Z894,(R Z5148 u78 78),Z894,Z894⟩,⟨Z1820,(R Z5792 u103 103),Z1820,Z1820⟩,⟨Z2651,Z7327,Z2651,Z2651⟩,Z3759⟩,⟨⟨(R u93 Z1077 93),(R (R (R Z5282 u60 60) u79 79) u124 124),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z2032,(R Z6000 u104 104),Z2032,Z2032⟩,⟨(R Z2837 u103 103),(R (R Z7670 u24 24) u88 88),(R Z2837 u103 103),(R Z2837 u103 103)⟩,(R (R (R Z4243 u60 60) u79 79) u124 124)⟩⟩,⟨⟨⟨(R Z166 u8 8),(R (R (R Z4700 u60 60) u112 112) u124 124),(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z1380,Z5497,Z1380,Z1380⟩,⟨(R (R (R Z2291 u76 76) u112 112) u124 124),(R (R Z6484 u24 24) u88 88),(R (R (R Z2291 u76 76) u112 112) u124 124),(R (R (R Z2291 u76 76) u112 112) u124 124)⟩,Z3263⟩,⟨⟨Z525,(R Z5045 u76 76),Z525,Z525⟩,⟨(R u93 Z1533 93),(R (R Z5640 u60 60) u124 124),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2515 113),Z6864,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3589⟩,⟨⟨Z933,(R Z5176 u78 78),Z933,Z933⟩,⟨Z1836,(R (R Z5818 u103 103) u112 112),Z1836,Z1836⟩,⟨(R u49 Z2682 49),Z7380,(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3861⟩,⟨⟨(R Z1142 u88 88),(R (R (R Z5307 u60 60) u79 79) u124 124),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u109 Z2115 109),(R Z6062 u98 98),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R (R (R Z2890 u88 88) u104 104) u128 128),(R Z7803 u104 104),(R (R (R Z2890 u88 88) u104 104) u128 128),(R (R (R Z2890 u88 88) u104 104) u128 128)⟩,Z4356⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24333 ok24333)

import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1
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
private def s15775 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 17046683760) (lf 57349) (lf 57349)) (lf 26941189316623) (lf 1843423) (lf 10469531676)) (node (node (lf 1006739467) (lf 8707836055084459556872) (lf 1006739467) (lf 1006739467)) (lf 4362543157) (lf 128108407095464) (lf 6420241635954756255760)) (node (node (lf 954862087519248530) (lf 6493929535256949604372) (lf 954862087519248530) (lf 954862087519248530)) (lf 57729259986953) (lf 8389566557) (lf 1134992876326748188)) (node (node (lf 123158188490896) (lf 9002839867066505691184) (lf 123158188490896) (lf 123158188490896)) (lf 9003002018649834406084) (lf 3457325) (lf 138550143057966))) (node (node (node (lf 7158066364012550996100) (lf 8707502788712033533960) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 35737416622125) (lf 1925315) (lf 12080930868)) (node (node (lf 17043571204107) (lf 6493992581253686394892) (lf 17043571204107) (lf 17043571204107)) (lf 1482909) (lf 17114718439) (lf 864770300809052176)) (node (node (lf 118209782145159) (lf 9002983966861419020308) (lf 118209782145159) (lf 118209782145159)) (lf 1679563) (lf 8389533761) (lf 117658348077086)) (node (node (lf 10846928735012479320070) (lf 9076861030542101807152) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 6510288981) (lf 3178821) (lf 138550545711156))) (node (node (node (lf 10000375941) (lf 7969732104954111623176) (lf 10000375941) (lf 10000375941)) (lf 864788446912544912) (lf 16443580645) (lf 14362632278)) (node (node (lf 9346855575561) (lf 8560262104693537964044) (lf 9346855575561) (lf 9346855575561)) (lf 1441187619047669808) (lf 16443662547) (lf 86871887822876)) (node (node (lf 1261056277933621256) (lf 792723699068698660) (lf 1261056277933621256) (lf 1261056277933621256)) (lf 1679561) (lf 3162383) (lf 810742498443296812)) (node (node (lf 128105521160359) (lf 1098986069003124804) (lf 128105521160359) (lf 128105521160359)) (lf 122060556353738) (lf 3375457) (lf 117660629778496))) (node (node (node (lf 9597689991) (lf 9076590792574226530312) (lf 9597689991) (lf 9597689991)) (lf 134702322458773) (lf 16040927463) (lf 16912769148)) (node (node (lf 9731940489) (lf 882783596988366862) (lf 9731940489) (lf 9731940489)) (lf 8412670172896167502018) (lf 2023543) (lf 9371810766343270563868)) (node (node (lf 10671546511) (lf 8560262117887677497380) (lf 10671546511) (lf 10671546511)) (lf 1744981) (lf 3440927) (lf 139649520484396)) (node (node (lf 3154485291) (lf 9003056061838852423768) (lf 3154485291) (lf 3154485291)) (lf 6510338135) (lf 3277175) (lf 138552156323916)))) (node (node (node (node (lf 1204357) (lf 1108015258960576620) (lf 1204357) (lf 1204357)) (lf 34637770711055) (lf 876647) (lf 13087522846)) (node (node (lf 42333143965709) (lf 8781695088973470040072) (lf 42333143965709) (lf 42333143965709)) (lf 106115288719529) (lf 62129722466349) (lf 94567664025616)) (node (node (lf 1237015) (lf 6789194534027151147028) (lf 1237015) (lf 1237015)) (lf 57730333745161) (lf 8523800687) (lf 7527046288075924013086)) (node (node (lf 1368227) (lf 8707746005082144538672) (lf 1368227) (lf 1368227)) (lf 1761367) (lf 3424565) (lf 105565196386356))) (node (node (node (lf 2483101701) (lf 6124985639985762959368) (lf 2483101701) (lf 2483101701)) (lf 62126769446959) (lf 8929278100447367282850) (lf 12885450816)) (node (node (lf 25840603766799) (lf 6789194529629104635916) (lf 25840603766799) (lf 25840603766799)) (lf 2072733) (lf 7584211053) (lf 918813496337596432)) (node (node (lf 963870385950048390) (lf 7231916392896497319958) (lf 963870385950048390) (lf 963870385950048390)) (lf 59928551661581) (lf 3219847) (lf 138549069316126)) (node (node (lf 100617059377319) (lf 8560172056890246201400) (lf 100617059377319) (lf 100617059377319)) (lf 123709622509781) (lf 3342661) (lf 116560447045686))) (node (node (node (lf 13221666949) (lf 9002749773083725561864) (lf 13221666949) (lf 13221666949)) (lf 31339638464533) (lf 15906676933) (lf 15033720928)) (node (node (lf 10035244958226898321416) (lf 8781713105571002810380) (lf 10035244958226898321416) (lf 10035244958226898321416)) (lf 565315) (lf 13724936101522781667380) (lf 94568469331996)) (node (node (lf 1286173) (lf 9002803831672416895012) (lf 1286173) (lf 1286173)) (lf 1646737) (lf 3408145) (lf 7896071249239915102252)) (node (node (lf 128104984289445) (lf 8707908145663846449220) (lf 128104984289445) (lf 128104984289445)) (lf 8389369941) (lf 3309923) (lf 138551351017536))) (node (node (node (lf 11208351879) (lf 882780298453483528) (lf 11208351879) (lf 11208351879)) (lf 93694038668630720082395158) (lf 16577781927) (lf 17047249022)) (node (node (lf 1187977) (lf 9002893891570336563214) (lf 1187977) (lf 1187977)) (lf 8412670172895966150788) (lf 140204310323415) (lf 9298077833243826683932)) (node (node (lf 15100797085) (lf 9002803832771928522790) (lf 15100797085) (lf 15100797085)) (lf 134704738771155) (lf 3195173) (lf 7896071250339426730030)) (node (node (lf 59926672416805) (lf 9076861061328427384936) (lf 59926672416805) (lf 59926672416805)) (lf 8523603999) (lf 3416479) (lf 14227996756)))) (node (node (node (node (lf 1204359) (lf 7231754255613330292744) (lf 1204359) (lf 1204359)) (lf 97318524477583) (lf 1925349) (lf 1376419)) (node (node (lf 81000834017446539126980612) (lf 9076861008551869251592) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (lf 516147) (lf 139104127590605) (lf 8264925050528321617936)) (node (node (lf 5838725143) (lf 9002803822876323872788) (lf 5838725143) (lf 5838725143)) (lf 128107668906181) (lf 140204243271902) (lf 98966650126366)) (node (node (lf 10773348923200854310916) (lf 1062946276331012144) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 135804116164759) (lf 3506487) (lf 8265096207105371308084))) (node (node (node (lf 4630618117) (lf 8559955857719852957704) (lf 4630618117) (lf 4630618117)) (lf 62125695672337) (lf 7047258181) (lf 1144021520621748288)) (node (node (lf 96217938927759) (lf 9002803818478277361676) (lf 96217938927759) (lf 96217938927759)) (lf 4228309039) (lf 7584210993) (lf 116557896908816)) (node (node (lf 5972877333) (lf 8707691947592964833302) (lf 5972877333) (lf 5972877333)) (lf 13758980237) (lf 3514795) (lf 15033761888)) (node (node (lf 8486322024707295297670) (lf 1062950674377523256) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 123159866671304) (lf 3260743) (lf 9298167919530025418806))) (node (node (node (lf 2617319431) (lf 9002758780282980319240) (lf 2617319431) (lf 2617319431)) (lf 11363446580124630417428) (lf 1892455) (lf 1144037463741677664)) (node (node (lf 97316511015053) (lf 6493992582353198022670) (lf 97316511015053) (lf 97316511015053)) (lf 1663171) (lf 139104664576213) (lf 7084360458003596869660)) (node (node (lf 1279072873654468620) (lf 8707691955289546227748) (lf 1279072873654468620) (lf 1279072873654468620)) (lf 15101173905) (lf 3375389) (lf 109962706092076)) (node (node (lf 101716705222793) (lf 1062968266563715142) (lf 101716705222793) (lf 101716705222793)) (lf 8389369885) (lf 3342697) (lf 13422690376))) (node (node (node (lf 9740205138888510980100) (lf 9002893888271801679880) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 135801968320663) (lf 1621353597059760200) (lf 7822122127965194256400)) (node (node (lf 10134659219) (lf 1098956382189174798) (lf 10134659219) (lf 10134659219)) (lf 98531217821732469624815622) (lf 1144050111280365782) (lf 116558702215196)) (node (node (lf 12953297041) (lf 972868784883286054) (lf 12953297041) (lf 12953297041)) (lf 134705007239381) (lf 3326245) (lf 9298059828740921819182)) (node (lf 11068532859376786292748) (lf 1827031) (lf 864780748316999696) (lf 14362214486)))) (node (node (node (node (lf 1335435) (lf 5460875831733246869512) (lf 1335435) (lf 1335435)) (lf 130853696299174) (lf 1925351) (lf 94568939651116)) (node (node (lf 7527046280383705464964) (lf 6493920523659648335884) (lf 7527046280383705464964) (lf 7527046280383705464964)) (lf 1581229) (lf 1135037413527748780) (lf 7084360451406527102992)) (node (node (lf 118208171532435) (lf 8560172037099036901396) (lf 118208171532435) (lf 118208171532435)) (lf 14564270217) (lf 8523751521) (lf 918821192918990878)) (node (node (lf 8412490009117514285188) (lf 8560262124484747264048) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 1108007568621101206) (lf 3350935) (lf 123157382692916))) (node (node (node (lf 9463472261) (lf 6125057697579801018376) (lf 9463472261) (lf 9463472261)) (lf 106114751766697) (lf 7852564549) (lf 13691805772)) (node (node (lf 11745222791) (lf 8707745985290935238668) (lf 11745222791) (lf 11745222791)) (lf 8523341871) (lf 7584161841) (lf 1134986279256981520)) (node (node (lf 3825377289) (lf 9076861016248450646038) (lf 3825377289) (lf 3825377289)) (lf 1958091) (lf 3293449) (lf 95669054717996)) (node (node (lf 128104447402149) (lf 9076861034940148318264) (lf 128104447402149) (lf 128104447402149)) (lf 1007699) (lf 3457357) (lf 109964048269376))) (node (node (node (lf 4764852231) (lf 7969786148149640167432) (lf 4764852231) (lf 4764852231)) (lf 101716973625493) (lf 7449927751) (lf 138549404860528)) (node (node (lf 1187983) (lf 8707655914397899292686) (lf 1187983) (lf 1187983)) (lf 97926681079912863791333380) (lf 1135041812513849524) (lf 7527136358968959959068)) (node (node (lf 1302559) (lf 972867685371658276) (lf 1302559) (lf 1302559)) (lf 14295916691) (lf 3490077) (lf 123156845821996)) (node (node (lf 6789194545579406164104) (lf 1099008059235991622) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 15101304989) (lf 3408241) (lf 117661435084876))) (node (node (node (lf 7379454313395251101828) (lf 1071931485487415304) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 1515577) (lf 128108541542568) (lf 6715326490739862650896)) (node (node (lf 5704491029) (lf 8707908115977032499214) (lf 5704491029) (lf 5704491029)) (lf 57729259987013) (lf 1007731) (lf 123155772080156)) (node (node (lf 105563720745104) (lf 7231952435987167510576) (lf 105563720745104) (lf 105563720745104)) (lf 134704738771093) (lf 3260711) (lf 117659421818926)) (node (lf 130304007577741) (lf 1826975) (lf 13087408144) (lf 1144037459111051360))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 1144052852273938544) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 61026184060967) (lf 1843421) (lf 13087506460)) (node (node (lf 9597722763) (lf 8781623031379431981064) (lf 9597722763) (lf 9597722763)) (lf 1405158271937331252) (lf 7449976939) (lf 7084324422609508073488)) (node (node (lf 954862087049461892) (lf 8707538824106122330132) (lf 954862087049461892) (lf 954862087049461892)) (lf 57730333745221) (lf 14020088513050675347548) (lf 138548935098396)) (node (node (lf 303139) (lf 882802288686039088) (lf 303139) (lf 303139)) (lf 8117540287063797563540) (lf 3359023) (lf 100067638165556))) (node (node (node (lf 1089541) (lf 8781289765007005958152) (lf 1089541) (lf 1089541)) (lf 26941189365777) (lf 1925283) (lf 105564055928896)) (node (node (lf 25839664226315) (lf 738667309400621068) (lf 25839664226315) (lf 25839664226315)) (lf 2072757) (lf 17114718383) (lf 105562780467216)) (node (node (lf 819742003734659206) (lf 9076861015148939018260) (lf 819742003734659206) (lf 819742003734659206)) (lf 1925323) (lf 8389402689) (lf 123155906297886)) (node (node (lf 10847144907794593103878) (lf 9076897059339120836656) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 5973385289) (lf 3195205) (lf 139650057355316))) (node (node (node (lf 11074117765) (lf 8560027915313891016712) (lf 11074117765) (lf 11074117765)) (lf 864788446778294416) (lf 15638241477) (lf 14362894422)) (node (node (lf 26939175854093) (lf 8707836057283482812428) (lf 26939175854093) (lf 26939175854093)) (lf 1581241) (lf 16577880275) (lf 7084324429206577840156)) (node (node (lf 237595) (lf 7969786163542802956324) (lf 237595) (lf 237595)) (lf 1843405) (lf 3211535) (lf 98967589650476)) (node (node (lf 128104447402121) (lf 8560262135479863541828) (lf 128104447402121) (lf 128104447402121)) (lf 6510321749) (lf 3408225) (lf 9371909865326282195008))) (node (node (node (lf 10134560903) (lf 7231952413996934955016) (lf 10134560903) (lf 10134560903)) (lf 1098979476296204436) (lf 16577798375) (lf 16912449603)) (node (node (lf 1187981) (lf 7969876223440722624526) (lf 1187981) (lf 1187981)) (lf 7822338331541218279556) (lf 13798700558169410289718) (lf 109961632350236)) (node (node (lf 122056462221454) (lf 8707836070477622345764) (lf 122056462221454) (lf 122056462221454)) (lf 64327403610181) (lf 3473695) (lf 9372080991117006307372)) (node (node (lf 1417261) (lf 8781713147352444665944) (lf 1417261) (lf 1417261)) (lf 8523620447) (lf 3449251) (lf 139651667968076)))) (node (node (node (node (lf 1335429) (lf 5460866824533992112136) (lf 1335429) (lf 1335429)) (lf 61026049777679) (lf 942183) (lf 94569275613228)) (node (node (lf 42334217707533) (lf 9003056017858387312648) (lf 42334217707533) (lf 42334217707533)) (lf 105565532897460) (lf 68726792233005) (lf 9297933711458680799248)) (node (node (lf 2080563219) (lf 7231916391796985692180) (lf 2080563219) (lf 2080563219)) (lf 14564270277) (lf 140204243271902) (lf 774706004842872862)) (node (node (lf 1351717) (lf 9002893910262034235440) (lf 1351717) (lf 1351717)) (lf 65426915254343) (lf 3359031) (lf 109963242962996))) (node (node (node (lf 4630585349) (lf 6493920521460625080328) (lf 4630585349) (lf 4630585349)) (lf 62125695688721) (lf 1876069) (lf 13087801408)) (node (node (lf 81604190059559036492267526) (lf 792710504929165324) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (lf 4362592311) (lf 62129856946225) (lf 112159850332176)) (node (node (lf 963870386419851398) (lf 792716002487304214) (lf 963870386419851398) (lf 963870386419851398)) (lf 12249052438445024641036) (lf 3293443) (lf 139648580960286)) (node (node (lf 96218610196615) (lf 8707746009480191049784) (lf 96218610196615) (lf 96218610196615)) (lf 123159866687700) (lf 3162439) (lf 117659958689846))) (node (node (node (lf 13221798021) (lf 6494001586253917896712) (lf 13221798021) (lf 13221798021)) (lf 64325255864357) (lf 16443547845) (lf 15033172035)) (node (node (lf 1225005488064806924) (lf 9076861010750892507148) (lf 1225005488064806924) (lf 1225005488064806924)) (lf 581699) (lf 13724904574675183108148) (lf 9371720694350722990108)) (node (node (lf 1279038238836817932) (lf 9076590807967389319204) (lf 1279038238836817932) (lf 1279038238836817932)) (lf 1843345) (lf 3457297) (lf 864785693971841068)) (node (node (lf 101716168319113) (lf 9003074065242245660740) (lf 101716168319113) (lf 101716168319113)) (lf 6241820701) (lf 3178857) (lf 139650862661696))) (node (node (node (lf 11208417415) (lf 7969876220142187741192) (lf 11208417415) (lf 11208417415)) (lf 93696104730989123407855638) (lf 1908841) (lf 1144052854756982908)) (node (node (lf 11879456905) (lf 972855590743752718) (lf 11879456905) (lf 11879456905)) (lf 47833655336967) (lf 140204310323383) (lf 9371864809538799108124)) (node (node (lf 12953313425) (lf 7969822193439333613606) (lf 12953313425) (lf 12953313425)) (lf 119311307530389) (lf 3227941) (lf 864786793483468846)) (node (node (lf 59926672416781) (lf 9076870070726705397868) (lf 59926672416781) (lf 59926672416781)) (lf 15101321431) (lf 3539325) (lf 138552693194836)))) (node (node (node (node (lf 1335431) (lf 630578719320277000) (lf 1335431) (lf 1335431)) (lf 131403519221927) (lf 1990885) (lf 138549740724348)) (node (node (lf 112711552966797) (lf 9003083039456151584776) (lf 112711552966797) (lf 112711552966797)) (lf 516139) (lf 1135037413930598604) (lf 783705507516235792)) (node (node (lf 5838921751) (lf 8707691946493453205524) (lf 5838921751) (lf 5838921751)) (lf 119310502109321) (lf 8523849841) (lf 100066161770526)) (node (node (lf 10773348927598900822020) (lf 1071953475719970864) (lf 10773348927598900822020) (lf 10773348927598900822020)) (lf 1108007568621101266) (lf 3277113) (lf 116560312827956))) (node (node (node (lf 2483200005) (lf 8707529810309797806088) (lf 2483200005) (lf 2483200005)) (lf 62126769446929) (lf 7047258149) (lf 13423108168)) (node (node (lf 10671497359) (lf 882782497476739084) (lf 10671497359) (lf 10671497359)) (lf 4228309023) (lf 7584194665) (lf 117657408552976)) (node (node (lf 3825393673) (lf 7969876227838769135638) (lf 3825393673) (lf 3825393673)) (lf 15906480325) (lf 3178761) (lf 138549740404848)) (node (node (lf 97318121824421) (lf 8560262128882793775160) (lf 97318121824421) (lf 97318121824421)) (lf 778333) (lf 3293511) (lf 9371954895824997842998))) (node (node (node (lf 4764803079) (lf 6789194527430081380360) (lf 4764803079) (lf 4764803079)) (lf 11363716797751741530132) (lf 7449944167) (lf 1335408)) (node (node (lf 9731956873) (lf 8707601871202370748430) (lf 9731956873) (lf 9731956873)) (lf 1728707) (lf 139104664461525) (lf 8264952078723155656732)) (node (node (lf 10537312397) (lf 7969876235535350530084) (lf 10537312397) (lf 10537312397)) (lf 15101141137) (lf 3391773) (lf 112161729380396)) (node (node (lf 128105521225897) (lf 1071975465952673862) (lf 128105521225897) (lf 128105521225897)) (lf 15101305045) (lf 3244397) (lf 138551887888456))) (node (node (node (lf 110512261177481) (lf 972852292208869384) (lf 110512261177481) (lf 110512261177481)) (lf 101167352037526) (lf 1621357445551800392) (lf 85771570872336)) (node (node (lf 14161207443) (lf 8560262105793049591822) (lf 14161207443) (lf 14161207443)) (lf 12027736550504384708614) (lf 1144050111280365750) (lf 9298113862040845713436)) (node (node (lf 15100780689) (lf 8560262118987189125158) (lf 15100780689) (lf 15100780689)) (lf 121510599237781) (lf 3162407) (lf 112161863598126)) (node (lf 11879686309) (lf 17114587351) (lf 89619862257680) (lf 138552827412566)))) (node (node (node (node (lf 1597579) (lf 6051171642093026263048) (lf 1597579) (lf 1597579)) (lf 1071953480082833550) (lf 1990887) (lf 11544059948)) (node (node (lf 7527046286980976582794) (lf 6789068428839538032652) (lf 7527046286980976582794) (lf 7527046286980976582794)) (lf 1581213) (lf 1957999) (lf 7822230214356251344912)) (node (node (lf 118209782145171) (lf 972858889278636052) (lf 118209782145171) (lf 118209782145171)) (lf 15638012041) (lf 8523751489) (lf 112160789856286)) (node (node (lf 8412526037914533249156) (lf 8707836077074692112432) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 1777753) (lf 3375425) (lf 9371954894725486215220))) (node (node (node (lf 10000343173) (lf 6493992579054663139336) (lf 10000343173) (lf 10000343173)) (lf 106114751733905) (lf 7852564517) (lf 1135019264605519939)) (node (node (lf 11745353871) (lf 972854491232124940) (lf 11745353871) (lf 11745353871)) (lf 8523341855) (lf 13577312605488510992432) (lf 138548129792016)) (node (node (lf 5972860937) (lf 6494001601647080685604) (lf 5972860937) (lf 5972860937)) (lf 1663119) (lf 3326217) (lf 9297942734051098345516)) (node (node (lf 97318121824393) (lf 972885277557702724) (lf 97318121824393) (lf 97318121824393)) (lf 1827027) (lf 3211609) (lf 112163071557696))) (node (node (node (lf 2617434119) (lf 8560081958509419560968) (lf 2617434119) (lf 2617434119)) (lf 134702591025317) (lf 7449927719) (lf 138551552344176)) (node (node (lf 11879456911) (lf 9002803819577788989454) (lf 11879456911) (lf 11879456911)) (lf 97926681115941660810297348) (lf 1103514964915290292) (lf 7822284264148849655836)) (node (node (lf 10551816850382935736334) (lf 1044925280483328036) (lf 10551816850382935736334) (lf 10551816850382935736334)) (lf 16309215443) (lf 3522845) (lf 11543642156)) (node (node (lf 8560118009301034123428) (lf 1108015258624950342) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 14832804045) (lf 3482023) (lf 123158993305676))) (node (node (node (lf 900812293645844612) (lf 1098953083654291464) (lf 900812293645844612) (lf 900812293645844612)) (lf 35737953558581) (lf 1049465172316979368) (lf 7084261372214724771856)) (node (node (lf 5704687637) (lf 8781695092272004923406) (lf 5704687637) (lf 5704687637)) (lf 40136939708425) (lf 1007723) (lf 9298167905236374257692)) (node (node (lf 123155906789520) (lf 828759093157494832) (lf 123155906789520) (lf 123155906789520)) (lf 134705007206597) (lf 3309863) (lf 123156980039726)) (node (lf 11611185293) (lf 17114587295) (lf 92369916755996) (lf 138553498501216))))) (node (node (node (node (node (lf 1106053) (lf 139654889193596) (lf 1106053) (lf 1106053)) (lf 61026184060943) (lf 1843417) (lf 1134992876326379548)) (node (node (lf 13624254603) (lf 9002983960264349253640) (lf 13624254603) (lf 13624254603)) (lf 106115288719541) (lf 68727060930637) (lf 7527046280379342618640)) (node (node (lf 7822230220957683957892) (lf 6493992585651732906004) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 48933166948361) (lf 139104597410012) (lf 139648446742556)) (node (node (lf 319523) (lf 7969876242132420296752) (lf 319523) (lf 319523)) (lf 9003002018649834406036) (lf 3457327) (lf 7822284277342989189172))) (node (node (node (lf 872488965) (lf 9002650693891923230728) (lf 872488965) (lf 872488965)) (lf 62125695688749) (lf 1990851) (lf 107215269527616)) (node (node (lf 17043571204103) (lf 7969732107153134878732) (lf 17043571204103) (lf 17043571204103)) (lf 1417373) (lf 1144045712696983726) (lf 7896107262643771342864)) (node (node (lf 963857191810515078) (lf 6493992586751244533782) (lf 963857191810515078) (lf 963857191810515078)) (lf 1663115) (lf 7584096321) (lf 10604118046)) (node (node (lf 10847144912192639614982) (lf 882806686732550200) (lf 10847144912192639614982) (lf 10847144912192639614982)) (lf 6510288969) (lf 3260741) (lf 105565330604086))) (node (node (node (lf 13221601413) (lf 8707601867903835865096) (lf 13221601413) (lf 13221601413)) (lf 3691421747) (lf 15638241445) (lf 123156241973344)) (node (node (lf 26939175854089) (lf 8707908114877520871436) (lf 26939175854089) (lf 26939175854089)) (lf 1581233) (lf 2007157) (lf 7527046286976412385308)) (node (node (lf 253979) (lf 8560081973902582349860) (lf 253979) (lf 253979)) (lf 1679505) (lf 3244303) (lf 9297969755648862617644)) (node (node (lf 101716705222821) (lf 8707836088069808390212) (lf 101716705222821) (lf 101716705222821)) (lf 6510321741) (lf 3473761) (lf 123158187999296))) (node (node (node (lf 11208302727) (lf 8707691939896383438856) (lf 11208302727) (lf 11208302727)) (lf 1499191) (lf 15638257831) (lf 16913031292)) (node (node (lf 11879456909) (lf 8560172033800502018062) (lf 11879456909) (lf 11879456909)) (lf 8412634141899923931268) (lf 140204310421719) (lf 918820093407363100)) (node (node (lf 10671595665) (lf 9076861023945032040484) (lf 10671595665) (lf 10671595665)) (lf 48933972254741) (lf 3490079) (lf 98967723868206)) (node (node (lf 26941055131685) (lf 9003074076237361938520) (lf 26941055131685) (lf 26941055131685)) (lf 6510338079) (lf 3187075) (lf 9372081008709192351820)))) (node (node (node (node (lf 1597573) (lf 6493884492663606050824) (lf 1597573) (lf 1597573)) (lf 91277957943850287122169894) (lf 106994141370981130044981282) (lf 98967322124340)) (node (node (lf 42334217805837) (lf 8781713103371979554824) (lf 42334217805837) (lf 42334217805837)) (lf 101717040857256) (lf 110016824881924623630630956) (lf 9371720687753653223440)) (node (node (lf 5838659603) (lf 792714902975676436) (lf 5838659603) (lf 5838659603)) (lf 15638012101) (lf 17114775774) (lf 9297933719155262193694)) (node (node (lf 29140078338053) (lf 972874282441424944) (lf 29140078338053) (lf 29140078338053)) (lf 48934106488855) (lf 3408183) (lf 918833287546896436))) (node (node (node (lf 1409392645) (lf 666607516339306504) (lf 1409392645) (lf 1409392645)) (lf 35737416605713) (lf 7315726437) (lf 1135012670153392192)) (node (node (lf 9961448974183116652550) (lf 7969786150348663422988) (lf 9961448974183116652550) (lf 9961448974183116652550)) (lf 4362592303) (lf 7584211049) (lf 9298077826646756917264)) (node (node (lf 1543675913) (lf 7969786155846221561878) (lf 1543675913) (lf 1543675913)) (lf 12249124504285601153036) (lf 3326211) (lf 13423149128)) (node (node (lf 8486285992611741450374) (lf 972878680487936056) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 119311374647496) (lf 3211591) (lf 1008906379606097974))) (node (node (node (lf 1105927) (lf 747672309632122888) (lf 1105927) (lf 1105927)) (lf 64325255864341) (lf 16443547813) (lf 15033983072)) (node (node (lf 1225005488064806920) (lf 9003083041655174840332) (lf 1225005488064806920) (lf 1225005488064806920)) (lf 614467) (lf 112434676543674628493180980) (lf 95667980976156)) (node (node (lf 10478164980977407000588) (lf 7231952429390097743908) (lf 10478164980977407000588) (lf 10478164980977407000588)) (lf 15101173961) (lf 3358995) (lf 105564659515436)) (node (node (lf 128105521160357) (lf 9076861041537218084932) (lf 128105521160357) (lf 128105521160357)) (lf 8389369933) (lf 3211625) (lf 112163608428616))) (node (node (node (lf 1122313) (lf 8560172030501967134728) (lf 1122313) (lf 1122313)) (lf 101717107859607) (lf 1621357445551800420) (lf 1144052856904466556)) (node (node (lf 1450129) (lf 1044913185855422478) (lf 1450129) (lf 1450129)) (lf 12027736550504451858498) (lf 140204310192311) (lf 8265096193911231774748)) (node (node (lf 15100797073) (lf 8707691956389057855526) (lf 15100797073) (lf 15100797073)) (lf 134704470319301) (lf 3260709) (lf 105564793733166)) (node (node (lf 59926403915789) (lf 9076897092324469669996) (lf 59926403915789) (lf 59926403915789)) (lf 1843423) (lf 3383707) (lf 139652204838996)))) (node (node (node (node (lf 1597575) (lf 7969624018563054534664) (lf 1597575) (lf 1597575)) (lf 131403384938639) (lf 1876163) (lf 139649252352126)) (node (node (lf 6346382602072256233604) (lf 7969633027961332547596) (lf 6346382602072256233604) (lf 6346382602072256233604)) (lf 11585104751532353863706) (lf 1067481769849749676) (lf 95667175669776)) (node (node (lf 47830836371475) (lf 882786895523250196) (lf 47830836371475) (lf 47830836371475)) (lf 128106595131529) (lf 8523849825) (lf 105563719991326)) (node (node (lf 88255274414894044026257412) (lf 1098975073886847024) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 999917878962176150) (lf 3359035) (lf 9298113875234985246772))) (node (node (node (lf 4630683653) (lf 8781316786604770230280) (lf 4630683653) (lf 4630683653)) (lf 11216124835161333678096) (lf 7315693637) (lf 13423370312)) (node (node (lf 10671480971) (lf 7969876222341210996748) (lf 10671480971) (lf 10671480971)) (lf 8523341879) (lf 62129722695729) (lf 123154966773776)) (node (node (lf 5972877321) (lf 972859988790263830) (lf 5972877321) (lf 5972877321)) (lf 13758931085) (lf 3211529) (lf 7084333445201925619756)) (node (node (lf 101716168335525) (lf 8707836081472738623544) (lf 101716168335525) (lf 101716168335525)) (lf 778315) (lf 3342663) (lf 12214730806))) (node (node (node (lf 1543626759) (lf 7231916385199915925512) (lf 1543626759) (lf 1543626759)) (lf 12416622757) (lf 7047274567) (lf 917571)) (node (node (lf 97316511015049) (lf 7969741115451901263886) (lf 97316511015049) (lf 97316511015049)) (lf 46734412161093) (lf 1135041812513980628) (lf 98966515908636)) (node (node (lf 1286293) (lf 8560172045895129923620) (lf 1286293) (lf 1286293)) (lf 123158994157712) (lf 3440925) (lf 9371864818334892130348)) (node (node (lf 128104984289417) (lf 1098997064119550022) (lf 128104984289417) (lf 128104984289417)) (lf 15101305037) (lf 3162479) (lf 139651399532616))) (node (node (node (lf 756683911430455428) (lf 1044909887320539144) (lf 756683911430455428) (lf 756683911430455428)) (lf 135252279746710) (lf 128108474212521) (lf 9371648630159615164432)) (node (node (lf 29139004465171) (lf 8707836058382994440206) (lf 29139004465171) (lf 29139004465171)) (lf 1646665) (lf 1112522164304265398) (lf 117658213859356)) (node (node (lf 15101075613) (lf 8781623047872106397734) (lf 15101075613) (lf 15101075613)) (lf 134704738771141) (lf 3211559) (lf 9298077843139431333934)) (node (lf 97318390243469) (lf 14967038111) (lf 10939924496) (lf 139652339056726)))) (node (node (node (node (lf 1335443) (lf 639585918575034376) (lf 1335443) (lf 1335443)) (lf 130853629116558) (lf 1892547) (lf 11678277678)) (node (node (lf 7527046286980976582788) (lf 7969660049559096819724) (lf 7527046286980976582788) (lf 7527046286980976582788)) (lf 2072769) (lf 13503521126143666995246) (lf 98965710602256)) (node (node (lf 118208171532423) (lf 1044916484390305812) (lf 118208171532423) (lf 118208171532423)) (lf 128107668906121) (lf 8523620417) (lf 9298077834343338311710)) (node (node (lf 8412526040113556504708) (lf 8781623053369664536624) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 6510288983) (lf 3408193) (lf 12080513076))) (node (node (node (lf 11074084997) (lf 6789140484234552836104) (lf 11074084997) (lf 11074084997)) (lf 7084346957107568115856) (lf 6778560549) (lf 14228414548)) (node (node (lf 6420178585566483398790) (lf 1044912086343794700) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 1581121) (lf 1990771) (lf 139647641436176)) (node (node (lf 5973155861) (lf 6789194542823244169252) (lf 5973155861) (lf 5973155861)) (lf 1958031) (lf 3178765) (lf 7084360466799689891884)) (node (node (lf 128104984289447) (lf 1044942872669372484) (lf 128104984289447) (lf 128104984289447)) (lf 1827019) (lf 3277145) (lf 116561118134336))) (node (node (node (lf 4764917767) (lf 8707655911099364409352) (lf 4764917767) (lf 4764917767)) (lf 134702591025301) (lf 7986798631) (lf 139648916504688)) (node (node (lf 9731940489) (lf 7969822180245194080270) (lf 9731940489) (lf 9731940489)) (lf 97926681115943859833552900) (lf 9298262528114529304756) (lf 864776897878818844)) (node (node (lf 10551960982613777399830) (lf 1062939679261245476) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 14430134419) (lf 3359007) (lf 1144008871808729132)) (node (node (lf 8560081976655523119240) (lf 8707908156658962727000) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 16980353237) (lf 3277173) (lf 13691125836))) (node (node (node (lf 900812294115631238) (lf 1107960283043250184) (lf 900812294115631238) (lf 900812294115631238)) (lf 3825655861) (lf 1049465172316979368) (lf 7379409277394614468624)) (node (node (lf 810733704834072708) (lf 8781713106670514438158) (lf 810733704834072708) (lf 810733704834072708)) (lf 57730333745223) (lf 2072701) (lf 9371954881531346681884)) (node (node (lf 123158188507292) (lf 7969822198936891752496) (lf 123158188507292) (lf 123158188507292)) (lf 121510330671253) (lf 3326247) (lf 9298167915131978907694)) (node (lf 1062946280693858444) (lf 1843297) (lf 918820090991370268) (lf 139653010145376))))) (node (node (node (node (node (lf 1138821) (lf 1108015258624950299) (lf 1138821) (lf 1138821)) (lf 25841409253391) (lf 942181) (lf 10940039198)) (node (node (lf 24740957921293) (lf 8707908112678497615880) (lf 24740957921293) (lf 24740957921293)) (lf 101717107974313) (lf 68727060930605) (lf 774698308261478416)) (node (node (lf 954862087519248516) (lf 8707601874500905631764) (lf 954862087519248516) (lf 954862087519248516)) (lf 57729259970569) (lf 2089087) (lf 6715389548831227346974)) (node (node (lf 1351843) (lf 8560172052492199690288) (lf 1351843) (lf 1351843)) (lf 9003002017000365523092) (lf 3244337) (lf 864790092018352180))) (node (node (node (lf 1409359877) (lf 6051198663690790535176) (lf 1409359877) (lf 1409359877)) (lf 35737416622097) (lf 1990819) (lf 12886237248)) (node (node (lf 25839664226311) (lf 9002749775282748817420) (lf 25839664226311) (lf 25839664226311)) (lf 2072749) (lf 62129856946281) (lf 109960827043856)) (node (node (lf 963870386419851410) (lf 6789194535126662774806) (lf 963870386419851410) (lf 963870386419851410)) (lf 1679437) (lf 3195139) (lf 1134993975838375966)) (node (node (lf 88859811120685952352403462) (lf 7969876246530466807864) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 12691792317210438565960) (lf 3293509) (lf 109963377180726))) (node (node (node (lf 11074183301) (lf 8781388844198808289288) (lf 11074183301) (lf 11074183301)) (lf 1482805) (lf 16443613413) (lf 123158389456992)) (node (node (lf 26939175837705) (lf 8781695091172493295628) (lf 26939175837705) (lf 26939175837705)) (lf 12953526449) (lf 68727329169461) (lf 774704905331245084)) (node (node (lf 221203) (lf 8707655926492527198244) (lf 221203) (lf 221203)) (lf 1843401) (lf 3375377) (lf 7527136367765052981292)) (node (node (lf 97318121808009) (lf 9002983993249698086980) (lf 97318121808009) (lf 97318121808009)) (lf 6510321693) (lf 3514795) (lf 12885819456))) (node (node (node (lf 10134610055) (lf 9002839845076273135624) (lf 10134610055) (lf 10134610055)) (lf 31339772698647) (lf 16040911015) (lf 17046986878)) (node (node (lf 11879456905) (lf 8707745986390446866446) (lf 11879456905) (lf 11879456905)) (lf 8412670170696942895236) (lf 140204310421687) (lf 112160655638556)) (node (node (lf 12953313437) (lf 7969786164642314584102) (lf 12953313437) (lf 12953313437)) (lf 64327135043605) (lf 3178789) (lf 100067235512366)) (node (node (lf 26941055082509) (lf 9076861052532334362712) (lf 26941055082509) (lf 26941055082509)) (lf 6376054815) (lf 3219847) (lf 123159530176596)))) (node (node (node (node (lf 1138823) (lf 6789032397843495747592) (lf 1138823) (lf 1138823)) (lf 91277957943850287122169870) (lf 1892581) (lf 11275624560)) (node (node (lf 81000833945388945089052676) (lf 9003074032256896827400) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (lf 105565532897448) (lf 139104127639757) (lf 7084333429808762830864)) (node (node (lf 3691241495) (lf 7969786154746709934100) (lf 3691241495) (lf 3691241495)) (lf 13490495625) (lf 17114710238) (lf 783713204097630238)) (node (node (lf 55528894341157) (lf 1044931877553094704) (lf 55528894341157) (lf 55528894341157)) (lf 135804250415255) (lf 3424567) (lf 9298077846437966217268))) (node (node (node (lf 2483134469) (lf 7969660047360073564168) (lf 2483134469) (lf 2483134469)) (lf 62126769446957) (lf 7852597349) (lf 1144019869408149568)) (node (node (lf 9961448981879698046982) (lf 8707655913298387664908) (lf 9961448981879698046982) (lf 9961448981879698046982)) (lf 4362592287) (lf 62129856913457) (lf 9371864802941729341456)) (node (node (lf 3825393685) (lf 9002803823975835500566) (lf 3825393685) (lf 3825393685)) (lf 13758980293) (lf 3350935) (lf 13691584588)) (node (node (lf 8486322021408760414342) (lf 1044936275599605816) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 123159866687688) (lf 3227975) (lf 123157516910646))) (node (node (node (lf 1006706695) (lf 7969741112153366380552) (lf 1006706695) (lf 1006706695)) (lf 64324987297813) (lf 15369543845) (lf 1135030264486920288)) (node (node (lf 1225005488064790536) (lf 9076897039547911536652) (lf 1225005488064790536) (lf 1225005488064790536)) (lf 1614019) (lf 13724936101521842143284) (lf 9297942725255005323292)) (node (node (lf 1279072873654468628) (lf 828752496087728164) (lf 1279072873654468628) (lf 1279072873654468628)) (lf 13758963857) (lf 3408153) (lf 9371810775139363586092)) (node (node (lf 128104447385737) (lf 1044953867785797702) (lf 128104447385737) (lf 128104447385737)) (lf 6241755165) (lf 3309929) (lf 123158724870216))) (node (node (node (lf 4899086345) (lf 8707745983091911983112) (lf 4899086345) (lf 4899086345)) (lf 135802102669463) (lf 13282160193960349040712) (lf 6641530507245635469328)) (node (node (lf 82814444134824463330082835) (lf 1062927584633339918) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 12027736542807803314182) (lf 135805189939383) (lf 954848890426392604)) (node (node (lf 15101075615) (lf 7969876236634862157862) (lf 15101075615) (lf 15101075615)) (lf 117112149942421) (lf 3309861) (lf 109962840309806)) (node (lf 11068262641749675245580) (lf 17114603743) (lf 774708755769425936) (lf 123159664394326)))) (node (node (node (node (lf 1204363) (lf 8707493781512778776584) (lf 1204363) (lf 1204363)) (lf 96768768655502) (lf 1876131) (lf 864785697394393132)) (node (node (lf 7526974222789667537028) (lf 6051198665889813790732) (lf 7526974222789667537028) (lf 7526974222789667537028)) (lf 1581237) (lf 1135037413930401964) (lf 9297942718657935556624)) (node (node (lf 47832447049751) (lf 7969876226739257507860) (lf 47832447049751) (lf 47832447049751)) (lf 15638143177) (lf 8523849793) (lf 109961766567966)) (node (node (lf 6641602578041397330052) (lf 1107982273275805744) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 1108004270019068054) (lf 3506491) (lf 1008905280094470196))) (node (node (node (lf 4630814725) (lf 8707538817509052563464) (lf 4630814725) (lf 4630814725)) (lf 106114751783081) (lf 7315693605) (lf 13690830915)) (node (node (lf 10671480967) (lf 8560172032700990390284) (lf 10671480967) (lf 10671480967)) (lf 4228243487) (lf 7584194609) (lf 9664593936)) (node (node (lf 5973155863) (lf 8560262110191096102934) (lf 5973155863) (lf 5973155863)) (lf 15906480269) (lf 3227913) (lf 783720900679024684)) (node (node (lf 92919941079177) (lf 9002983986652628320312) (lf 92919941079177) (lf 92919941079177)) (lf 1007711) (lf 3391821) (lf 138550679928886))) (node (node (node (lf 2617368583) (lf 792708305905909768) (lf 2617368583) (lf 2617368583)) (lf 12416622741) (lf 7047274535) (lf 1597552)) (node (node (lf 9731956873) (lf 7969786151448175050766) (lf 9731956873) (lf 9731956873)) (lf 97926090784102505085681668) (lf 1135041812513980596) (lf 9297969746852769595420)) (node (node (lf 14832345229) (lf 8707745998485074772004) (lf 14832345229) (lf 14832345229)) (lf 14430150867) (lf 3473693) (lf 117659287601196)) (node (node (lf 128105521160329) (lf 1062977062656868422) (lf 128105521160329) (lf 128105521160329)) (lf 16980386013) (lf 3285391) (lf 116561923440716))) (node (node (node (lf 900799099506311300) (lf 1062924286098456584) (lf 900799099506311300) (lf 900799099506311300)) (lf 135252212498582) (lf 128108541542600) (lf 6420178585559972954128)) (node (node (lf 3557007381) (lf 8781623034677966864398) (lf 3557007381) (lf 3557007381)) (lf 48933166964805) (lf 1024123) (lf 1008892085954936860)) (node (node (lf 15101075601) (lf 9076861025044543668262) (lf 15101075601) (lf 15101075601)) (lf 119311307415701) (lf 3227943) (lf 116559910174766)) (node (lf 11879686285) (lf 2089183) (lf 9664225296) (lf 15033303136)))) (node (node (node (node (lf 1597587) (lf 7969633025762309292040) (lf 1597587) (lf 1597587)) (lf 1450033) (lf 1892515) (lf 13087653934)) (node (node (lf 1171471) (lf 6493929530858903093260) (lf 1171471) (lf 1171471)) (lf 1482925) (lf 17114718443) (lf 9297969740255699828752)) (node (node (lf 118209782210711) (lf 8560262109091584475156) (lf 118209782210711) (lf 118209782210711)) (lf 1044953874296242312) (lf 8389533793) (lf 116558836432926)) (node (node (lf 56628540203047) (lf 9002983982254581809200) (lf 56628540203047) (lf 56628540203047)) (lf 5973401673) (lf 3547567) (lf 1135006070466281524))) (node (node (node (lf 13221568645) (lf 738665110377365512) (lf 13221568645) (lf 13221568645)) (lf 797232803100295312) (lf 15906709733) (lf 14228676692)) (node (node (lf 1187857) (lf 1062926485121712140) (lf 1187857) (lf 1187857)) (lf 4362543153) (lf 16577896691) (lf 6715326497336932417564)) (node (node (lf 5973155849) (lf 7231916400593078714404) (lf 5973155849) (lf 5973155849)) (lf 130856783528078) (lf 3195149) (lf 7527082324569524437036)) (node (node (lf 101716168335497) (lf 1062957271447289924) (lf 101716168335497) (lf 101716168335497)) (lf 1728715) (lf 3318163) (lf 963875880890449984))) (node (node (node (lf 4765048839) (lf 8781442887394336833544) (lf 4765048839) (lf 4765048839)) (lf 12148056213) (lf 6912794663) (lf 139651063988336)) (node (node (lf 97316510998665) (lf 8707691943194918322190) (lf 97316510998665) (lf 97316510998665)) (lf 117111747322053) (lf 1135041811574325428) (lf 105563585773596)) (node (node (lf 10551960982613777399822) (lf 1098968476817080356) (lf 10551960982613777399822) (lf 10551960982613777399822)) (lf 8929188018558074372242) (lf 3408159) (lf 138550008840236)) (node (node (lf 8560118005452542083208) (lf 8781695132953935151192) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 16980353181) (lf 3252619) (lf 1144026463994773580))) (node (node (node (lf 900812294115631236) (lf 8560262102494514708488) (lf 900812294115631236) (lf 900812294115631236)) (lf 4362543159) (lf 128108541313192) (lf 7895918111459421437968)) (node (node (lf 954848892909928580) (lf 9076861011850404134926) (lf 954848892909928580) (lf 954848892909928580)) (lf 48933166964745) (lf 8389566573) (lf 10469900316)) (node (node (lf 123158188507280) (lf 8707691961886615994416) (lf 123158188507280) (lf 123158188507280)) (lf 134704470204565) (lf 3375405) (lf 11677859886)) (node (lf 1433647) (lf 1585320401457348696) (lf 10940022812) (lf 16912449648))))))
set_option maxRecDepth 524288 in
private def p15775 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x30c08b45e188d229522edc05714d1175e0338a6a832b060c0ca45d1808217422e4c45714990b6616482d88b7f1164543431186222a322dcc18914290a3e167828e8b6f013c557459f80a21512296c2cf14e5140e02f852c86f7060c1bd414f8286053a0adc14502b5057e0a2815e85e313dc28141938306064a0a8c14302a1052e0a1814a829b050c0a642d785920b5a16ec2c905b905760a2815c834306140d042cb85960bc20d1c18503450bce16582f28b330c0c510455b8b3e156a29dc5990a75000e2df80028b6716fc2d945978bb616e22a5c5db0a9516262f185888b1717a42db40ef8bda03ba2a6c5ed0b1514fe2eb85e08a57179c29f440d8b92103214ac597052903be2a680ee800714ac0014a9780b22a6a547c05f151d064621b819094a7017c5294529859e14a2516c2cf145906b60c481ac833b061c0ce419b830e066a0ccc18703310b8e16782e285d30b3c174435f85a60d7a0cbc187032d0b9616782e485c30b3c1704a7d87ee2a5a515c06b145528a60348a288b830b3c2e0428f866a0b92146c28d052e0a3a176c455059629f41764a4b86ae0e4a503c303140d15c61378570834b115c0c28a4b034908460328189037608440d64a478606291a510c035148d17460a980fd002e025225cc065097115ce22a8573144229722d5c247020515f62cc857c8ae7061416585730b56069454a82f085b300c404582d8897306ec073807488db15f42cc85d1097211b255cc0e700f929360c28203095e2932237c4b908dd2ac601f831314dd281e01a8a37140e291a525ca4b08e1041e12b8155020d291e1648431148d280e50182c086fb0b2c558436f86fa0dba16dc2c905b52ade0c281a4954f061422b8aa6950f061454d820b150d09c60608070836301ac0c4827103612ad622a82ee9567054c07e4ab1871a0bc253bc18514ed2abe22b8544955b13fc3ff4a5994b214ea54bc4a30a210dae1b583c0951b00fc03d45e581ce2a0a2a0c5e50a812a2601d807a8b5f110c2d74a6d82c204922efc03f00ed16be1bb8a8c8b2b17b42ca82948a8b0614544454382d2049a296c267151d149e01d8076877f00ec03a41a7880e138a055c5af0bbe1514055411788be017c0c282cb01020804536852d0a56149c2cc85bf0bce16d42bd854305e2069c08b80aa85cf0b3c17343bd877e0ef41c945a38b46179c02f8a96955700e4554c0dd00ed2a9e13381a4954b0efc1c94aa382a6025a550c265051d2a7e0a98178945308445144a7f94fe16ca54ec3f107812a6e22c82ee835f06240d74a9984ba136a54bc5ad14a52a561c4826502512a361678a8c9527154c2af4a9180560eea546c04915192a3e0c2845f034928ae2328a2a846b0afc11a4a8d86220b9a545c02714912a2610081a2950f16cc53f81a2950b054c0208a349507074403e4a7194e215f2540ca0d0b5929fe2df857a94fb29e42384a7b88e20bbc53cca3f0b9529de10181a287770b2421c836305b50e6629d85990b6a0bba1cbc39707760e6253ac4b308d929ce25f844b0851291e1b282da86eb112c1ba8a4693f70b3c4fd4a718b32174423645398b7e14e2537c06300f511f6220847c94db015404080029473060c51c4a6b8252049c00480b300ed29a60c28201034602ac533c57714cb177c2a24a63801200140914a61800a049252fc1d7063a01f226fc3f1072504ae186844308ed049e0958011024d136607880fc8933137c20984d8892f126420884968b03176c2c04a5d88aa11c2107c1e1041d296e138826f03b50dbe1b783c094b316642e84a578bca16ac1774191830600bc0f68190836311a40d8458f8bc6163a52ac4f309e209c41ca4a4980a62922529c45f05df0b2c17744cd80a2017c43d4195887606542668a518ada17762eb85dc81ff012407f4a4f93ee14ca2c3c5df0b0d293623781a3149727dc2e54a4985960bbc03885ab0bca14ca523c2cf062600fc1734a4588c211e2521c2c905b1290616582ec947f17942d54a3d8306064251dc06300ed130626083c0947309242198033032528de218830308e128d607880fe813b0fec287409b8136001c04e4a3387e613b428644d3828a0acc087815c89a3134c268842894630fbc2874a2f8fee144c3fe410187ee127c287407f82020024083407d80fe001403e452980920b8a198c0030a52149a042c08506620262516c44305c128ae0c4826d038206ba1bdc43303210db61b6837b078128a60c48465037a06b2239c453095a11ca513c049020528960248a2386fe040a510c5e50b95287e4f786e701161b2250ec0f10251164e2eb859294370d5c1e04a19942e11c22eac5e50ba9285e2b485cc8b83113c02582e48b4f16fc2d345698bce15a22b8c4bf09e914be29785708b7b175c2de455d8b82157250ac1b108ce11a42884a13831206c2508c0f1024517062f685c0941f0fdc251850e8ba7177c2e94a0d8bce168a505c5530b8528262d385bf0add16ee2d185e70b75281e2d185e70b99281623184768903103c279447f88fe103c2404a038b3a154e2f4855294030b4416983c093ff091412949fd890e07c24fdc44b05cd27e62b389f78bca15ca2c2c5db0b09160e2f6858293eb0d5c1c245c78b3615962f6855c8ab3171c2b245318a6215624f9c0cb13e3154c2f4854893df27bc3a980890d1127be043808d0d55) (q (ReplayFast.packedGroup 6 0x602a806315ae279c02a89db01aa00044f4896500c6039c21e815881cf00044f4896500c60df40fd823d139a03c401b8923077e16a429781930492039c03a437d800227a44b2824706f90efe1b282da86fb018c03a807703860c544bb89cd006e064c55d8566847b018c11e85750b5a01d40e1897700be117c5478a95059508f60318a0d047a05660ac89cc847b00dc16d836106ca040c49141fb80c6056618a80768003259422a82fd086607ec0ac89b908e217342e58a0d0ad228fc51c892301e216ac4e68001048e092c081837f13d900060c9800105dd07ee01689a1004600fc01d8039139a248c465836500f3079c03c41598866018c5628077037e25dc02f82fd08aa018c1878573139a03c456a40d593b601544f380d513d200f45628159036e25da0acc03d05fa018c02f8159124603c403b8573061e10c44e64159807a11540318a07139a0c3c03b40d5807a01540e78ac4815728ac4dc40798606042a02ec1fb032d01564ed893900ba23fc02a80ab119600e44f3838d01aa05644bb806514e601e44f481b708aa0bf44b282cb086608f20acc38d00aa00e401689a10402117c0ac89e90bda0e3416582f704232734221828e82b3117c17e85e70595035617a8939071a23fc02a831b13d2115416585b30b9e0c3c51b89cc80bb02ac465803900c201d449c89e701aa25940ac82f5042225dc0e189e90866276c02e838d08aa0b2c11eca7914b9084617a805b01aa259401689a10b46075c4f484330b92069619e89ea82b302ac465806101bf00e403b40d58396168a055c93913ce02ac47f80d500c2037a085c43d147a282416d40d593ce24e405588ff00c2035417a8ae106360efc4ed89cd13d2248c02e838d006211545358a4681ab279c17a8939005a26841be8977026e26e40e581d712ca27a401781e704220dea055c93913ce00b44d080810186069417a810b02b2035405583bf047a25dc1bec1bf0b4508f601689a10bb607ce22f89da8157015401689a100ca276c4bb838d08be080405582ca81ab035449c4117888a066c14f81988217069417a802d1342030c49c89e713b60e5c1c681370cfe26e4098810b124607cc08b897700ca06fc1df41f3807600bc0188965139a072c12c81d1889e066a0d2c02d1342030c04f89e7150e0e5c49c81a5073e1aca0d2c6a5022219f2073c1d71371037e03b803b01ab04c4491402d805a0bd4073897703762ae2016c0e712ee06ec075802d15be279a016c0e712ee01940dd80eb15c227340d2892301be232c01680d511fe178c4f589db152e16b45068365148e0b6c4f4842b08ca0c6c23d40df81aa23fc07389770bc627ac4ed8a970b5a28340dd8065034a248c01c80df00f20c6c18c830f13d2279c2cc89cc81cf039c0e889e906362a0a0e8c0d511fe0694491837d1542074411e8965007a115c4f38a07139a113c0f98198847b115c02b80330866286451c837b1372078c23885cb13ee068c0ff82c70479286622b8a1883a30df40d2892303aa07440e389e91372259422b8a39142e2b42550c31915412a9e0f181f506f62592550c0e7150701f454189b906fa069449181d5038e27a44b28457147210cc50c437d85ea03ac1be89cd00fa075456d89e886fb0bd4075837d12ca071c03e437d834a248c17a80eb15422a0c4dc837513da093406a88ff00ae00cc21d81930ace27dc2ef837d13d1177e2ef8aa700c624e2550c9e7154227a417e89da954303ac17a837d83aa01f20d2c9db01ce035447f805906fa279c01d8ad912ee2a84293807d1506018c0ea81c7137224e44f489650a0610cc2ba8569034a0be44e689fb06ee27b4171824b066a064c01788ca834b099c0d24ad980ca06ec03a4aa186fa0c644f3437d8076035447f837d1272018c07889db00b2039c03b807505ea07540dd81c713d225dc4b284330ae512e62b4819286fb276c01d84b912ee039c06a88ff00aa117c2d181d1058e01f417a837d0b6a15f45508ab68b4704dc4dc40d58b4607544f480d5139a2b6456dc2f913b52b662d181c712ca07544f481d1137206ec4bb8add0076248c51c821195b2159a06ac5a303aa27a410881bb12ee035417a8ada81ab00fc06a8ae380c201da2d1c5a301aa2b7e18c807c8b47035403089e715be248c57189e9145225dc57289cd006a0d94573803d12ca10f403e82f505b6168c4ed4ae781aa018403c82f515b92b9601f831500f12b8e10889e715be248c50389cd00c20354570c03f00e92b7e06a8061077d08462288457042225da56ec0d500c201d40ea81bb13d225dc22b8adb95a2172c56ccabb13b52b5e17a807695ab281c4914ad3866a0d52568c1c712ca10cc23845ab806e0b6c0c983610b55288622f805f1427080c5104215842a119c5094acf86e60daa566c24700fd0df602e837c86430c841928aa295970dfc1744ac988aa10c453d4ac78832124a562c06300e92b0e1eb85049583016c5534abf87a60e0a55ec15300fd2aee51f8a52955f05bc3dc4a9b93ee2ada546c17904720252543c3f902c52a0601f8a7f88860b922f4c2010bd129ce0e1806500f129ae54082ca8bc706ec03285e293f70dfc4fd4a6987f6058a533c057155d295622b81a2949b29fc5474a218bce294a50ac44905c917b610085e68bd302b453381a28bcf16d42be81a28bc7084c23381ac822f) (ReplayFast.packedGroup 6 0x10c0208965124610f405583bf05b6279c1b08405076102ae021896503e616842d48abb0a5e02ac4bb40d18002224403d89a101b2031c46589db03e627ac22c8053017e0344509897681a3000444881c9139a276c0f9805301a225940558a570acd02ae21e8001112200ac0c98a3d048e078c2e88923025a11b405589388393110c186825481b30244000889113b6072417f82fb13ce27342d7892300022244096893901b20584202817b053605fa0e4c9eb13b601ec4d081c9144225da0e4c1c9139a27ac4ed845900022244141896500522922141c04b01a10956022828e839327ac4ed8459000222440d1c02b149103460dc8116815b116c53b409180f626844f58001112223fc0278205018a024451f8541015a020446581c913b502460d189b903f60004448807b1342031402789eb0a6614f40388235119602040488923025a276c49c8459145617a44bb4091846a232c17a800111220244068424385f6276a048c1fb088601240e682e512ca0c9c0f38090846b07cc4ed421183c6038c2e841fb800222440118029004e259449181cd839a111412c819a8347000444881a30056009c4e689230b5e03720e4c1f3152d06961258210834701ec4d089eb040a000444880c5009e036c29b8587096208d206dc001112201c409f813913ce248c2d780d193b60bec4e6407b83f6074c4dc807b13b6000444882ff05f6069203dc9eb03f606f44bb845b03a626e40e489650002224403d88cb004a03440d188ff01b6276c52b85a1027e04e44f38923062e10142d78355139a0c9c21e8a428347116c01280c1034508f609c89b8842310ec0c941fb88fe0bd40fd89650002224403d88cb004a03444f5830d139a276c21e84590422295c2b385a105b228f20fdc001112201ec465802501a2111406b81fb139a08f422889db08fe0c5c4f38a570b4204ec1dd813f124627b44dc804704ba066a11ec44508f108464f584590002224403d88cb004a29220fdc30d08fd0346000889100a2013c4bb8a2911fd01ee03d80e501a226e416381f7048503460008891026604fc09c893913ce248c202804102a62a14190817b07f22b3a03dc9eb000222440e981bd137225dc028813901a2248c47f804113b601ec2df41f38002224403d82fb008a2732068c08301a200044488133027224e449181610082054c54641cb8272248a0d2c139139a279c2d789228347082c0388a4f0345042e02d893881cf04ec4f340e1862e11fa06ec13f13cd035e17a847e81a700044488133025a26e412c892280f7000444882f505f6084202ec3fd0301016e0968922805b095402e400193b6016c01c800100f626e4016845508be27a44bb831d03ae039a016c05b000201ec4dc802d13d2037452f402d80b600e4000807b137200b44d080d3001e0194030897711fe299c2ba85690632038403e81cb12ca035c17c89cd066a0b8c04c837703c6248c019837a81af00b44d0823d01a601944bb806111fe299c4fb85cb08dd034e02d803902162aa202dc0d700f626e40df8977005a2684069893900b6075c4f4845703962594465802f03ce0dec2b389f70a8a23fc0d182030349035e000831901a9034e00083191196034c06ac0e900f9034e03d89b9005a26840e581d7037e25944f489770866115c0db856713ee299c47f80010632035c18889da80f701ec4bb81f301aa034a0dbc02f03ce28f206ac001085603544b2843b087a06da06ac0d513d200b44d0807b12ee000401e81cf0862066c49c824704ce0afc141857881a703544f4802d134201ec4bb80d31272099c15f85750af215a42c9831312ca00f40e784450336091c0fd431381aa27a4000837d139a0dd42d789ed12460934189437d805a2684000803708da064c51e8923048e092c0f389ed11960de455e40d381aa27a401689a100f625dc00089db00be034c47f85450aea15a41be89cd0862259423680371246064c01d80f1048e092c081837913d911b601a8249032510c618e803d039e29ba1bec0d513d200041ba85af156227b449181cf049a2594189c0330325034e06a89e90002276c18e807b12ee034c188c05f00c600b44d08077004600f401c89651196079c51e856713ee28fc54782650bae0e2417942bf80b6099c55b40d581aa276a11ec001086210bc0dbc9cd06ea27b206ac07b12ee115c01689a10002017c06a89cd06ea0c4c4f6842f01d211b42ef40d580f625dc02f845708620be453d407b80020c6403d81b712ca0354124892300ca12e206ac0d513d208f4032815981d201da03dc15900ca2a24491807b049a09244f68965007a11340cd407b80ca03544f4807b047b00fc01e89cd047a259206ac065000200b44d0831d038603542328a890622259423e81af1246273421e803713da099412781930ada0a0e2c981fb857e0a0a0acc00103f605644f4831d0386119423e4159800207ec1ba89cd048e019411e815912c908f6218847b13b507ee123806504f227b40fd896504c610ec11e81c313d20df425cc0e90a4d11ee01b82f90326285c52e437d80020bd418989db139a297401b84b90b9908f60858a8883f701940acc03d036e01ec085c3190001039e032807a81ab073c01e8116800303a4000405586ae2a72000c9e7005a26844ed80d512ca0004011803f007600e44e6892311960bdc1b281e70215))) (q (q (ReplayFast.packedGroup 6 0x8c016897680b723fc00088910182232c02d81530082020c4dc807904ae136203cc001112201e44f381351271020e000889101ba01e647f800111220304465805b018a26840a980bf080a0b140c0404b805227340008243112100a602d802312ee000444888ff009e201c40480791196012c4f385af06ee27a404189650052023c048807105ea0cd42944091817e1014069408f886600a422b804f0a6a14cc2b489f706f6064c2db8a55156e091410382090b2a15fc0f8408380b6012c4f3837700f2232c19a81bc809701e4465804b039227a2025c0791196016c01189770002224447f8309011e012c05f80c51342054c19a809b03c607d44b2802914320dea025c04b00f2232c02d80490002224447f804f00e204d409f8029127226e40418964811f01e4465805b009210ac219842f12ca27b4130837f033a0ba4049807e8097008c4bb8001112223fc02785330a7227dc2e7809113d2115c18485b7011e2adc4d0804b01ae26e2048c0790392232a047c5390b9e008c4bb80011122115c184847080f3016c024802312ee23fc0008891012227a422b80c713f627b4217807913ce0c240688a5908e101e604889e900b6012406389fb13da10bc000889111fe03040408025009e0ddc17382e3089e0c9c4b2808f0a6a01e2047c001112200942958569011e064c0a48acc818f008c4bb8001112202444f4845711fe0bd4068853313ee013c55b85390b9e035c06389b881af008c4bb845700b60124133893908e203c4219842f12ca27b41308a22818f008c4bb8001112223fc04889e908ae034429989f70b3e268429c85cf009611c2048c8ff00022244060802500b6008c4bb85af13ce276c22f82ff1491016e0008891124608f400088911246039c02d89e9012226840008891004e008c4bb88ff009e031c05f80c111960b1c20280d3139a0c1c4ed8a530b5a16d42b4857d154e29540ff824081a70c2c56940c780b627a4011897708ae000444880c71516276a025c42b086610bc4b289ed00960712055c44f0369024601189770002224401388ff009e0314533857b0a7201e6055807080b700044488027004625dc47f804f00f611844ed845f00b6268406285450af614e403882fb0256273202dc001112204ec4f381d301c100b652989da80470004448802313d202444dc8a2b1272016c01189e9012226e451580d312ca00b403c89cc81a7011c0e640799272000444885af035900b601189e9012226e40e081fb0002224447f802d1342031402780790ade14e406b807080f301ec01189e9012226e403c89ed087607ec000889111fe00b44d080c5009e06dc0c988cb048e08d403881530a6a01fc506836105b50246000889103e60004448802d134202444b28029004627a447f804f018a036c29a8569034a27b409f813913ce248c2d78379139a2a1421e81b7119502460008891004627a40dc8117008e072a03cc44103822912011c0910002224403d84670046248c06980790479034e00088910046042a03cc06b04da06ba011c0c701220004448802d134223fc062807b08ce013c011806b01e206bc13689b900f22594014843304aa01c429a8a0d0ad216ac0d28193139a27b41238a2480f3011c12f8197054a1362011c0c70122000444888ff005a2684062804f127201e40698107004600a4015896503a22732083c001112223fc027802d13420314063893900f2034c03885350ad2041c4b2821306f608444654107818e000444888ff009e00b44d080c500e214d45068091127201e406989ed085e011c0cb819b089e273416d8361054a01fa069c9ed085e091c0d185350ad2041c0c980d2820f00040838890834700044488071020f00a4069c0d312c901e649c8001112201e412e81b280f323fc01689a10122068c4b28255020e01e212ac0011122010402488cb139a084c183856f0a72034203cc001112200a408180fd06c20dfc1bc8153139a279c03c88ca8347011c22682610335041e49c80910002224403d8467001200440d78275020e0de40d6409193b60004448802d134223fc062830108aa02444f381a3139a0964014802512ca232c19a825484b311540008891060200b44d088ff018a29220d1c45500022244180802d134223fc06281a281230004448830108aa23fc027802d134203141cc809084ab000444881bd06ee2a2c4914091800222440388029027e02444b24213886606da0dec44f00960ba20d6c13513cd00b603d821308ce00b44f481bd035a29120d9c133137106b603d8411094a03661fb850c805b23fc000889101b202ac03d82130002224402780d1119600b44b2802900e202fc0fb8043858a0902016c07b0426119c00088910366010c0d6802d00d626e40f9c13312710366000889111fe013c4ed8533147e0004448830115690346012804f04e101ee000889100f6014c4ed407b81a201ec4f489eb01b2172c23941c5838a096c0cd41b580960b9a06cca3f01a227ac03d89e908a60bbc4ed40d180f627a4063c001112202ae18089da812306d44dc408382a603c412c80fc80f70004448807b1342024406c80bf018e232c04189db03922734068831713ce02ac09d892306822a8a055c001112200ac0f98043008202ac4b28923087a0efa068c001112201ec4d080d9018e232c0e489cd0056276c0f980bf01a2) (ReplayFast.packedGroup 6 0x107420a886910d60bf423b886c866f0c0c43a41f9866e07e404c453585a20b4c20184010781144610a80918112024220cc3ef14010e162078419092903861c180e1070910de21b85108a6712cc55645318eb61dfc11087c68a57117c0a389f903e914460f48a3c89ef07a445244f388960dfa265c4cb0d72122c35444cb8912121c356443986c610e42654145855e091416081450b35101e0318158834b00dc1b1824b080e0692275ca3f05e505362a9814c89cf0fac06e44d5938e13fc4e244d1910213fc442440794a2101a267ca0b07fd0dfe1e983a913e90b1606d8a930485082e1e7837e83f714741624033806607ea102c20511aa23dc10188d6840b0814105896689930abc121415f8152057a258c3f10729129e0078005012911e6183886b08f221fa23ecaa5067d0c1e18389c305f6273a23dc30710d611e617c8872860f0c0418389ba88e7061c239437185ca002c21440c786e2031a239c18903b111c622482e082bb15740ae446d88961352229c0890d850816102820112e9082e105899c888f22b40f6894288630e843de426792ce099c4964321840e216409c890e840f25f4429813b1211051615b8145040d04061ee83f70202141426884a10a1d039e046848901cd0c4619081710f320c840b5843107ee14345078447053a138439184530df61ec43be82b1002e0c442c883b30ab2134a229c77b0e461be415b84e107a21ebc188c311002d111e507829d0e461dec3fd82b714661be41e880db0aa2159412187ee84d3159426942078aca15342ca815b040e09a2218c29d088d0c8635a807b88620c8414d807a863b0acc18e40bd80c202f403b4451895a12a447c443180f60aa40b382d887c709bc14540d7856e02a406b43ab84960924488437d8112050410a40cd8152033214ac0f705290dee22880de863b15842c78017848a09f418e4007800e005c08143698266056a135c27d04d50c5e1d5838f03c90c462c6855301b5024e1588092856b005c0048096819708ac065429581f61bb203dc07b062d076e0c3818903b5079619e8a8680f70a6403d40f5897e13ca077c0f501dd01ee18b829d00f5039e07383110345066625f819909e506a604d88a880f70df418b87fb0e6207943ac837b00f606a2128c06f019d06a63bd822303c210c203dc2370352058403d41e58e620fe43cc87af03ca09f423841e58eb20794507845283cb283c1f181e504fa0da20f2c23706f609d42988087028613dc1fc80bf01ee11b411887ad0ff2091415a825103ca0a521bdc3f90f320dec13c828908e31be43ac808704ea155c2aa85810b121dec11181e101ee27f40f887ad09fe27fa237c44503f911b645485d11211119e20784d684a309d407b85550b120942229c3f90f36144c3cb4407899e101c2644451801e001404c444d85560b02223ca2f0ff510c637c87f7086209d418889fc88770c8c02a42d985b21f121edc3db143510c63ac80870df10fe615083f887f70c440f843f9817e0a5c0c043cb87961f121f1c6fd0a261bda1e5c2c50ff90efe1fd8a00828327c4067408f811e05020a7c3cb01f2053a1ddc06100ca085a1ccc3f70a1e143424f828e86ff02240a6437d817e05ea1bdca0f145d0b6e03182da817b001c05e43798936041a1b4c3690f590dde289865086eb15342a843698a261eca19ac99d1332129c4cd432b85ea11c2190c0bf02fd0c76087826a86330fa42694317817e060216cc2d90ff5008e1fd80228627280c0a542c58a361fda034c46303bd008e0348023058902de04489f280d702dc035415f856e057a188c5810aad06c62c1855080d702d40104069836216e40348a688047008c2dc806b02c50c2e322864708510a3e275828e85df171c16042e987ee142a16dc06114d10b6629087f6858b0fec288428f89ce10a2141c9f9156d09d61e8814880b70adc02d427185f22b220fdc43b03f5071611381c484db019c536414780ae1512077c14701dd00a621f802884c30c1454840bb87f202ea109c44b042500b60e7802c84bf0c5454041a3879e068a12dc3cf1406068a0d4c1a904e5096611682c0842b0f3c10a40bb8176058a12ac11f150d03360af803d0199090e1f3811102b908f61fd850c846b0f440a84225821e056a06bc3cf0112032c2a385490aca162c06b815e842b02240a8421380922b2a108c0631439082608881130e2507ee127819283eb00dc21e8a3c836b0c340da41f3887a11b20e8c0fb01f219ba038c2f500e107364f786728397117c17941b3889200fc18781b2837b06f40e28683044a1a820e2c22104521a1a0dec6810d2608bc34741b9887e125420c8476836b11240d9c33305c904ae230812a835f014405641ad85ea295a0d1c08d02a106762248447070104761e380da8233046408e802083370f841f187c28333106c20784da832f0f1c0a4c08702a1045e0d48218821709b40358a10820f0fdc28740e783c208940f840e188960b9206ec3570729036e07b814e81af0ed419640d38fa20e8c3f440d189161c02063c3690781024e122859481230cac2cb8556811f154c2a740838092285203dc1a9042d01e6144847e80b7022c0548223009f057c025c0cb007b152c2b1402d888a00f40cc40298882110c4e5402380d20852000c07b067a012c000889111fe013c01489cd0056016c0388533147e)) (q (ReplayFast.packedGroup 6 0xa740af426b8122147c32a415f8c52149432a40918122192a065c0a9019502460af80910c51057e1358327053a05dc0ba815f0bee180416482cd0a21077e0ef82c703b9057e0af8605079e18ea048c09104d70d0c31b40918122195212cc2e108e2112c28240918a42198c154860101220d2c2fb42218502280c06d409185920b3410a83cf0121057e1e883cd0bf9012e044815f015208ac025421b81b60dd413541db94660a2a0ecc27d04fe1e220d5c7990fce131c3fd41a1866611c208bc237022d06260308aaa8163080402b81a08017002c058418780160e02080c00b020105fe005834880d7002c035411980160a3a02dc00b02310086005852c8027002c010400d826204f4493400b8026184400582a700b60032039c487115d016e009829900e5010e15184da802703b40098a0f0085004e009805b0086004c11b86130c2a144c3074043808605fc11c861082ff0034009c0130be902e60d580b9043504a600480050251056617f837682af00ec562415587520dc20a7c3d302ad02de020830a802f0acc00b40b187e60d04286405b8846130200ec3e500b5004e154801280330974145401380260a7431340138026283c05f801d057a0a9c15182410031025605b8214803b0a7415382c28027199c28d8652801b061c313400b80160554009815904f2186c2fa816d02ca025432485ff0c3a088415682c10b3a154c08e862105460fba005c60702aa004c0ac80730c3617d4058817f0cc205cc2ff82af04f2002c00e82a301fa0034160822f0ca500362cd859d0aca154c264814f0c8218f41d4800c816319240be82a907dd02560c480b0802702fc04a83f9068e004a0c3c66102ff14843294013883e105c0c4800b0026061c03b847703b905560398626812b02540ac807305150256039862702b20a1c13c80730c3608b400c809509c2055430382af04b2166c30382af0aca1324320818904ee076c084866702b61084214415582d20aa40ec4095812a199c154815502fe05a40ecc4150c9105fe20b842709ae08b405f817f0c0e0abc12c859b0aca132432084ed06fe07644d140958a3a19240b481da8033188405f800b003a006404a84190bfe03f407b889883b702fc0bc82a9084905660ac847303b60c6c319415988e6002c00982f502b10b0e16184a30bde08bc2f942c38be2188c118861680e70a74039429b853607b40f589488537229c0f488b083b319840ec862080e70a6c03940b18162085a0ecc4c70c7901ce0ec86110586076c2fa841f082e01cc23b41d98312061c0ec861085370a6c14b800b003a061c00c80bf012a03f4250841d0bf61834309860b046a0f4407b855b0bd60b0c17844a1894206240c381d985860762250c0bf0016004c03a800b017e004c16181db063601da211c423094219aa260c62d0c46144c31744a3845a08cc30c44a18a361962129c4c504a5108e28b85210cb900361e98423083e105c213835707060d441a9800c885302a430e44258a2e1982210c4ed14f9107630580870bf510662ff80870c35105631383ef8a461982135c24504d50f7e04580890d950efe26586850d0e1214345439986ee21a204bc00f000a025a1a0c4e909ca0d021cac3e502bd0e1e04383fb032d0e06250849f06810db6260836d09b9054606489f102a10dc61f58a4a82bb0f940ae83fe801b00341b84101801a04021a4c00d073101ae006806a851f00341474119801a04621a0c00d085100860068020862f00fc171430b81e22aca169c2d306161cfc24287408617122c243878c85a71e3c3a284890f3d0b46275856681c7038c04d42cf807e101a0bdc03b1475055e1ab83a90701031e0048a6080370fbc285400d8a6a193400681070035007e15d82428037007c32b401585de1322006c015001a0fdc20c864d07be006c063865a8037147c32b400d82ae0d2432b817b002a193400683b1075e0fcc00d80c682f70d2c0abc00d080a005400686570c9a0fdc063850d02f6006c18b40c78a3e199200fc5190cd100560068405002a0a74185401b85a20b3c1698acf018e0e1a00ac4250c99003629a864d003e15642b683410c720cf425183f708421054167850d001a059c1ef8a01002a0e54249815711c6225419488f4801b180c32b841d0a6a19342ac856d068218e404484a30c3e08ac0068609072a0f9415b804e801b14d432685590a3e199420e8639011202fc00d800d012e0efc0f283dd0ae618fa2acc5590cd115ce51a83a101f222722acc5350c9a146432b441d883a18d41a485f8872b15b41a4861f0c1202a42fc401f8c56149432b40158a6a193400f801505a615641ca84ed024515b620e86348ac30f1c1ff8a0b02390b1615b82c4819b0adc066455d8aca057a2acc39d0c850bc644d8899112e092c0f482f0870f0f741c343df87be28022a7c3cf058910661ec8418883b005400682f502b210722a2c991128207b4455454183d207d229ec1e90a5514de4fc8a3888f7079c4614425884a189428e865e884b149429e441d859e11ec18382f5082a14da183c30705fe0c2418289bc86ef0bdc17e886c8617108420e8415084a150418583770c9d15062a085190a2a196a2a0c65f0a3e19b229ec5190c6114de20e847688f7105420e82f50a6e0b3c23d847710fd14de20a841d05ea14dc17b830308ee21d229bc2cf05ea) (ReplayFast.packedGroup 6 0xa9c156853104410e66076836d07c21e1c36e839d0ac10e3e1d2838781ee03ec36d436d855205c41b8405d80ba0f2a1afc35f088e07ac27b435f92c611ec4cd433792de270c5608932866b121c3f241cd943e0732196c2770d5d0c2e20f8754860f1bfc28f870282b31ed428f87b6816711e4059830702b20cda03ac06500e905f619a817d095612bc4ee417d93c612d44ef40ed852e05f2005c00b01d9083e111820e85db106c23342bd8a3e1e82143c5210dfd0056157801484fb0124172427381e203fa134c12909b1071600280fc82bb0a9c0ae8297062205760ae87c48233123c248811882bb0d140ae87da82bf0c940af419b8b360edc134415d857a057415486f882bb0f2c50787f70eb2039c3bd40b388f20c1c1cc402387c21582005c3fd00460af405980230a4a002c0ae82bd02fb0ff4151821a82bb0e741f086ff0ac21e72005c00b004614943f8402380460aa40be402382ba002c0be8287038a146401186df078a09f41f0839d07fe170c2a982a30741008e1e282730336008a0e2c28702ba0f1400586dd0f7e1d2c1f0839d03890a1e153817d86e2057614e815d02ce05741e2800b050e147c14c817d07c20e741ff85c30aa60ed40d18702850f0574005829902fa0f841ce83c5076a071437f417d82d6012a0aec17d055205720bec3fd02ba0a740be427d8e92039c185415d850e002c13e831d02220e741e2815d056e0b365078416850f062c02e4273873a0b32011c4cf0045071626781a2837b07140de423f850e09ca0fdc2310e99077e08981110cf103b607687ba803b283c3f1400b803a002c507805c83170a740b1c36d07350406385848b0e4d02ce154821a814b068c3ad405d87fa0d7c0fd80b280470404370401d8046002c14e801d141e0e6a011c00b141e13f428a839a803b14643ff400b80ba0a7420b805d00160a741ee400b80ba0a7402e8163071e0f945198375076a007418e8023014a059c1ba84970446022c1c483fd0136034419688af06aa08fc00588bf08ea10ac17688c481a3122406840a58446022c0f080e703460e1c2ab848b0a96160406781ef00161ccc03680a5031611d40ef43e5853a0cc21c7c38f0fc60f9402e838f06ea1d841f8801d0e0a059c39543f181ce20021f2c16308310f7e245880282c7017414e816287bb1f8428f87dc811b068c04683fa82c701740b183c382d60c721dac75f0a3e1d6a0b1c05d071e0e6c1f9850d09c228cc14b83e5076a1e840b187b6876b0f9428f87b502c61e721cdc8010a3e20121c7c05d053a0db628c85150ffd0b6604580890d910b0e242878085171214244870c84ef0f7c33a808d0d1907c611881f0838b107405f81c48017002c0834255887e281210dc37105b106761f8847c830f112c1b6414584f60512076c5250fb9017607685250efe017407683710a4a108439282ad030e0d5c15183e514660fcc3ee87b50f3a0f14087816302ba13841cd8392830f1c9451982ad07861ed413b87e881db0dc4076835e8203068c3a740ed81da0aa451983e50f4a1b7c15184d305861e22076c71500bb0dc4076805d084102ce292880080bb03b402e85250efd017602e80b314d2042412a816501da0ab4292823d0dfe1f743da84e1078e0ed410d829f0f3903b63b6805d06be02cc0b28187047a29a43dd838f07220f1415180ed07ba067408040ed84aa0a2c08d8a69047a0e3c21880ed11b90176154805c8743068c06d873c81db1384011809f14d204241c78415074225ac076820112f90ed629886ff0f6a1d6c13f825a874b03e43c2432d874a09441e285490a96162c2e2832d076a0ffa210c5250a3a200220fc75d090a1d8a20ec41d0ed608c439a441d8456088c3a541c584660714116873688331adc28c86bc814b01bc3e8851f0fa5028605280a100050dd614c8374882f1e0428f877e882b1bc43d487930eee0ac410d43c3878a0f0c3eb440d887e11ba1f7c41309010f361ab83d1079a01da1e8c03f00760e0a1e6c06301b90c865318406840f0c84103813f027a20aa1c0c40f158d025e04b80de86ef243c4be812f125909de1d0827686e30dc429285230ffd0dd61ba82a706e10dd62928523054e1ffa1b8c7c70a3e1f221afc7cb0a321f1a0c3c09d047a13940c343498f76022436f41d986921ac20e8c1d10ce203dc34d411b823607643d2434186821c7a090c233044e1dfa08dc1d906bd004e090811b00250d7e140878286931aec263869c8683131c38843318d76147c35b431d8e52147c39243138022001408142ef831a0a7402542cd8fe214643fa42c9850203dc189418d831a0d0c177418d8fe21f040c6851b059106360c687f0831f0a04160418d8fb20b3402586f50ef2039c1538756812306340c780908617283c3b441f1811612240f840f3898603cc1af42ef83020b36154804a8123000c048415b85de056a025c04b0fe50b2650787f48123024420640038122000a147c0910661012e02585210fe1012e16687c1051e0d0c0258a0f0591012e35986f5051e1f640b787f1042a155c2cb808907a20c2c3bc8721076a012a185c48506590bc62ab854b04a10b3614781750f810b263f885130fe90b0e549811c851f09f403d86b284fb1fcc13cc51f0fe109de087815c84d7043c3d54163863a134a005c49f0015057e1fa805b02c50246048826b0cc6)))) (q (q (ReplayFast.packedGroup 6 0x81e4c2819f130507e61c6894083e30bd416b41ef85ea290a0cbc2f5032d07ae17a82ca83cf0bd452040cb860a032a0eec303019507161cf80ca83630c0406541ab85fe032a0cfc2fd0195067617d80ca83370be4065419985ee032a0c7c2eb0195062e18480ca80ff09dc03f40e388ae038a072c0e503f103ce1c880f28303110c0d8417780920b940b6c343002d05ae221827c82c700440e2415f8d6e1a64290869e82b30e8c06540938f8e024c3bf815b02b20d2c35b4093941e03b415187c70f3a057c4008a0f0efe024c090816282bf057c0b1c06b0d6d057e3ce82b30f8e0c642b2859b031e0a9c05340438086141203dc34f069a01ea034c06902be12a42288887018223120afc88911f60304463406980d212b425988fd01822322037c06f019504060f7810080ff01fc3aa415d85021a720a5c17702b9052638a851b0e55051628d87a282631fa407c86fe823f1e7414087c681571704055832f07b5005e00b807b02ba086c08cc297033d036e2a280db114607a445f40db83ce07ac4ae408f81b603dc04740b38166032a084c01700f503d616a80ca81af08ac06b408d84b60a4c04640cb81961f5407a81310f7103d63e880f5053a1f4a07ac0cb0a261f52065c10901962abc0658109047a03d4353811f07aa1f440cd8233054e0aa415187510dc61e2c04382c901ee0a0414882ab02961e9c2aa81190b12094c282411f81ea1a9c3e6811f0fa60a9c15482a30ea21b8c3c5822d042a155c2a985810b3a063c14981f10fa1047e29087d081eb0514065c0f50dc6032c3e840f582be1c5c084817302ea03d43dc40cb82be1f3438b811f0d4e022410a85570a96032c0a4411f821205dc3dc819b023e0a9c3a8411f8fa2042408f815f0f9a039c0a4415f868604220a4ca0f0edd05160b6810881eb03d4353400b8016062c0b1411f82e61b8a05ac2a9053a2b0c05a40f58f9a051407a811f0dc505160988a0f0fa904c62838144823f1f44154819a81eb0abc1e78089042a15442a985650b3a1dbc11380a905820da40a840ef85ca13cc17140e394e22b0205dc7a103561e7409280bb01de038c34e80f50daa144c3d18a3109361e4c1e48a0f0eca052414c874281eb04940ba81aa81c704940bb81aa817705bc0d540b582ba060204ec72b0a261ca203fc1e3041e0cb2035c34b02b9016e35b82790d45011e0b5804700fe02d4035805b06ba1014258407f808e0fd40af833e801b0ddc0068901026e2422023c275008e0a8c153816b068605a4071807f013a1014201816d02de0fd405d811f02c20cfc0ce832307de066424a8504817702ec0de8241039a22b444c8131113d028e05180870db103761c783870da1011e0b58155050e12fc1e983f50752037408f816d06ae0f441a1816f02c20d1c04e80f50bc2118c10e80470706170414581bd04820774146820685170a7c15382ec808f0ea41e9835707a20554024804701661cb2143c14f00920dfa0d1c79d01ee068a034c4b3095a2232023c3d10706053c00c804701ea11a4034427b87a6015213cc51b0d7909d60b5816f013a03b20c5c0f9031505ae00b816b00f5094629087e0848b146c3824145828a1f4211dc7250a421ca20d1c79d01f61bba0cdc5210fa5051628d87d48127043c049819b028904e63ad87610a261d7a099c0cf13e2052a02ec2370476017411b813904760a741228239043e05d41a186cf02661a5c3ba81a30aae0d1c2a582510ee1091611c82370e7104e611c82370e7205d411b823b0d2a08dc10f83470d9a1dbc04382f104e904ce34b86cf010e1cea096c12d120624c409c8836825b04cc489812d10c904ce099812f106508863928729090a1c6a107c277010e1baa106c30b041a122419a420d87be1f7a0fdc6c5090e1ba20f7c28b0e12121c38e410182021c62068c6c701a21b920f0c29d077d06fe1fc807a819b08ac066416b82ba05ac10d40eb81d605ea0d8c315007e0b9a03ac1bf00e9052605482b7029206c4107400b80160a520aec00b02b906ae00581aa833f002c188419780160e9a0c5c00b0f2105c6005875882c7002c369415b80161fda0acc27f021e0abc11380a902b5050e10d8a3101d904963c487a10a421e7208ec2870e05029e05381fb0f8d042600587ce81df0d0439440ed81da03bc2908517100103be3e385130f9503b63ff88050a361f22053c233045a1d6a03dc00b0d690176005807b0d21005e03d800b801603b414e82ad002e0ff402e80170315028e2298746812709ec2264091894e037a011c0630249005e00b800b87fa086c154800b0301005e14e8a0f002e059c183800b0662027424d84170046056404883750769024615882450286065c04381e1044615442ab80930b0616041dc84f909f6083c10681ef013e028c0538185033e29a4048810901dd008e00b8167060e002c519804b073a008a00bc29d06ea0c741da82cd00160cc41ca80a9056e158c2c28379041d002e00580ed002e0a7415640178016062c005829d001605c41108163060e0fcc0ac811d0a1a1544270854d002e0f0a0b1c16314660886110827904421fca005c345001508861fe822103160172110ca0f04420a7411080ed06da0c1c20b82ad078e0b141e142ad857a1e72110c36d0442149436f80ed07c20e742b0878884430dc41b683990dfe0f1c076877f0f3a) (q (ReplayFast.packedGroup 6 0x75c21f842b006e07d42a08193036e078c4408247102e005c020834b06860fb40428099159e001a056c47503ae006c0cc803513ee117c0a3805f015a28fc0d3838902e20ebc1d683ed0302208c19d8ace83030ce45674171835a207a01ac01b0382075c222843f088211d40ca8035030205c443d8851111e10dc29e84cd0ace20944fb80ad067a224a0cac82d1052209c419805f006e10dc29e8567103227dc056833d106906060c08367006a006c0e081d7088a10fc41f884d10ee00cc12781e90ace27dc2ea81b510f20cf440e8147081613fc0ca41b58956120c101845b093906061b38035003607040eb84450856060416e85a10b5227dc29780331072017c22f8147015a206c19e8846830311d40cc8327004a0d540c081d7088a10144204181864e11d401283550332006c0e081d7088a10fc019856713ee101409a884f03d2017c0568181035b0cf444141a780be072a00dc44503a6075c2218475002e101400d8859032f26140ce898c83231adc35d84850a421eea0c0c81f109e2104295887282ef009c351869504521ada09ac13510ee0664440417192be06744244165946603b20abca330f69052e3e3874d09121eea09fc13f0296067c0d88880829721dc0c589d0827f221c4ee81ab13ad04ee09d887711020664437413b826a27140d589be826b032c0ce89d0824f03a44e441218836103c1c2804281a30344364848903f5042e37980f701f31e5407c86d680170b84225831708e2113c516800b0216048444388431116093c27f8403080a141443f81590f290486005840502160c5c23881a3096622040cf88768217002c037834b03a103a60ee819913ad013e043804e81b7265427f899081830d7c0d580da816f06ac0cc885480f7083c103819b03ba2632038c8111026066440a406b80d6238c475819b11e501ae03588e103ba23b2035c199033e2392029c051118222f40cc88b680a3014445a819b117501460cf81dd116500ae118822b0e71009e090876d04561f1a012c34b002d006e00d81ab0332215422181c9101a00940d083330372095423b82a510c20e041c5806b06aa05543ec86f501121aca012c01b0356006442e81ab033221540e4880d088604ac42f8459140a11dc43084650716212c0c8805f05a1006e42b80cb1306110c50280cb1306006c0da80490276243200dc0cb130607240fe80db132e04ac0b88993003614243b0401980ea20ec00c892502a204d44a1401980ea20ec0a88943027604fc482893d004a00ac00c402580ea20ec4a08027127e00944a2815112860e241c5894b08c615c44a482610b4a17740fc812709ea12f421c824704d2059c1f1402b928200944a28a2b1276117c03a883b00a605444a18027127e032c0f585ad0b6228342de8261032e25241b0825d062500660a8894300ea20ec4a08025128a28ac49d845f00a6009c49f802b0196014445080190652251c21f807b016e28741c481eb0b6a14ec03840b7928200944a28a2b1276117c03a883b00a605444a18027127e032c13281f904de07ac4a585ad0b6228342de853f04c2065c271894906c212f454c407b80ea20ec22f80f100a60304468816104da28441c4826504b5006603a883b00a22284078807b024600640b081f080f725040128945145624ec22f80751076014c013893f005605444a180cb04ca07e413781eb129616b42d88a0d0a7e069c0f7401980ea05444a1883b004e24fc065807b005628741c480e906c20d8c4a4825d00321aac0a5849880a3095c05b4027804a251403a883b02a2250c221802702ee06b2013c025061a2512012c1e70302009c2e7802500a1009e0f3802700ea20ec0a8894303160604195842d0666251a013c4551281009603a883b02a2250c0c582df004e00940ab890480a314e40f3818100ea20ec0a889430316014449d82df00ea20ec0a88943027604fc482893d01e209cc513810b02ca0d340df405180ea20ec0a8894303160b7c028813b00e224140788a27069a0fe20c0c075107605444a1818b08d6060418f41f1818223420f3c46b00ea054441d8943063e062a0c0c075107605444a18181042606b609d890483032524217894100ea20ec0a889430316014c22a81ad0655055e54288a081d3065c2dd81f080eb06040a889430636250403a893d027a241407481e707160e34108894b124a296c0ab41e782a2250c0c0831b128a0c3c49f894108aa28dc0c0831b128a250422a81e70b9501d613b8905128209d41088181128208f41a98277120a00ec03a893b00be0c6c4a2845503d616cc2e7830f127e054451b8942842305444a18389071a084213bc181063625144a08455061e24fc0a88a07128509d60c0830f127e250418d894502a2250c0fc8275120a0d942cc85a50b7a065a13ac181128207e4132823d06a60c6c4a28455007601d449d805f04b729340f5423d81d20422108c211124907e60a8894307160e3412d894a8303005c0a889431282067c4a28199127e097c0c0832f06a208f40fc82ee847b0fac1ed41f982a2250c4a08199127e00fc11e815103f2250a12dc26f124906b60d685ca83cf28fc0f342538752005a11ec407124905462028016819302a406481510a8e0ecc2ae422d84660df2113c03f01dd087601f82e301c30f4c070421b92c2256c0cc8954841f261c4c781991331) (ReplayFast.packedGroup 6 0xf641f68019038a0bbc1e6831700f500660b9801b00f600fc571400d82e6097c4c2898d001a078c03e81d70386073c4be89670032117c02f8037087a28f42b389f7147e0afc54782f3125a09941c485428037266446b817307da01ec4c681b3062e115402c801b02f60dbc0b4892d09ce0ce4293807d05de02e40be806502220814387401b807e0b94225899f0b82006418b890f043a089c1ac82ef02d201dc0118065006624b44b3856702262a6a006c029130a00b400c80370036243c0ba802d003205cc1bd807d115a0a8415481d712fa0034124815e8037235c4c68059005a00640c18173007629cc1bd852700fa22b40eb8081003625f2014c17302d20d1c03e80bd02e201ea006c00d133200ac3ee808b0eb5003605f834700de216403e8169005a097c00381d7038601d44c2897d12ce060c01b8171005202f40bf88d70102015c00d80770972298c006402b8966266c1548496805300d405f81bd048222b4014802b05b21f7201ac0bf06f500ae05f802905b201fc28d80a280530aa4076401b92ce018c4968267131a2a3c22f85750af60a3c2d9810d05e5004600880e9024e067c4df4011938a27740cd89d0800f004414c843f000e004401581090686110c23a840502ea026c0e688b91186066445f40078036001c008802b02120d0c23a8109053a0a5c14c817505a60784068806f01ee04e427f8087006a04ca00dc00708821114008802b02120d0c14e801b00520a640ba809b053604e2014c01b000e1104008802b02120d0c14e844308ea10442078413043e075411c805d046e078410684a5057204e4014803902ce011c04d80d109e2021c4678509119900e604f81e102020fa40ba804f01a100a60b78101015223c405088e880371104008802b021210fc23a801a800f1104008802b021210fc23a80070072006e01489d90332006a01cc00700221104222802b021205bc0ba8a0f0686110c23a8405053a026403681d50532026c0f080d102020a6c39c81cd00aa0322015c34b0231001e008810706720cf424d83f7141e10fc14e8445088611d400b8343069605d40b7802b0072001c221843f08ea26ac4d88199080a26d2015c01702de05d414e8297007200ac0ec869d049609344ae8957120e066456789628057005c0b780410a0200ac3bf87250f3a02a412588d2805711ac015822b012a12ec38886c10e3617641268089029900ae02e87650532092c0158018812b08ac05488d911ce23bc0ea819d104101063c087ff0fc21c0c06b8728807313fc11086bb0f021ffc3f08703015212dc04a4011887e110423a8011002e2b0c1a580ed141e00e402081d5048202b427f80b7053e049205bc2810f9102b600b84410886101404c40a1833a2092020c43f0882005c561834b068600e40c880ed141e0044222844308ea010405084b7037a0a7c08f40a18032005c1f6850f067a031405b80ad01b606944c14041887e110400b8ac306960d0c01c819101da0fb40088007088a110c23a81c301960994519850f0082012c19e80df00ea060c092824b032a25a44c5899511b605ec01b8a8f03ca24bc2bd8221022a028206fc4b7023d032e01c8011087e110400b8ac30686032c08d829f04fe052a01cc441087e110c23a8017158603b401c81d5141e0d2c00b8177080a056a020c26302f608fa01cc443087e101409d401188ea001c2228443087e110400b8ac3069603b450780111356254401c81d5038625fc4b681bd03c610340c488df0a5626c201cc9ab10ca06744d8401188ea001c2228443032e004400c894d03aa051a008c43f0882005c5618343069606440768a0f000e110c23a801103aa0904037886710c613fc3f0832903ee203a008c0170686065c21f8441158603b41a583ed08ea001c2218979130213fc35d806f10a6041414f840d0f4200e406f81070082093c008833907b22424042836b020504160c0837b115101061238443088225e44c0824f121201040c081a88083110c20682b50082041c0828339159e02120cbc43f0882005c56180ed141e0d2c0bb417183aa070c0b88218832b0eac03a4181865207b43a94171867a085a0adc989132206644cd4147907a06744a740c5828e03140a78405032d053e2028858818b2b0c06284051102134401a4147880a207c471819d11d502660568098826b031c51d40cb8f6e1e9429087b481631ef43f585210fd102b60568871033221ea056c1ab0196270204cc9c713aa0674442408592f225ec0cc897c80ab00ac3bf82230eb5006e20289e4800f005c003801b03ae110c21f84411586026402a89c1010a26fa04ccac310e221bc042c4b71559015623a843f0886001c0d58055080a271202ac4750356110421f84430036001c561840509aa00d625b87fe800f054423a8007019606740e08971003611144ac843f03ae04d42a0856713ee06bc4e9856b0ba607a422089d5085612dc27f848d08120cf42cf88ea800f006c0e081d7088a110c21f844108ea103c209842b000e20fc426887b10ee00dc2a085670ade27dc2ea85a702a221cc1b182dd064e00941aa81b510f20cf440e82010162051c132845d10fa13d41f7814f141e1dda003c1c103ae11d40cc8007015a05444274007806a006c0eb8445087e11d42b38007108a2104202815b07620ebc255837300aa0ce442340078036))) (q (q (ReplayFast.packedGroup 6 0x714013804d00de05440508081001a01ec45640998122014a03bc30f059d00de06e8036804b009403b401b803600da04bc22d006d00ae01580368123009404b408f804a2a7a013c027006d01a6034803680df01bc01b408d804a0bba045c37d006d02260668036810f029c01b4081804a0dea03dc02503990196012818c809700940254063804a02f2030c0a9006d0166061803680af022c01b4055811200da028c0cf006d013e02c833e809b00941204043846200da00cc037004a0a74507877f042a02a415b85510aca090c00c8157009500ee1618772806f009401d8043053a00da021c0250d7a009402180350ce6283c34a816d0d561adc07382990d11010e012803b8d46009401d82a302da1aac35b82a705521a24339822f09120574046403b804a02b2018c031000500e60798a68806f009435b85130d7500ce02a81208063094c04c402f80ea10ea00ec51b0039004608e86de801f017401f807f09be06841ad800f016a112c021400f801e00fc03f81a10002137c1ae835b00b202ac23680110342289c018802f007200d40b2811a806303640698159011d004613182a101fd003e01f807f072e004400780d901da017c1428a6302da0b8a007c01109be0d741de8059007e02ac03f805d030e289c007803503b603b2007c03f03420004017800f0062026c02d4031807e06840008131096e00cc16380c0805f00bc48f896113c2093c05d402f896614cc0d18920802300fc03f805d02da0962007c4b30316068c02d400382a2009417781c5004a00fc007813501aa000c05f80d7002204bc05b8289013d0046012803f001e04d406b817902220aa4074400f80be00940b6803f00da025c0718052800700fc00180250a4e003c008803f02f6071406b811100da149c030806b043e00d40a9805301861adc33d83bb0195004601f80250a4e058c151829701da0b6c0bc400f809e012c15181628007009403d8151007e018c0c6805701aa071c0e2803f004a149c03280eb0bca02dc01b800f00062b0419b819b12e1003e49a819b1265000e4fb85cb004a00fc2f280b701d600dc293800f0076000c02880e5002210b4017845514e900be01f80250a4e01944dd80b312e1000e2bd803f0a4e01840358065009a020401789bb12e200c40c2810d000500be040857714ca15d42b4819b12de254c0c28433005e0a3c51e811503c602bc0ff80c4806f00fc293806100d60194026821b139e270c49b8973030610f401b85030aea15ec506856903ea064c0f1824706260d8416e832706f6043402980810005015e0128063031a054401f807b038a03542f281c7037602dc0488087026a101c0b0812900d6099402b89170336246a02bc0b9137625644b881f308ae015c14140b9833611540c7895312de14dc55b4091807e273c4b089c3019225cc0f9812f0ace24dc4fb8407151e0994094406382a200fc03d80250bca02dc031805f026a02440438937025e0322048c13d0171021e043819b123604bc49a4087926604bc48b406382a200fc03d80eb00be009429380d5047206ec01a809102c6014c151823f0096021c03140f78a361e2407b86de80f7054403d40f982921c92074c23b0e29038e07187dd0d6e022437f40e381c6073415380ad0d45038e0e68349054e0944044811c80e31f74038879c810f044408981df0e0e021c35f409b83562472039c7e1004a1aac07180ef0fba03a401286ab01f20a6424b875301360734118807281f3009435586e7043e00ac0e682390e5d03be01a80e98fba09443dd40e3808201ba00ac2810029038602a825881bb02240a0820a81b700a406f82e8811f1fb428987ea80e30f3c047404f809e0bba00dc01b05320c9c012809b05b220544078071027a09f44054063838a01340318933126a09c449b40d1804a05e203bc31704a601da052c0a50fb9031e02c83c0813f0824135872081330264012809f02f600fa060c1a30182148406e40c181f2091c07d810a80b720bc418819f105900060008151027d00060008151027500060b6800102a204ac0e480250b8205ac53f8a2d00de030423f802903a60ba403f812d00b6017c06340c1818207f4068400182da054409f813b110221dc0128a2d0052000403f838b05dd00ce01980da81bf1184003403381be06ac01940df90ae067c42d40db933221640d8898c818b06f4120807a816f02dc06240d7926a24cc0cd893681a301bc344407780ee01d41e640cb846608a433b40c98172247a05bc0b7136606644d440b7833602da062c9af134a07744d640b3886a02ca05fc91b122e066c48f40b9817206640ee891c817324640cf8914816f269c0cf89a4816712cc07140ad8d6e148435d40a380ee00a41c9409986ae026200bc029072d003600680168143053c00b409f89ce005a04ec0e1002d026655f8016812b03bc00b408584f6005a03fc155002d01f61bf801680ef0fac00b407587a6005a036c169002d017e0b7801680bb100c00b40598802005a02ac3d7002d013e0b9801680830d1c00b403f863e02ca01cc9b3136e14cc4da403582ea005a003c47f000e11da019c18b131d00b604e87248057050411a402988fe001c5024023867a011a00dc00708fd00661598224801b05cc00c825f001a01f40eb8085027a04dc00d817b12520664495401b921a0664485401982e6) (ReplayFast.packedGroup 4 0xd5c051807f096200c4017800501e2012414b80fc8007000400180410002094c1ab80a302da003403a804700fe12c40188077018e00bc192833b000a020c02480d1055201a400980e901261ed2002c25306ae01f404e8021001200142778122801b000c0238031008a023c04a400386720212000c16d008200340378015053a00d4507808d00e6006402f800100aa1b0400f86cc80030104006806f002a0a74507808d00e60064083805f006a009c06d81c5093e000424984490005000600e80910001009e110803b003f0f9c044401d82a2230c25988c0803300d437f801900be1c9200ac041001a017c00a8035003a0a74025401d803a0a74016401d80de007438287e3003e0a643b0401f8086022a00ec01f0ac6152c14c807b00a2010c14e8138802b1c9440087f1003e157c2a98299006a029437f400d801a283c0768015054e021a00ac00d141e03b415180650082009c00e80f9002a05143ce401d8082283c07682a3004e01b4015806f038a00dc045801c806f047c0384027804e03e4036806f006d009e3c487bb0f960aec01382a50e9a01bc1218057007a0142013c7cb0576153c36f400d808201bc00682a5004e00461538010806f1f1c36f87cb0f7603dc01b402b848a1bfa008c01100e6015401587c9012e1ffa006c0650082)) (q (ReplayFast.packedGroup 3 0xa940194009800a005c01483bd01be013c051835d008e001c0b68003001200cc14c80d08013019c06d80df08fe01cc076812300de045c03c8063003500160b68003000a0024037800b007e038429480b100b60a8407d812480170024002800b067a0aa40a1400b82da000c18b800900da001403582a901de03b407480b11466283c03080f502b20c843b3810f12650026002816d000600240118047067201bc0058317013201ac03d80590021002e01f800f00ba0384063803901d90026068800582da01bc01a8003000a00fc294805b052e002a002c035004a0244029829900f5000e020800104a6000c01a805f02da) (ReplayFast.packedGroup 0 0x8151008205b40018005000e036c004803501da)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15775 : (runProg 6 (evenMask 217) (s15775,get4 s15775 0) p15775).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1.H2 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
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
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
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
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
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
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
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
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h12 h20 h60 h64 h76 h80 h94 h99 h103 h104 h120 h124
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u95 := (R u94 (R u93 Z1484 93) 94)
  have u89 := (R u94 (R u93 Z1485 93) 94)
  have u85 := (R u94 (R u93 Z1486 93) 94)
  have u77 := (R u94 (R u93 Z1487 93) 94)
  have u125 := (R u94 (R u93 Z1488 93) 94)
  have u30 := (R u94 Z1500 94)
  have u39 := (R u103 Z1977 103)
  have u40 := (R u104 Z2030 104)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s15775 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R (R Z5870 u60 60) u120 120) u124 124),(R u1 Z3 1),(R u1 Z3 1)⟩,Z1154,(R u104 (R u80 Z2470 80) 104),(R (R Z4179 u60 60) u124 124)⟩,⟨⟨(R u1 Z195 1),Z6864,(R u1 Z195 1),(R u1 Z195 1)⟩,(R u12 Z1425 12),(R (R Z2680 u120 120) u124 124),Z4799⟩,⟨⟨(R Z508 u76 76),Z7176,(R Z508 u76 76),(R Z508 u76 76)⟩,Z1828,(R u64 Z3170 64),(R Z5188 u120 120)⟩,⟨⟨(R u80 (R Z829 u76 76) 80),Z7640,(R u80 (R Z829 u76 76) 80),(R u80 (R Z829 u76 76) 80)⟩,Z2183,Z3531,(R (R Z5584 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z6743,(R u65 Z34 65),(R u65 Z34 65)⟩,Z1203,(R u113 Z2516 113),(R (R Z4458 u60 60) u124 124)⟩,⟨⟨Z302,Z6947,Z302,Z302⟩,(R u94 (R u93 Z1532 93) 94),(R u103 Z2830 103),(R Z4855 u120 120)⟩,⟨⟨Z558,Z7275,Z558,Z558⟩,(R u109 (R u103 Z1899 103) 109),(R u64 Z3279 64),(R (R Z5300 u60 60) u124 124)⟩,⟨⟨(R Z957 u20 20),Z7680,(R Z957 u20 20),(R Z957 u20 20)⟩,(R u12 Z2255 12),Z3632,(R (R Z5650 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z6799,(R u65 Z66 65),(R u65 Z66 65)⟩,(R Z1251 u120 120),(R u113 Z2550 113),(R (R Z4682 u60 60) u124 124)⟩,⟨⟨Z354,Z7016,Z354,Z354⟩,(R (R Z1627 u16 16) u30 30),(R u113 Z2927 113),(R (R Z5070 u60 60) u124 124)⟩,⟨⟨(R (R u12 Z591 12) u16 16),(R Z7503 u99 99),(R (R u12 Z591 12) u16 16),(R (R u12 Z591 12) u16 16)⟩,(R u104 (R u103 Z2057 103) 104),Z3382,(R Z5439 u120 120)⟩,⟨⟨Z1024,(R Z7738 u99 99),Z1024,Z1024⟩,(R (R u109 (R Z2328 u77 77) 109) u125 125),Z3758,(R (R Z5740 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z6827,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1353,(R u113 Z2602 113),(R (R Z4722 u60 60) u124 124)⟩,⟨⟨(R u104 Z392 104),(R Z7128 u99 99),(R u104 Z392 104),(R u104 Z392 104)⟩,Z1759,Z2999,Z5147⟩,⟨⟨(R u80 Z755 80),Z7546,(R u80 Z755 80),(R u80 Z755 80)⟩,Z2136,Z3463,(R (R Z5507 u60 60) u124 124)⟩,⟨⟨(R u29 Z1044 29),Z7820,(R u29 Z1044 29),(R u29 Z1044 29)⟩,(R u45 Z2383 45),Z3855,(R (R Z5814 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z6683,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1165,(R u49 Z2495 49),(R (R Z4244 u60 60) u124 124)⟩,⟨⟨Z262,Z6870,Z262,Z262⟩,Z1444,Z2750,(R (R Z4810 u60 60) u124 124)⟩,⟨⟨Z512,Z7227,Z512,Z512⟩,Z1838,(R u64 Z3216 64),Z5213⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z7647,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,Z2189,Z3566,(R (R Z5605 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z6751,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1210,(R u113 Z2521 113),(R (R Z4543 u60 60) u124 124)⟩,⟨⟨Z308,Z6971,Z308,Z308⟩,(R u94 (R u93 Z1536 93) 94),(R u64 Z2842 64),(R Z4872 u120 120)⟩,⟨⟨(R Z562 u76 76),Z7333,(R Z562 u76 76),(R Z562 u76 76)⟩,Z1943,Z3320,(R (R Z5310 u60 60) u124 124)⟩,⟨⟨Z967,Z7691,Z967,Z967⟩,Z2269,Z3641,(R (R Z5690 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z6803,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1321,(R u113 Z2554 113),(R (R Z4698 u60 60) u124 124)⟩,⟨⟨(R Z374 u16 16),Z7027,(R Z374 u16 16),(R Z374 u16 16)⟩,(R u49 (R u1 Z1669 1) 49),(R Z2969 u60 60),(R (R Z5099 u60 60) u124 124)⟩,⟨⟨Z671,Z7509,Z671,Z671⟩,(R u104 (R u103 Z2063 103) 104),Z3393,Z5458⟩,⟨⟨Z1028,Z7754,Z1028,Z1028⟩,(R u45 Z2335 45),Z3773,(R (R Z5750 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z6839 u99 99),(R u65 Z126 65),(R u65 Z126 65)⟩,Z1381,(R u113 Z2616 113),(R (R Z4728 u60 60) u124 124)⟩,⟨⟨(R u104 (R u80 Z397 80) 104),Z7134,(R u104 (R u80 Z397 80) 104),(R u104 (R u80 Z397 80) 104)⟩,Z1763,Z3042,Z5163⟩,⟨⟨(R u80 Z807 80),Z7575,(R u80 Z807 80),(R u80 Z807 80)⟩,Z2165,Z3489,Z5536⟩,⟨⟨Z1108,Z7835,Z1108,Z1108⟩,(R u45 Z2398 45),Z3875,(R (R (R Z5847 u60 60) u120 120) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z6721,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1180,(R u113 Z2507 113),(R (R (R Z4302 u20 20) u60 60) u124 124)⟩,⟨⟨Z270,Z6876,Z270,Z270⟩,(R u29 Z1473 29),Z2777,Z4821⟩,⟨⟨(R u12 Z519 12),Z7235,(R u12 Z519 12),(R u12 Z519 12)⟩,Z1858,(R (R Z3263 u95 95) u125 125),(R (R Z5244 u60 60) u124 124)⟩,⟨⟨(R Z906 u20 20),(R Z7655 u99 99),(R Z906 u20 20),(R Z906 u20 20)⟩,Z2231,Z3578,Z5633⟩⟩,⟨⟨⟨(R u1 Z42 1),Z6758,(R u1 Z42 1),(R u1 Z42 1)⟩,Z1217,(R u49 Z2525 49),Z4552⟩,⟨⟨Z334,Z6979,Z334,Z334⟩,(R u29 Z1564 29),(R u64 Z2849 64),(R (R Z4886 u60 60) u124 124)⟩,⟨⟨(R u12 Z569 12),Z7348,(R u12 Z569 12),(R u12 Z569 12)⟩,(R u104 Z1954 104),Z3337,(R (R (R Z5409 u20 20) u60 60) u124 124)⟩,⟨⟨Z988,(R Z7700 u99 99),Z988,Z988⟩,(R (R Z2294 u76 76) u124 124),Z3647,Z5700⟩⟩,⟨⟨⟨(R u1 Z91 1),Z6815,(R u1 Z91 1),(R u1 Z91 1)⟩,(R Z1328 u30 30),Z2575,Z4708⟩,⟨⟨Z382,Z7083,Z382,Z382⟩,(R u113 (R u65 Z1704 65) 113),Z2978,Z5116⟩,⟨⟨(R (R Z695 u16 16) u30 30),Z7517,(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,(R u104 Z2071 104),Z3451,(R (R Z5470 u60 60) u124 124)⟩,⟨⟨Z1032,(R Z7777 u99 99),Z1032,Z1032⟩,(R u45 Z2339 45),Z3800,(R (R (R Z5783 u60 60) u120 120) u124 124)⟩⟩,⟨⟨⟨(R Z164 u20 20),Z6845,(R Z164 u20 20),(R Z164 u20 20)⟩,Z1406,(R (R Z2652 u20 20) u60 60),Z4761⟩,⟨⟨(R u65 Z434 65),(R Z7142 u99 99),(R u65 Z434 65),(R u65 Z434 65)⟩,Z1789,(R Z3046 u124 124),(R (R Z5175 u60 60) u124 124)⟩,⟨⟨(R u80 Z817 80),(R Z7598 u99 99),(R u80 Z817 80),(R u80 Z817 80)⟩,Z2174,Z3496,Z5549⟩,⟨(R Z1119 u30 30),(R u109 (R u103 Z2419 103) 109),Z4006,(R (R (R Z5857 u60 60) u120 120) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z6731,(R u65 Z29 65),(R u65 Z29 65)⟩,(R (R Z1196 u85 85) u95 95),(R u113 Z2511 113),(R Z4354 u120 120)⟩,⟨⟨Z296,Z6905,Z296,Z296⟩,(R u94 (R u93 Z1528 93) 94),(R Z2786 u120 120),Z4827⟩,⟨⟨Z551,Z7251,Z551,Z551⟩,(R u104 Z1862 104),(R u64 Z3272 64),(R Z5281 u120 120)⟩,⟨⟨Z932,Z7667,Z932,Z932⟩,(R Z2240 u99 99),Z3613,(R (R Z5644 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z6793,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1238,(R u49 Z2530 49),(R (R Z4612 u60 60) u124 124)⟩,⟨⟨(R u103 Z345 103),Z6996,(R u103 Z345 103),(R u103 Z345 103)⟩,(R u29 Z1568 29),(R u64 Z2858 64),(R Z4899 u120 120)⟩,⟨⟨(R u12 Z579 12),Z7390,(R u12 Z579 12),(R u12 Z579 12)⟩,(R u104 (R u103 Z2006 103) 104),Z3357,(R (R Z5428 u60 60) u124 124)⟩,⟨⟨Z1019,Z7725,Z1019,Z1019⟩,(R u45 Z2307 45),Z3675,(R (R Z5714 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z6822,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1347,(R u49 Z2587 49),(R Z4714 u120 120)⟩,⟨⟨(R u104 (R u80 Z388 80) 104),Z7113,(R u104 (R u80 Z388 80) 104),(R u104 (R u80 Z388 80) 104)⟩,Z1735,(R Z2995 u124 124),Z5139⟩,⟨⟨Z724,(R Z7532 u99 99),Z724,Z724⟩,(R u109 Z2116 109),Z3456,(R (R Z5500 u60 60) u124 124)⟩,⟨⟨Z1036,(R Z7788 u99 99),Z1036,Z1036⟩,(R u109 Z2359 109),Z3827,(R (R Z5804 u60 60) u124 124)⟩⟩,⟨⟨⟨Z190,(R Z6852 u99 99),Z190,Z190⟩,Z1413,(R (R Z2676 u120 120) u124 124),Z4772⟩,⟨⟨(R u12 Z472 12),Z7158,(R u12 Z472 12),(R u12 Z472 12)⟩,Z1821,(R u45 (R u29 Z3124 29) 45),(R (R Z5184 u60 60) u124 124)⟩,⟨⟨(R u80 (R Z824 u76 76) 80),Z7633,(R u80 (R Z824 u76 76) 80),(R u80 (R Z824 u76 76) 80)⟩,Z2178,Z3503,(R (R Z5574 u60 60) u124 124)⟩,⟨Z1137,(R u109 (R u103 Z2423 103) 109),(R (R Z4040 u60 60) u124 124),(R Z5865 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z5871 u120 120),(R u1 Z18 1),(R u1 Z18 1)⟩,Z1155,(R u104 (R u80 Z2476 80) 104),(R (R Z4180 u60 60) u124 124)⟩,⟨⟨(R u65 Z221 65),Z6865,(R u65 Z221 65),(R u65 Z221 65)⟩,(R (R Z1435 u20 20) u60 60),(R u49 Z2682 49),Z4802⟩,⟨⟨(R Z509 u76 76),Z7183,(R Z509 u76 76),(R Z509 u76 76)⟩,Z1832,(R Z3183 u30 30),(R (R Z5190 u60 60) u124 124)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z7643 u99 99),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,Z2184,Z3536,(R (R Z5595 u60 60) u124 124)⟩⟩,⟨⟨⟨Z35,Z6744,Z35,Z35⟩,Z1204,(R u113 Z2517 113),(R Z4538 u120 120)⟩,⟨⟨Z303,(R Z6950 u99 99),Z303,Z303⟩,(R u94 (R u93 Z1533 93) 94),(R u103 Z2833 103),(R (R Z4856 u60 60) u124 124)⟩,⟨⟨(R Z559 u76 76),Z7285,(R Z559 u76 76),(R Z559 u76 76)⟩,(R u109 (R u103 Z1911 103) 109),(R u64 Z3280 64),(R (R Z5304 u60 60) u124 124)⟩,⟨⟨(R Z959 u20 20),Z7685,(R Z959 u20 20),(R Z959 u20 20)⟩,(R u12 Z2257 12),Z3633,(R (R Z5651 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z6800,(R u65 Z67 65),(R u65 Z67 65)⟩,(R Z1253 u120 120),(R u113 Z2551 113),(R (R Z4684 u60 60) u124 124)⟩,⟨⟨Z356,Z7017,Z356,Z356⟩,(R u94 (R u80 Z1644 80) 94),(R u113 Z2933 113),Z5091⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z7505,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,(R u104 (R u103 Z2058 103) 104),Z3384,(R (R Z5440 u60 60) u124 124)⟩,⟨⟨Z1025,Z7748,Z1025,Z1025⟩,(R u45 Z2330 45),Z3759,Z5742⟩⟩,⟨⟨⟨(R u65 Z116 65),Z6829,(R u65 Z116 65),(R u65 Z116 65)⟩,(R Z1357 u89 89),(R u113 Z2603 113),(R (R Z4723 u60 60) u124 124)⟩,⟨⟨(R u104 (R u80 Z394 80) 104),Z7130,(R u104 (R u80 Z394 80) 104),(R u104 (R u80 Z394 80) 104)⟩,Z1760,(R Z3023 u60 60),(R (R Z5154 u60 60) u124 124)⟩,⟨⟨(R (R Z776 u77 77) u95 95),Z7547,(R (R Z776 u77 77) u95 95),(R (R Z776 u77 77) u95 95)⟩,Z2150,Z3464,Z5508⟩,⟨⟨Z1095,Z7823,Z1095,Z1095⟩,(R u45 Z2385 45),Z3861,(R (R Z5815 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z6714,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1167,(R u49 Z2496 49),(R Z4254 u20 20)⟩,⟨⟨Z263,Z6871,Z263,Z263⟩,(R (R Z1462 u76 76) u124 124),Z2754,Z4811⟩,⟨⟨(R u12 Z513 12),Z7228,(R u12 Z513 12),(R u12 Z513 12)⟩,(R u104 Z1855 104),(R (R Z3258 u125 125) u128 128),(R Z5218 u120 120)⟩,⟨⟨Z883,Z7649,Z883,Z883⟩,Z2197,Z3572,(R (R Z5614 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z6752,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1211,Z2522,(R (R Z4544 u60 60) u124 124)⟩,⟨⟨Z321,(R Z6973 u99 99),Z321,Z321⟩,(R u29 Z1554 29),Z2844,(R (R Z4873 u60 60) u124 124)⟩,⟨⟨(R Z563 u76 76),(R Z7334 u99 99),(R Z563 u76 76),(R Z563 u76 76)⟩,(R Z1946 u40 40),Z3325,(R (R Z5311 u60 60) u124 124)⟩,⟨⟨Z968,Z7692,Z968,Z968⟩,(R (R Z2291 u76 76) u124 124),Z3642,(R (R Z5695 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z6806,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1322,(R u113 Z2556 113),(R (R Z4699 u60 60) u124 124)⟩,⟨⟨(R (R Z377 u16 16) u40 40),Z7029,(R (R Z377 u16 16) u40 40),(R (R Z377 u16 16) u40 40)⟩,(R u49 (R u1 Z1675 1) 49),(R Z2970 u60 60),Z5101⟩,⟨⟨(R (R Z692 u16 16) u30 30),Z7510,(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,(R u104 (R u103 Z2065 103) 104),Z3395,(R Z5460 u120 120)⟩,⟨⟨Z1029,Z7760,Z1029,Z1029⟩,(R u45 Z2336 45),Z3793,(R (R Z5751 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z6841,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1383,Z2628,Z4730⟩,⟨⟨(R u104 Z398 104),(R Z7138 u99 99),(R u104 Z398 104),(R u104 Z398 104)⟩,Z1774,Z3043,Z5164⟩,⟨⟨(R u80 Z811 80),Z7581,(R u80 Z811 80),(R u80 Z811 80)⟩,Z2166,Z3491,(R Z5538 u120 120)⟩,⟨⟨Z1111,Z7844,Z1111,Z1111⟩,(R u109 Z2409 109),Z3879,(R (R Z5850 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z6722 u99 99),(R u65 Z26 65),(R u65 Z26 65)⟩,Z1181,(R u113 Z2508 113),(R Z4306 u20 20)⟩,⟨⟨Z293,Z6878,Z293,Z293⟩,(R u29 Z1474 29),(R Z2781 u120 120),(R Z4822 u120 120)⟩,⟨⟨(R u12 Z522 12),Z7243,(R u12 Z522 12),(R u12 Z522 12)⟩,Z1859,(R u64 Z3266 64),(R (R Z5255 u60 60) u124 124)⟩,⟨⟨(R Z907 u20 20),(R Z7656 u99 99),(R Z907 u20 20),(R Z907 u20 20)⟩,(R Z2236 u99 99),Z3585,(R (R Z5635 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z6759,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1221,(R u49 Z2526 49),(R (R Z4578 u60 60) u124 124)⟩,⟨⟨(R u103 Z335 103),(R Z6992 u99 99),(R u103 Z335 103),(R u103 Z335 103)⟩,(R u29 Z1565 29),(R u64 Z2851 64),(R (R Z4891 u60 60) u124 124)⟩,⟨⟨(R u12 Z573 12),Z7355,(R u12 Z573 12),(R u12 Z573 12)⟩,(R u104 Z1962 104),Z3351,(R (R Z5413 u20 20) u120 120)⟩,⟨⟨Z1016,Z7712,Z1016,Z1016⟩,(R u45 Z2297 45),Z3649,Z5701⟩⟩,⟨⟨⟨(R u1 Z92 1),Z6818,(R u1 Z92 1),(R u1 Z92 1)⟩,(R Z1330 u30 30),(R u49 Z2576 49),(R (R (R Z4710 u60 60) u120 120) u124 124)⟩,⟨⟨(R u80 Z384 80),Z7090,(R u80 Z384 80),(R u80 Z384 80)⟩,(R u113 (R u65 Z1705 65) 113),Z2989,Z5122⟩,⟨⟨(R u80 Z708 80),Z7524,(R u80 Z708 80),(R u80 Z708 80)⟩,(R u104 Z2074 104),Z3452,(R (R Z5478 u60 60) u124 124)⟩,⟨⟨Z1033,(R Z7778 u99 99),Z1033,Z1033⟩,(R u109 Z2356 109),Z3813,(R (R Z5786 u60 60) u124 124)⟩⟩,⟨⟨⟨Z186,(R Z6849 u99 99),Z186,Z186⟩,(R (R Z1407 u89 89) u95 95),(R (R Z2653 u20 20) u60 60),(R (R Z4765 u60 60) u124 124)⟩,⟨⟨(R u65 Z447 65),Z7152,(R u65 Z447 65),(R u65 Z447 65)⟩,(R Z1791 u39 39),(R Z3047 u124 124),Z5176⟩,⟨⟨(R u80 Z818 80),Z7612,(R u80 Z818 80),(R u80 Z818 80)⟩,Z2175,Z3498,(R (R Z5556 u60 60) u124 124)⟩,⟨(R u94 Z1132 94),(R u109 Z2420 109),(R Z4034 u120 120),(R (R Z5860 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z6734,(R u65 Z30 65),(R u65 Z30 65)⟩,(R Z1199 u95 95),(R u113 Z2512 113),(R (R Z4358 u60 60) u124 124)⟩,⟨⟨Z297,Z6906,Z297,Z297⟩,(R u94 (R u93 Z1529 93) 94),Z2787,Z4831⟩,⟨⟨Z554,(R Z7258 u99 99),Z554,Z554⟩,(R u104 Z1863 104),(R u64 Z3273 64),(R (R Z5282 u60 60) u124 124)⟩,⟨⟨Z933,Z7668,Z933,Z933⟩,Z2242,Z3614,Z5646⟩⟩,⟨⟨⟨(R u65 Z63 65),Z6794,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1244,(R u49 Z2531 49),Z4615⟩,⟨⟨(R u103 Z346 103),(R Z7002 u99 99),(R u103 Z346 103),(R u103 Z346 103)⟩,(R u29 Z1569 29),(R Z2863 u40 40),(R (R Z4901 u60 60) u124 124)⟩,⟨⟨(R u12 Z580 12),Z7489,(R u12 Z580 12),(R u12 Z580 12)⟩,(R u104 (R u103 Z2007 103) 104),Z3359,Z5429⟩,⟨⟨Z1021,(R Z7734 u99 99),Z1021,Z1021⟩,(R u109 Z2318 109),Z3726,(R (R Z5722 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z6823,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1348,(R u49 Z2588 49),(R Z4716 u120 120)⟩,⟨⟨(R u104 Z389 104),Z7115,(R u104 Z389 104),(R u104 Z389 104)⟩,Z1736,(R Z2996 u124 124),Z5141⟩,⟨⟨(R Z745 u16 16),(R Z7533 u99 99),(R Z745 u16 16),(R Z745 u16 16)⟩,(R u109 Z2121 109),Z3458,(R (R (R Z5503 u60 60) u120 120) u124 124)⟩,⟨⟨Z1037,(R Z7789 u99 99),Z1037,Z1037⟩,(R u109 Z2360 109),Z3830,(R (R Z5808 u60 60) u124 124)⟩⟩,⟨⟨⟨(R Z191 u76 76),(R Z6853 u99 99),(R Z191 u76 76),(R Z191 u76 76)⟩,Z1414,(R Z2677 u120 120),Z4773⟩,⟨⟨(R u12 Z475 12),Z7159,(R u12 Z475 12),(R u12 Z475 12)⟩,Z1822,(R u45 (R u29 Z3125 29) 45),Z5185⟩,⟨⟨(R u80 (R Z825 u76 76) 80),(R Z7634 u99 99),(R u80 (R Z825 u76 76) 80),(R u80 (R Z825 u76 76) 80)⟩,Z2179,Z3505,(R (R Z5578 u60 60) u124 124)⟩,⟨(R u94 Z1138 94),(R u109 Z2424 109),(R Z4126 u20 20),(R (R Z5866 u60 60) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5872 u60 60) u124 124),(R u65 Z19 65),(R u65 Z19 65)⟩,Z1158,(R u104 (R u80 Z2479 80) 104),Z4183⟩,⟨⟨(R u65 Z227 65),Z6866,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1440,Z2748,Z4804⟩,⟨⟨Z510,Z7203,Z510,Z510⟩,Z1833,(R (R Z3205 u125 125) u128 128),(R (R Z5191 u60 60) u124 124)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z7645,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,Z2185,Z3540,Z5601⟩⟩,⟨⟨⟨(R u1 Z36 1),Z6745,(R u1 Z36 1),(R u1 Z36 1)⟩,Z1205,(R u113 Z2518 113),(R Z4540 u120 120)⟩,⟨⟨Z305,Z6952,Z305,Z305⟩,(R u94 (R u93 Z1534 93) 94),(R Z2835 u120 120),Z4862⟩,⟨⟨(R Z560 u76 76),Z7308,(R Z560 u76 76),(R Z560 u76 76)⟩,(R u109 (R u103 Z1912 103) 109),(R u64 Z3284 64),(R (R (R Z5307 u60 60) u120 120) u124 124)⟩,⟨⟨(R Z960 u20 20),(R Z7688 u99 99),(R Z960 u20 20),(R Z960 u20 20)⟩,(R u12 Z2260 12),Z3637,(R (R Z5660 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z6801,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u29 Z1255 29),(R u113 Z2552 113),(R Z4694 u120 120)⟩,⟨⟨Z359,Z7022,Z359,Z359⟩,(R u94 (R u80 Z1646 80) 94),Z2946,Z5093⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z7506,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,(R u104 (R u103 Z2060 103) 104),Z3385,Z5441⟩,⟨⟨Z1026,Z7749,Z1026,Z1026⟩,(R u45 Z2331 45),Z3761,(R (R Z5744 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z6834,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1360,(R u113 Z2605 113),(R (R Z4724 u60 60) u124 124)⟩,⟨⟨(R u104 Z395 104),Z7131,(R u104 Z395 104),(R u104 Z395 104)⟩,Z1761,Z3037,(R Z5161 u120 120)⟩,⟨⟨(R u80 Z805 80),Z7559,(R u80 Z805 80),(R u80 Z805 80)⟩,Z2151,Z3465,(R (R Z5518 u60 60) u124 124)⟩,⟨⟨Z1096,Z7824,Z1096,Z1096⟩,(R u45 Z2386 45),Z3866,Z5816⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z6719,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1170,(R u49 Z2505 49),(R Z4262 u20 20)⟩,⟨⟨Z267,Z6874,Z267,Z267⟩,(R (R Z1463 u76 76) u124 124),Z2756,Z4812⟩,⟨⟨(R u12 Z516 12),(R Z7229 u99 99),(R u12 Z516 12),(R u12 Z516 12)⟩,(R u104 Z1856 104),(R (R (R Z3260 u95 95) u125 125) u128 128),Z5220⟩,⟨⟨Z900,(R Z7653 u99 99),Z900,Z900⟩,Z2198,Z3574,(R Z5621 u120 120)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z6755 u99 99),(R u1 Z40 1),(R u1 Z40 1)⟩,Z1215,(R u49 Z2523 49),Z4546⟩,⟨⟨(R Z323 u39 39),Z6975,(R Z323 u39 39),(R Z323 u39 39)⟩,(R u29 Z1555 29),(R u64 Z2845 64),Z4874⟩,⟨⟨(R u12 Z567 12),Z7336,(R u12 Z567 12),(R u12 Z567 12)⟩,(R Z1948 u40 40),Z3327,(R (R (R Z5379 u20 20) u60 60) u124 124)⟩,⟨⟨Z985,(R Z7698 u99 99),Z985,Z985⟩,(R (R Z2292 u76 76) u124 124),Z3644,(R Z5698 u120 120)⟩⟩,⟨⟨⟨Z88,(R Z6809 u99 99),Z88,Z88⟩,Z1323,(R u113 Z2557 113),(R (R Z4700 u60 60) u124 124)⟩,⟨⟨(R (R Z378 u16 16) u40 40),Z7031,(R (R Z378 u16 16) u40 40),(R (R Z378 u16 16) u40 40)⟩,(R u49 (R u1 Z1678 1) 49),Z2971,(R (R Z5112 u60 60) u124 124)⟩,⟨⟨(R Z693 u16 16),Z7512,(R Z693 u16 16),(R Z693 u16 16)⟩,(R u104 Z2067 104),Z3401,(R (R Z5461 u60 60) u124 124)⟩,⟨⟨Z1030,Z7761,Z1030,Z1030⟩,(R u45 Z2337 45),Z3794,(R (R Z5758 u60 60) u124 124)⟩⟩,⟨⟨⟨Z141,Z6842,Z141,Z141⟩,Z1394,(R (R Z2650 u20 20) u60 60),Z4732⟩,⟨⟨(R u104 (R u80 Z399 80) 104),(R Z7139 u99 99),(R u104 (R u80 Z399 80) 104),(R u104 (R u80 Z399 80) 104)⟩,(R Z1786 u39 39),Z3044,Z5173⟩,⟨⟨(R u80 Z812 80),Z7583,(R u80 Z812 80),(R u80 Z812 80)⟩,Z2170,Z3493,(R (R Z5539 u60 60) u124 124)⟩,⟨⟨Z1114,Z7846,Z1114,Z1114⟩,(R u109 (R u103 Z2410 103) 109),Z3881,(R (R Z5851 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z6724,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1193,(R u113 Z2509 113),(R Z4310 u20 20)⟩,⟨⟨Z294,Z6894,Z294,Z294⟩,(R (R u29 Z1483 29) u30 30),(R Z2783 u120 120),(R (R Z4823 u60 60) u124 124)⟩,⟨⟨Z525,(R Z7248 u99 99),Z525,Z525⟩,Z1860,(R u64 Z3267 64),(R (R Z5265 u60 60) u124 124)⟩,⟨⟨Z908,(R Z7657 u99 99),Z908,Z908⟩,(R Z2237 u99 99),Z3589,Z5636⟩⟩,⟨⟨⟨(R u1 Z44 1),Z6760,(R u1 Z44 1),(R u1 Z44 1)⟩,(R Z1226 u20 20),(R u49 Z2528 49),(R (R Z4580 u60 60) u124 124)⟩,⟨⟨(R u103 Z341 103),Z6994,(R u103 Z341 103),(R u103 Z341 103)⟩,(R u29 Z1566 29),Z2853,(R (R Z4895 u60 60) u124 124)⟩,⟨⟨(R u12 Z574 12),(R Z7363 u99 99),(R u12 Z574 12),(R u12 Z574 12)⟩,(R u104 Z1963 104),Z3352,Z5420⟩,⟨⟨Z1017,Z7713,Z1017,Z1017⟩,(R u45 Z2303 45),Z3651,(R (R (R Z5702 u60 60) u120 120) u124 124)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z6819,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u94 Z1344 94),(R u49 Z2578 49),(R (R (R Z4711 u60 60) u120 120) u124 124)⟩,⟨⟨Z385,Z7100,Z385,Z385⟩,Z1723,(R Z2993 u124 124),(R (R Z5124 u60 60) u124 124)⟩,⟨⟨(R u94 (R u80 Z709 80) 94),Z7525,(R u94 (R u80 Z709 80) 94),(R u94 (R u80 Z709 80) 94)⟩,(R (R u104 Z2082 104) u120 120),Z3454,Z5480⟩,⟨⟨Z1034,(R Z7779 u99 99),Z1034,Z1034⟩,(R u109 Z2357 109),Z3818,(R (R Z5787 u60 60) u124 124)⟩⟩,⟨⟨⟨(R Z188 u76 76),(R Z6850 u99 99),(R Z188 u76 76),(R Z188 u76 76)⟩,(R (R Z1409 u89 89) u95 95),Z2670,Z4767⟩,⟨⟨Z465,Z7153,Z465,Z465⟩,Z1818,(R Z3049 u124 124),(R (R Z5180 u60 60) u124 124)⟩,⟨⟨(R u80 Z819 80),Z7614,(R u80 Z819 80),(R u80 Z819 80)⟩,Z2176,Z3500,Z5557⟩,⟨Z1133,(R u109 Z2421 109),(R (R Z4038 u60 60) u124 124),(R (R Z5861 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z6739 u99 99),(R u65 Z31 65),(R u65 Z31 65)⟩,(R (R Z1200 u85 85) u95 95),(R u113 Z2513 113),(R (R Z4410 u60 60) u124 124)⟩,⟨⟨Z299,Z6910,Z299,Z299⟩,(R u94 (R u93 Z1530 93) 94),(R Z2810 u39 39),(R (R Z4835 u60 60) u124 124)⟩,⟨⟨Z556,(R Z7259 u99 99),Z556,Z556⟩,Z1864,(R u64 Z3274 64),Z5283⟩,⟨⟨Z934,Z7669,Z934,Z934⟩,(R u12 Z2249 12),Z3615,(R (R (R Z5647 u60 60) u120 120) u124 124)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z6795,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1248,(R u49 Z2532 49),(R (R Z4662 u60 60) u124 124)⟩,⟨⟨Z347,(R Z7003 u99 99),Z347,Z347⟩,Z1606,Z2893,(R (R Z4902 u60 60) u124 124)⟩,⟨⟨(R u12 Z581 12),Z7501,(R u12 Z581 12),(R u12 Z581 12)⟩,(R u104 (R u103 Z2013 103) 104),Z3372,Z5432⟩,⟨⟨Z1022,(R Z7735 u99 99),Z1022,Z1022⟩,(R u109 Z2319 109),Z3729,(R (R Z5735 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z6824,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1349,(R u49 Z2590 49),(R Z4718 u120 120)⟩,⟨⟨(R u80 Z390 80),Z7121,(R u80 Z390 80),(R u80 Z390 80)⟩,Z1737,Z2997,(R Z5144 u120 120)⟩,⟨⟨(R Z747 u16 16),(R Z7534 u99 99),(R Z747 u16 16),(R Z747 u16 16)⟩,(R u109 Z2122 109),Z3460,(R Z5505 u120 120)⟩,⟨⟨Z1038,Z7818,Z1038,Z1038⟩,(R u109 Z2361 109),Z3847,(R (R (R Z5811 u60 60) u120 120) u124 124)⟩⟩,⟨⟨⟨(R Z192 u76 76),(R Z6854 u99 99),(R Z192 u76 76),(R Z192 u76 76)⟩,(R u12 Z1416 12),(R Z2678 u124 124),Z4774⟩,⟨⟨(R Z506 u76 76),Z7163,(R Z506 u76 76),(R Z506 u76 76)⟩,Z1826,Z3158,Z5186⟩,⟨⟨(R u80 (R Z826 u76 76) 80),Z7636,(R u80 (R Z826 u76 76) 80),(R u80 (R Z826 u76 76) 80)⟩,Z2180,Z3506,Z5579⟩,⟨(R Z1144 u85 85),Z2435,Z4155,(R (R Z5867 u60 60) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z6681,(R u65 Z20 65),(R u65 Z20 65)⟩,Z1160,(R u49 Z2492 49),(R (R Z4242 u60 60) u124 124)⟩,⟨⟨Z261,Z6869,Z261,Z261⟩,Z1441,Z2749,(R Z4809 u120 120)⟩,⟨⟨(R Z511 u76 76),Z7210,(R Z511 u76 76),(R Z511 u76 76)⟩,Z1834,Z3211,Z5210⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z7646,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,Z2187,Z3547,(R Z5604 u120 120)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z6750,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1209,(R u113 Z2519 113),(R (R Z4542 u60 60) u124 124)⟩,⟨⟨Z306,Z6956,Z306,Z306⟩,(R u94 (R u93 Z1535 93) 94),Z2841,(R (R Z4865 u60 60) u124 124)⟩,⟨⟨(R Z561 u76 76),Z7332,(R Z561 u76 76),(R Z561 u76 76)⟩,Z1924,Z3319,(R Z5308 u120 120)⟩,⟨⟨Z962,Z7690,Z962,Z962⟩,(R Z2263 u60 60),Z3639,(R (R Z5669 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z6802,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1307,(R u113 Z2553 113),(R Z4696 u120 120)⟩,⟨⟨Z365,Z7023,Z365,Z365⟩,(R u80 Z1649 80),Z2965,(R Z5098 u120 120)⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z7507,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,(R u104 (R u103 Z2061 103) 104),Z3392,Z5455⟩,⟨⟨Z1027,Z7751,Z1027,Z1027⟩,(R u45 Z2333 45),Z3763,(R (R (R Z5747 u60 60) u120 120) u124 124)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z6836,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1368,(R u113 Z2614 113),(R (R Z4726 u60 60) u124 124)⟩,⟨⟨(R u80 Z396 80),Z7132,(R u80 Z396 80),(R u80 Z396 80)⟩,Z1762,Z3038,(R (R Z5162 u60 60) u124 124)⟩,⟨⟨(R u80 Z806 80),Z7571,(R u80 Z806 80),(R u80 Z806 80)⟩,Z2156,Z3488,(R (R Z5529 u60 60) u124 124)⟩,⟨⟨Z1107,Z7825,Z1107,Z1107⟩,(R u45 Z2395 45),Z3868,(R (R Z5844 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z6720,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1172,(R u113 Z2506 113),(R (R Z4298 u20 20) u120 120)⟩,⟨⟨Z269,Z6875,Z269,Z269⟩,(R (R Z1464 u76 76) u124 124),Z2768,Z4815⟩,⟨⟨(R u12 Z518 12),Z7231,(R u12 Z518 12),(R u12 Z518 12)⟩,(R u104 Z1857 104),(R (R (R Z3261 u95 95) u125 125) u128 128),(R Z5231 u120 120)⟩,⟨⟨Z901,(R Z7654 u99 99),Z901,Z901⟩,Z2225,Z3575,Z5623⟩⟩,⟨⟨⟨(R u1 Z41 1),Z6757,(R u1 Z41 1),(R u1 Z41 1)⟩,Z1216,(R u49 Z2524 49),Z4550⟩,⟨⟨(R Z326 u39 39),Z6977,(R Z326 u39 39),(R Z326 u39 39)⟩,(R u29 Z1556 29),Z2847,Z4875⟩,⟨⟨(R u12 Z568 12),Z7340,(R u12 Z568 12),(R u12 Z568 12)⟩,(R u104 Z1951 104),Z3328,(R (R (R Z5387 u20 20) u60 60) u124 124)⟩,⟨⟨Z986,(R Z7699 u99 99),Z986,Z986⟩,(R (R Z2293 u76 76) u124 124),Z3645,(R (R Z5699 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z6811,(R u1 Z89 1),(R u1 Z89 1)⟩,Z1327,(R u113 Z2558 113),Z4704⟩,⟨⟨(R (R Z379 u16 16) u40 40),Z7034,(R (R Z379 u16 16) u40 40),(R (R Z379 u16 16) u40 40)⟩,(R u113 (R u65 Z1695 65) 113),(R Z2972 u60 60),Z5113⟩,⟨⟨(R (R Z694 u16 16) u30 30),(R Z7513 u99 99),(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,(R u104 Z2069 104),Z3433,Z5463⟩,⟨⟨Z1031,(R Z7776 u99 99),Z1031,Z1031⟩,(R u45 Z2338 45),Z3799,(R (R Z5780 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u12 Z159 12),Z6843,(R u12 Z159 12),(R u12 Z159 12)⟩,Z1396,(R Z2651 u20 20),Z4755⟩,⟨⟨Z429,(R Z7140 u99 99),Z429,Z429⟩,(R Z1788 u39 39),Z3045,(R Z5174 u120 120)⟩,⟨⟨(R u80 Z813 80),Z7590,(R u80 Z813 80),(R u80 Z813 80)⟩,Z2171,Z3495,(R (R Z5548 u60 60) u124 124)⟩,⟨(R Z1116 u30 30),(R u109 Z2411 109),Z3990,(R (R Z5854 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z6726,(R u65 Z28 65),(R u65 Z28 65)⟩,(R (R Z1195 u85 85) u95 95),(R u113 Z2510 113),Z4326⟩,⟨⟨Z295,Z6903,Z295,Z295⟩,(R u94 (R u93 Z1527 93) 94),(R Z2784 u120 120),Z4824⟩,⟨⟨Z531,Z7250,Z531,Z531⟩,(R u104 Z1861 104),(R u64 Z3268 64),(R (R Z5274 u60 60) u124 124)⟩,⟨⟨Z930,(R Z7658 u99 99),Z930,Z930⟩,(R Z2239 u99 99),Z3595,(R Z5643 u120 120)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z6774,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1232,(R u49 Z2529 49),(R (R Z4611 u60 60) u124 124)⟩,⟨⟨(R u103 Z344 103),Z6995,(R u103 Z344 103),(R u103 Z344 103)⟩,(R u29 Z1567 29),(R u64 Z2855 64),(R (R (R Z4898 u60 60) u120 120) u124 124)⟩,⟨⟨(R u12 Z575 12),Z7377,(R u12 Z575 12),(R u12 Z575 12)⟩,(R u104 Z1966 104),Z3353,(R Z5427 u120 120)⟩,⟨⟨Z1018,Z7715,Z1018,Z1018⟩,(R u45 Z2304 45),Z3672,(R (R Z5705 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z6820 u99 99),(R u1 Z100 1),(R u1 Z100 1)⟩,(R u94 Z1345 94),(R u49 Z2579 49),(R (R (R Z4712 u60 60) u120 120) u124 124)⟩,⟨⟨(R u104 Z386 104),Z7111,(R u104 Z386 104),(R u104 Z386 104)⟩,Z1734,(R Z2994 u124 124),Z5125⟩,⟨⟨(R u80 Z712 80),Z7526,(R u80 Z712 80),(R u80 Z712 80)⟩,(R u109 Z2110 109),Z3455,(R (R Z5496 u60 60) u124 124)⟩,⟨⟨Z1035,(R Z7782 u99 99),Z1035,Z1035⟩,(R u109 Z2358 109),Z3823,(R (R Z5799 u60 60) u124 124)⟩⟩,⟨⟨⟨(R Z189 u76 76),(R Z6851 u99 99),(R Z189 u76 76),(R Z189 u76 76)⟩,(R (R Z1412 u89 89) u95 95),(R (R Z2675 u120 120) u124 124),Z4770⟩,⟨⟨(R u12 Z471 12),Z7154,(R u12 Z471 12),(R u12 Z471 12)⟩,Z1820,(R u45 (R u29 Z3115 29) 45),(R Z5183 u120 120)⟩,⟨⟨(R u80 Z823 80),Z7625,(R u80 Z823 80),(R u80 Z823 80)⟩,Z2177,Z3501,(R (R Z5569 u60 60) u124 124)⟩,⟨(R u94 Z1135 94),(R u109 (R u103 Z2422 103) 109),(R (R Z4039 u60 60) u124 124),(R (R (R Z5863 u60 60) u120 120) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z6741,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1201,(R u113 Z2514 113),(R (R Z4412 u60 60) u124 124)⟩,⟨⟨Z300,Z6920,Z300,Z300⟩,(R u94 (R u93 Z1531 93) 94),(R u103 Z2827 103),Z4836⟩,⟨⟨Z557,Z7272,Z557,Z557⟩,(R Z1868 u99 99),(R u64 Z3278 64),(R (R Z5295 u60 60) u124 124)⟩,⟨⟨Z954,Z7670,Z954,Z954⟩,(R u12 Z2251 12),Z3620,(R Z5648 u120 120)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z6797 u99 99),(R u65 Z65 65),(R u65 Z65 65)⟩,(R Z1250 u120 120),(R u113 Z2549 113),(R (R Z4664 u60 60) u124 124)⟩,⟨⟨Z353,(R Z7004 u99 99),Z353,Z353⟩,(R u64 Z1624 64),(R u113 Z2921 113),Z5061⟩,⟨⟨(R u12 Z585 12),Z7502,(R u12 Z585 12),(R u12 Z585 12)⟩,(R u103 (R Z2029 u99 99) 103),Z3373,Z5434⟩,⟨⟨Z1023,(R Z7736 u99 99),Z1023,Z1023⟩,(R u109 Z2322 109),Z3756,(R Z5739 u120 120)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z6825,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u94 Z1350 94),(R u49 Z2591 49),(R Z4720 u120 120)⟩,⟨⟨Z391,Z7123,Z391,Z391⟩,Z1749,(R Z2998 u124 124),(R (R Z5145 u60 60) u124 124)⟩,⟨⟨(R Z748 u16 16),(R Z7536 u99 99),(R Z748 u16 16),(R Z748 u16 16)⟩,Z2133,Z3462,(R (R Z5506 u60 60) u124 124)⟩,⟨⟨Z1039,Z7819,Z1039,Z1039⟩,(R u109 Z2365 109),Z3854,(R Z5813 u120 120)⟩⟩,⟨⟨⟨(R Z193 u76 76),Z6863,(R Z193 u76 76),(R Z193 u76 76)⟩,(R u12 Z1419 12),(R (R Z2679 u120 120) u124 124),Z4778⟩,⟨⟨(R Z507 u76 76),Z7165,(R Z507 u76 76),(R Z507 u76 76)⟩,Z1827,(R u64 Z3169 64),(R (R (R Z5187 u60 60) u120 120) u124 124)⟩,⟨⟨(R u80 (R Z828 u76 76) 80),Z7638,(R u80 (R Z828 u76 76) 80),(R u80 (R Z828 u76 76) 80)⟩,Z2182,Z3527,(R (R (R Z5581 u60 60) u120 120) u124 124)⟩,⟨Z1148,(R (R Z2457 u16 16) u40 40),(R (R Z4178 u60 60) u124 124),(R (R (R Z5869 u60 60) u120 120) u124 124)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15775 ok15775)

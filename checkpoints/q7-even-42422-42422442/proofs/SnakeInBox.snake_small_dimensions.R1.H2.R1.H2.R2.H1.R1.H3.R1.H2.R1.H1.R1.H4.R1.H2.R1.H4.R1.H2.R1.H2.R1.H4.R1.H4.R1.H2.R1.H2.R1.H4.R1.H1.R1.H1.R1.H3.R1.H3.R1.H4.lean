import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s35762 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3326245) (lf 57349) (lf 57349)) (node (lf 12416524453) (lf 1144026468625399884) (lf 12416524453) (lf 12416524453)) (node (lf 15638143177) (lf 8855220868584682405918) (lf 15638143177) (lf 15638143177)) (node (lf 7449927751) (lf 1130531060825522212) (lf 7449927751) (lf 7449927751))) (node (node (lf 9740205138888510980100) (lf 3211625) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 7583834129) (lf 7084324422609508073488) (lf 7583834129) (lf 7583834129)) (node (lf 1080987069563076752) (lf 8265006128515753967656) (lf 1080987069563076752) (lf 1080987069563076752)) (node (lf 8855504637150434525356) (lf 1152999579059339272) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 1140973581) (lf 10603749406) (lf 1140973581) (lf 1140973581)) (node (lf 66524279136309) (lf 123155906297886) (lf 66524279136309) (lf 66524279136309)) (node (lf 9076798002144061472918) (lf 9298122879135705120814) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 139104664461493) (lf 1153056755543883812) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 10671546511) (lf 900827139132686376) (lf 10671546511) (lf 10671546511)) (node (lf 17248559295) (lf 109964048269376) (lf 17248559295) (lf 17248559295)) (node (lf 17114587351) (lf 1080981566367072342) (lf 17114587351) (lf 17114587351)) (lf 1139548161054703836))) (node (node (node (lf 1138823) (lf 3350935) (lf 1138823) (lf 1138823)) (node (lf 15772000427) (lf 1135024766928781398) (lf 15772000427) (lf 15772000427)) (node (lf 12249124504285601153092) (lf 9371846796239801221150) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 66527500509225) (lf 140754334187576) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 5033287691) (lf 3162487) (lf 5033287691) (lf 5033287691)) (node (lf 64325255864371) (lf 7822230214356251344912) (lf 64325255864371) (lf 64325255864371)) (node (lf 102762974726248130400632900) (lf 8855401018067335692328) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 17114734831) (lf 8707754990291166740488) (lf 17114734831) (lf 17114734831))) (node (node (lf 10134659219) (lf 13422362691) (lf 10134659219) (lf 10134659219)) (node (lf 105565532897448) (lf 11275272232) (lf 105565532897448) (lf 105565532897448)) (node (lf 119311441764553) (lf 900818889574252596) (lf 119311441764553) (lf 119311441764553)) (node (lf 69826975162423) (lf 9076770969544670511172) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 352291) (lf 107213927415852) (lf 352291) (lf 352291)) (node (lf 97926681079912863791333380) (lf 139651399532616) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 2105569) (lf 1130534357481406472) (lf 2105569) (lf 2105569)) (lf 141304359002305))) (node (node (node (lf 4630814725) (lf 3342663) (lf 4630814725) (lf 4630814725)) (node (lf 95119165653132) (lf 100065222246416) (lf 95119165653132) (lf 95119165653132)) (node (lf 1663175) (lf 1144001175227400222) (lf 1663175) (lf 1663175)) (node (lf 1080992019110232232) (lf 1130533262130511942) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 95117487743109) (lf 3473789) (lf 95117487743109) (lf 95117487743109)) (node (lf 134702591025317) (lf 864770301345923088) (lf 134702591025317) (lf 134702591025317)) (node (lf 8117540287063797563540) (lf 810742498980167724) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 132507192107241) (lf 7969822179145682452492) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 117110136283269) (lf 1597560) (lf 117110136283269) (lf 117110136283269)) (node (lf 137451705614506) (lf 98967723868206) (lf 137451705614506) (lf 137451705614506)) (node (lf 1827019) (lf 954868682172563520) (lf 1827019) (lf 1827019)) (node (lf 9372058511608756486326) (lf 1153055659521900632) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 125906229502117) (lf 954870335466537012) (lf 125906229502117) (lf 125906229502117)) (node (lf 98531217821732469624815622) (lf 14362280022) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1990891) (lf 1130504671069667342) (lf 1990891) (lf 1990891)) (lf 3350935))) (node (node (node (lf 1543626759) (lf 3359067) (lf 1543626759) (lf 1543626759)) (node (lf 7583686701) (lf 7084261372214724771856) (lf 7583686701) (lf 7583686701)) (node (lf 1974477) (lf 783718702192640040) (lf 1974477) (lf 1974477)) (node (lf 139104396091627) (lf 1130534364192292972) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 96216999387275) (lf 810727102260609040) (lf 96216999387275) (lf 96216999387275)) (node (lf 11437512784544570728470) (lf 9371909838938003128336) (lf 11437512784544570728470) (lf 11437512784544570728470)) (node (lf 119311441748119) (lf 9371765740242601426990) (lf 119311441748119) (lf 119311441748119)) (node (lf 16577880243) (lf 9076861011850404134926) (lf 16577880243) (lf 16577880243))) (node (node (lf 963857191810515078) (lf 900827138461597726) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 8523341871) (lf 117659824472116) (lf 8523341871) (lf 8523341871)) (node (lf 14832804045) (lf 1080973869785677896) (lf 14832804045) (lf 14832804045)) (lf 1040507)) (node (node (lf 100067236446342) (lf 1144021520621748288) (lf 100067236446342) (lf 100067236446342)) (node (lf 57729259970569) (lf 6715371534432717832222) (lf 57729259970569) (lf 57729259970569)) (node (lf 15906709733) (lf 1130537656821645332) (lf 15906709733) (lf 15906709733)) (lf 3277077)))) (node (node (node (node (lf 155655) (lf 3244337) (lf 155655) (lf 155655)) (node (lf 15637881001) (lf 1080980466318344259) (lf 15637881001) (lf 15637881001)) (node (lf 8560262138234951729288) (lf 810734802398773278) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15638257863) (lf 1130538757407031332) (lf 15638257863) (lf 15638257863))) (node (node (lf 9740205152083120300036) (lf 3342697) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 1466419) (lf 774698308798349328) (lf 1466419) (lf 1466419)) (node (lf 16309199059) (lf 900812292504485928) (lf 16309199059) (lf 16309199059)) (node (lf 69826572574823) (lf 8560027915313891016712) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 79724190736521) (lf 11543273516) (lf 79724190736521) (lf 79724190736521)) (node (lf 35737953542185) (lf 139648580960286) (lf 35737953542185) (lf 35737953542185)) (node (lf 48934106603593) (lf 9298239972726016966702) (lf 48934106603593) (lf 48934106603593)) (node (lf 1135041812513980596) (lf 9076770962947600744504) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 14966579343) (lf 92367030124579) (lf 14966579343) (lf 14966579343)) (node (lf 565315) (lf 123158187999296) (lf 565315) (lf 565315)) (node (lf 17114587295) (lf 1135039055815180400) (lf 17114587295) (lf 17114587295)) (lf 14093884496544365527102))) (node (node (node (lf 1597579) (lf 3522881) (lf 1597579) (lf 1597579)) (node (lf 1053937981860438154) (lf 131949449314339) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 13758980293) (lf 9298077834343338311710) (lf 13758980293) (lf 13758980293)) (node (lf 108807751456828358694338600) (lf 972885279906660420) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 11476787339) (lf 3309943) (lf 11476787339) (lf 11476787339)) (node (lf 64325255864341) (lf 7084369458605781860368) (lf 64325255864341) (lf 64325255864341)) (node (lf 134704738771155) (lf 9298167911833444024360) (lf 134704738771155) (lf 134704738771155)) (node (lf 140203773485231) (lf 8707836055084459556872) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 14161207443) (lf 13691805772) (lf 14161207443) (lf 14161207443)) (node (lf 499739) (lf 98967589650476) (lf 499739) (lf 499739)) (node (lf 123159866687688) (lf 7822284278442500816950) (lf 123159866687688) (lf 123159866687688)) (node (lf 140204310421719) (lf 8560262136579375169606) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 88253503491431971867082756) (lf 918841538044854318) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 117111478853765) (lf 131955086458956) (lf 117111478853765) (lf 117111478853765)) (node (lf 876647) (lf 1130484879725854732) (lf 876647) (lf 876647)) (lf 141304224555201))) (node (node (node (lf 13221568645) (lf 3457357) (lf 13221568645) (lf 13221568645)) (node (lf 129753983254668) (lf 116557896908816) (lf 129753983254668) (lf 129753983254668)) (node (lf 1958087) (lf 6715389554328785485864) (lf 1958087) (lf 1958087)) (node (lf 15906726091) (lf 140754334302278) (lf 15906726091) (lf 15906726091))) (node (node (lf 11610988677) (lf 3383707) (lf 11610988677) (lf 11610988677)) (node (lf 1098979476296319140) (lf 7822320286348798918672) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 9003002018649834291348) (lf 7896161321232462676012) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 17248952559) (lf 7969885229540465754124) (lf 17248952559) (lf 17248952559))) (node (node (lf 47832447049751) (lf 17047249022) (lf 47832447049751) (lf 47832447049751)) (node (lf 4094074925) (lf 112161863598126) (lf 4094074925) (lf 4094074925)) (node (lf 2056395) (lf 1080969471739166784) (lf 2056395) (lf 2056395)) (node (lf 66528440295513) (lf 9076870070726705397868) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 1026919682362613892) (lf 107214464286772) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 14430036103) (lf 15033368672) (lf 14430036103) (lf 14430036103)) (node (lf 1876069) (lf 1130531059349127182) (lf 1876069) (lf 1876069)) (lf 3383707))) (node (node (node (lf 10134560903) (lf 3375457) (lf 10134560903) (lf 10134560903)) (node (lf 4362461201) (lf 8855148803294062952464) (lf 4362461201) (lf 4362461201)) (node (lf 1646737) (lf 7527082322370501181480) (lf 1646737) (lf 1646737)) (node (lf 130307900154029) (lf 1130538762238869612) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 10671497359) (lf 918841536031588368) (lf 10671497359) (lf 10671497359)) (node (lf 12416639127) (lf 1143993478646005776) (lf 12416639127) (lf 12416639127)) (node (lf 119311441649815) (lf 8265006131814288850990) (lf 119311441649815) (lf 119311441649815)) (node (lf 68727597867123) (lf 1153055654958497812) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 7896026205551422750854) (lf 954870333990141982) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12953575583) (lf 138550545711156) (lf 12953575583) (lf 12953575583)) (node (lf 1810637) (lf 7896161338824648720460) (lf 1810637) (lf 1810637)) (lf 2056427)) (node (node (lf 126456052433030) (lf 1080973869248479267) (lf 126456052433030) (lf 126456052433030)) (node (lf 128106595147973) (lf 8855193846986918133790) (lf 128106595147973) (lf 128106595147973)) (node (lf 16443613413) (lf 1130504671606538262) (lf 16443613413) (lf 16443613413)) (lf 3293463)))) (node (node (node (node (lf 286731) (lf 3359031) (lf 286731) (lf 286731)) (node (lf 128104447385737) (lf 1135023662652096579) (lf 128104447385737) (lf 128104447385737)) (node (lf 1679563) (lf 7896026205547059920926) (lf 1679563) (lf 1679563)) (node (lf 1958119) (lf 972878680487821339) (lf 1958119) (lf 1958119))) (node (node (lf 900799099506311300) (lf 3162479) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 12148170899) (lf 7084333429808762830864) (lf 12148170899) (lf 12148170899)) (node (lf 16309182611) (lf 8265060171711282511912) (lf 16309182611) (lf 16309182611)) (node (lf 13503584177088541573166) (lf 9076626821371245559816) (lf 13503584177088541573166) (lf 13503584177088541573166))) (node (node (lf 9731956873) (lf 13087653934) (lf 9731956873) (lf 9731956873)) (node (lf 94300641436780481776877608) (lf 100066832859176) (lf 94300641436780481776877608) (lf 94300641436780481776877608)) (node (lf 66526426882121) (lf 7379517383576880857140) (lf 66526426882121) (lf 66526426882121)) (node (lf 1135041811574325428) (lf 9076861034940148318264) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 1843359) (lf 900827139401121836) (lf 1843359) (lf 1843359)) (node (lf 1614019) (lf 139650862661696) (lf 1614019) (lf 1614019)) (node (lf 1585320401457348696) (lf 1130485978969063432) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 140204310388959))) (node (node (node (lf 872488965) (lf 3227973) (lf 872488965) (lf 872488965)) (node (lf 7315234853) (lf 138551552344184) (lf 7315234853) (lf 7315234853)) (node (lf 14832738501) (lf 963857189729648670) (lf 14832738501) (lf 14832738501)) (node (lf 128108608430249) (lf 1130534361507938372) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 81000834017446539126980612) (lf 3506553) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 93091568025198314593337364) (lf 819734305072136208) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 134705007239381) (lf 1144006672785539112) (lf 134705007239381) (lf 134705007239381)) (node (lf 16040911023) (lf 1153040260990173192) (lf 16040911023) (lf 16040911023))) (node (node (lf 1243022085866012676) (lf 14362894422) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 1007679) (lf 112161729380396) (lf 1007679) (lf 1007679)) (node (lf 761931) (lf 8855337975369133785142) (lf 761931) (lf 761931)) (node (lf 140204310323383) (lf 1153056757825585222) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 88255274414894044026257412) (lf 1080971124630487086) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 7822338331541218279556) (lf 117661971955796) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 106994141370981130044981282) (lf 1130511268005314572) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 1157564758318907584))) (node (node (node (lf 11074183301) (lf 3424597) (lf 11074183301) (lf 11074183301)) (node (lf 7449468943) (lf 9664659472) (lf 7449468943) (lf 7449468943)) (node (lf 1958031) (lf 8264916056523206393896) (lf 1958031) (lf 1958031)) (node (lf 1941613) (lf 1130537661385048152) (lf 1941613) (lf 1941613))) (node (node (lf 7527046280383705464964) (lf 3539327) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1499191) (lf 7822338300747308433424) (lf 1499191) (lf 1499191)) (node (lf 65426915254295) (lf 8855446056262632734764) (lf 65426915254295) (lf 65426915254295)) (node (lf 17248952553) (lf 1153040261258608652) (lf 17248952553) (lf 17248952553))) (node (node (lf 100615985488019) (lf 783713201077731358) (lf 100615985488019) (lf 100615985488019)) (node (lf 4362592311) (lf 131953073193006) (lf 4362592311) (lf 4362592311)) (node (lf 6510321741) (lf 9372081002112122585152) (lf 6510321741) (lf 6510321741)) (lf 66528306077753)) (node (node (lf 15503581353) (lf 1080963973643788342) (lf 15503581353) (lf 15503581353)) (node (lf 48933166964805) (lf 138554572243056) (lf 48933166964805) (lf 48933166964805)) (node (lf 7047258149) (lf 1130485979774369812) (lf 7047258149) (lf 7047258149)) (lf 3293449))) (node (node (node (lf 1171591) (lf 3490145) (lf 1171591) (lf 1171591)) (node (lf 3020234769) (lf 6420223621556246741008) (lf 3020234769) (lf 3020234769)) (node (lf 15101173961) (lf 9297969753449839362088) (lf 15101173961) (lf 15101173961)) (node (lf 139104396091565) (lf 140754334629998) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 11745222795) (lf 963877532305375248) (lf 11745222795) (lf 11745222795)) (node (lf 16577388723) (lf 95668115193886) (lf 16577388723) (lf 16577388723)) (node (lf 135804116164759) (lf 8855337970971087274030) (lf 135804116164759) (lf 135804116164759)) (node (lf 66528305913909) (lf 9076861016248450646038) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1810573) (lf 1080971123556745246) (lf 1810573) (lf 1810573)) (node (lf 17114325175) (lf 112162400469046) (lf 17114325175) (lf 17114325175)) (node (lf 8523620447) (lf 9298122895628379537484) (lf 8523620447) (lf 8523620447)) (lf 14020088513050675216444)) (node (node (lf 7046766629) (lf 1144024269602144328) (lf 7046766629) (lf 7046766629)) (node (lf 128107668906183) (lf 6420241643651337650206) (lf 128107668906183) (lf 128107668906183)) (node (lf 16443547813) (lf 1130533258909286422) (lf 16443547813) (lf 16443547813)) (lf 3440927)))) (node (node (node (node (lf 1106053) (lf 3277113) (lf 1106053) (lf 1106053)) (node (lf 3154485291) (lf 1080981565829988419) (lf 3154485291) (lf 3154485291)) (node (lf 1663115) (lf 9297978755151535980574) (lf 1663115) (lf 1663115)) (node (lf 1908841) (lf 1130534360702631992) (lf 1908841) (lf 1908841))) (node (node (lf 900812294115631236) (lf 3482023) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 16308920467) (lf 9297942718657935556624) (lf 16308920467) (lf 16308920467)) (node (lf 48933972254741) (lf 8855392010868080934952) (lf 48933972254741) (lf 48933972254741)) (node (lf 132507192090799) (lf 8560172030501967134728) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1187981) (lf 12214255651) (lf 1187981) (lf 1187981)) (node (lf 106115288719529) (lf 116559507521576) (lf 106115288719529) (lf 106115288719529)) (node (lf 66526963769417) (lf 864790092555223092) (lf 66526963769417) (lf 66526963769417)) (node (lf 66528440148023) (lf 7969885260326791331908) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 1843345) (lf 963864884029186092) (lf 1843345) (lf 1843345)) (node (lf 1613893) (lf 123158724870216) (lf 1613893) (lf 1613893)) (node (lf 141302345474265) (lf 1130512367248523272) (lf 141302345474265) (lf 141302345474265)) (lf 9445881521099197104318))) (node (node (node (lf 2483134469) (lf 3162439) (lf 2483134469) (lf 2483134469)) (node (lf 95119232770189) (lf 92368640737296) (lf 95119232770189) (lf 95119232770189)) (node (lf 15906480269) (lf 9371954882630858309662) (lf 15906480269) (lf 15906480269)) (node (lf 1080992019110461640) (lf 140750642700356) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 11610988683) (lf 3375485) (lf 11610988683) (lf 11610988683)) (node (lf 99517816152213) (lf 7527136352371890192400) (lf 99517816152213) (lf 99517816152213)) (node (lf 134704738771093) (lf 9297942734051098345516) (lf 134704738771093) (lf 134704738771093)) (node (lf 62129856946281) (lf 1153056753664835592) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 117110136283283) (lf 16107044931) (lf 117110136283283) (lf 117110136283283)) (node (lf 2056383) (lf 131952938975276) (lf 2056383) (lf 2056383)) (node (lf 1810643) (lf 8855401025763917086774) (lf 1810643) (lf 1810643)) (node (lf 1144050111280365750) (lf 9076861052532334362712) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 99517145063557) (lf 819754092724666420) (lf 99517145063557) (lf 99517145063557)) (node (lf 1630279) (lf 138552693194836) (lf 1630279) (lf 1630279)) (node (lf 1876163) (lf 1130533258238197772) (lf 1876163) (lf 1876163)) (lf 3219847))) (node (node (node (lf 1105927) (lf 3539287) (lf 1105927) (lf 1105927)) (node (lf 1071961176664260750) (lf 6346391609265000529936) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 16040648847) (lf 7084333443002902364200) (lf 16040648847) (lf 16040648847)) (node (lf 62129722466349) (lf 1130534363923857512) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 9961376916589078724614) (lf 711647910458277904) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 11437260579666835947542) (lf 8855391997673941401616) (lf 11437260579666835947542) (lf 11437260579666835947542)) (node (lf 103366625961301253300994070) (lf 8855247898978539700270) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16577896691) (lf 7969885230639977381902) (lf 16577896691) (lf 16577896691))) (node (node (lf 118208171532423) (lf 819741998096760862) (lf 118208171532423) (lf 118208171532423)) (node (lf 4228309039) (lf 100067638165556) (lf 4228309039) (lf 4228309039)) (node (lf 8389369933) (lf 9298113886230101524552) (lf 8389369933) (lf 8389369933)) (lf 13872496543863466033208)) (node (node (lf 12282355847) (lf 963875879145463872) (lf 12282355847) (lf 12282355847)) (node (lf 48933166964745) (lf 139654889193596) (lf 48933166964745) (lf 48933166964745)) (node (lf 7852564549) (lf 1130512368053829652) (lf 7852564549) (lf 7852564549)) (lf 3162383))) (node (node (node (lf 1630343) (lf 3195235) (lf 1630343) (lf 1630343)) (node (lf 7583670289) (lf 7895963147455695224848) (lf 7583670289) (lf 7583670289)) (node (lf 16175079625) (lf 8264961092519480180776) (lf 16175079625) (lf 16175079625)) (node (lf 130307497500845) (lf 7969624018563054534664) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 11745353871) (lf 107212048367632) (lf 11745353871) (lf 11745353871)) (node (lf 16577388695) (lf 109961766567966) (lf 16577388695) (lf 16577388695)) (node (lf 9076798002144061571270) (lf 9298077843139431333934) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 139104664576213) (lf 1153040262869221412) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 10551960965571011592206) (lf 1135014319085289502) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1581121) (lf 131953610063926) (lf 1581121) (lf 1581121)) (node (lf 8523603999) (lf 9371909876321398472788) (lf 8523603999) (lf 8523603999)) (lf 141304224719069)) (node (node (lf 3825541129) (lf 1080976073842098252) (lf 3825541129) (lf 3825541129)) (node (lf 15638012101) (lf 6715398556030482104350) (lf 15638012101) (lf 15638012101)) (node (lf 7449944167) (lf 1130504672546062372) (lf 7449944167) (lf 7449944167)) (lf 3195173))))) (node (node (node (node (node (lf 90117) (lf 3195179) (lf 90117) (lf 90117)) (node (lf 11342749833) (lf 963886881576763476) (lf 11342749833) (lf 11342749833)) (node (lf 14564270217) (lf 7527082316872943042590) (lf 14564270217) (lf 14564270217)) (node (lf 7986798663) (lf 1130533259848810532) (lf 7986798663) (lf 7986798663))) (node (node (lf 79791760605864921497911300) (lf 3228009) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 11216124835161132335144) (lf 7379472327789397770256) (lf 11216124835161132335144) (lf 11216124835161132335144)) (node (lf 1728595) (lf 7822320299542938452008) (lf 1728595) (lf 1728595)) (node (lf 9298226494919463764140) (lf 7969669054559328321544) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 1140973577) (lf 13087522846) (lf 1140973577) (lf 1140973577)) (node (lf 35737953558569) (lf 131951999451166) (lf 35737953558569) (lf 35737953558569)) (node (lf 9076798001593970114710) (lf 9371909855430677545006) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 139104664330421) (lf 1153029269094957112) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 12819095703) (lf 918841537642201128) (lf 12819095703) (lf 12819095703)) (node (lf 17248559289) (lf 112163071557696) (lf 17248559289) (lf 17248559289)) (node (lf 14967038111) (lf 9298239994716249522262) (lf 14967038111) (lf 14967038111)) (lf 2089087))) (node (node (node (lf 1204359) (lf 3375425) (lf 1204359) (lf 1204359)) (node (lf 11745452171) (lf 1144031961552699459) (lf 11745452171) (lf 11745452171)) (node (lf 12249124496039062568972) (lf 7822338308443889827870) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 108807751488355205487820872) (lf 891820483057057819) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 9597722763) (lf 3211639) (lf 9597722763) (lf 9597722763)) (node (lf 33538930286629) (lf 810727105817378832) (lf 33538930286629) (lf 33538930286629)) (node (lf 102762089264516544363790356) (lf 963862687287787560) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 140203907735727) (lf 8781541966586139164680) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 12013707411) (lf 13423370312) (lf 12013707411) (lf 12013707411)) (node (lf 105565532881064) (lf 138549740404776) (lf 105565532881064) (lf 105565532881064)) (node (lf 123709622509769) (lf 9371846808334429126708) (lf 123709622509769) (lf 123709622509769)) (node (lf 69826975031351) (lf 1153040265016705092) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 417827) (lf 1135014320024813612) (lf 417827) (lf 417827)) (node (lf 97926681115941660810297348) (lf 116561923440716) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 843877) (lf 1130537656016338952) (lf 843877) (lf 843877)) (lf 141304358904033))) (node (node (node (lf 9463472261) (lf 3244363) (lf 9463472261) (lf 9463472261)) (node (lf 129753983303844) (lf 105562780467216) (lf 129753983303844) (lf 129753983303844)) (node (lf 1958091) (lf 9372080983420424912926) (lf 1958091) (lf 1958091)) (node (lf 1080992018976014504) (lf 1130534361642156102) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 11611021453) (lf 3506557) (lf 11611021453) (lf 11611021453)) (node (lf 134702591025301) (lf 9298023783451228373008) (lf 134702591025301) (lf 134702591025301)) (node (lf 9003002018649834406036) (lf 7896026213243641315372) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 141303419363565) (lf 8707691942095406694412) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 954862087049461892) (lf 16912449603) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 4362575925) (lf 100067235512366) (lf 4362575925) (lf 4362575925)) (node (lf 2056415) (lf 9298113881832055013440) (lf 2056415) (lf 2056415)) (node (lf 66528440393833) (lf 1153056759033544792) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 125905692565637) (lf 963869282075697204) (lf 125905692565637) (lf 125905692565637)) (node (lf 14430052551) (lf 138552827412566) (lf 14430052551) (lf 14430052551)) (node (lf 1925315) (lf 1130511268139532302) (lf 1925315) (lf 1925315)) (lf 3416479))) (node (node (node (lf 4764852231) (lf 3391835) (lf 4764852231) (lf 4764852231)) (node (lf 4362461225) (lf 7379409277394614468624) (lf 4362461225) (lf 4362461225)) (node (lf 1679505) (lf 9297942731852075089960) (lf 1679505) (lf 1679505)) (node (lf 132507057873069) (lf 1130537662727225452) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 9731956875) (lf 864770297789153296) (lf 9731956875) (lf 9731956875)) (node (lf 11437512784544503578646) (lf 1080943083460100112) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 122610110881991) (lf 7379562416274619760686) (lf 122610110881991) (lf 122610110881991)) (node (lf 16309182643) (lf 1153040261795479572) (lf 16309182643) (lf 16309182643))) (node (node (lf 963870386419851410) (lf 918821190502998046) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 8523341855) (lf 123157382692916) (lf 8523341855) (lf 8523341855)) (node (lf 16980353237) (lf 9372026963314640552008) (lf 16980353237) (lf 16980353237)) (lf 2072827)) (node (node (lf 126456052433064) (lf 918844288233209928) (lf 126456052433064) (lf 126456052433064)) (node (lf 57730333745161) (lf 7379454321087469649950) (lf 57730333745161) (lf 57730333745161)) (node (lf 16443580645) (lf 1130538756333289492) (lf 16443580645) (lf 16443580645)) (lf 3162391)))) (node (node (node (node (lf 286727) (lf 3195187) (lf 286727) (lf 286727)) (node (lf 15637749897) (lf 1080980471888609364) (lf 15637749897) (lf 15637749897)) (node (lf 1663051) (lf 9371756724247253647390) (lf 1663051) (lf 1663051)) (node (lf 1908967) (lf 140754334023716) (lf 1908967) (lf 1908967))) (node (node (lf 110512261111943) (lf 3195245) (lf 110512261111943) (lf 110512261111943)) (node (lf 3691421747) (lf 9371720687753653223440) (lf 3691421747) (lf 3691421747)) (node (lf 14295916691) (lf 9298059825442386935848) (lf 14295916691) (lf 14295916691)) (node (lf 69826572574767) (lf 1153011673687425032) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 9731956877) (lf 13087637548) (lf 9731956877) (lf 9731956877)) (node (lf 66524816023605) (lf 94569274638376) (lf 66524816023605) (lf 66524816023605)) (node (lf 66526426882133) (lf 1144009971320422446) (lf 66526426882133) (lf 66526426882133)) (node (lf 1135041812513849524) (lf 1153040264211398712) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 999903581552427150) (lf 107213658980392) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 581699) (lf 131954281152576) (lf 581699) (lf 581699)) (node (lf 1843297) (lf 1130480481410842632) (lf 1843297) (lf 1843297)) (lf 141304358953199))) (node (node (node (lf 1597587) (lf 3547567) (lf 1597587) (lf 1597587)) (node (lf 1417261) (lf 131954482544752) (lf 1417261) (lf 1417261)) (node (lf 13758980237) (lf 8855392005370522796062) (lf 13758980237) (lf 13758980237)) (node (lf 108807751488355205487591464) (lf 1130522266879852612) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 909820592747806859) (lf 3342711) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 64324987297813) (lf 7379517363785671557136) (lf 64324987297813) (lf 64324987297813)) (node (lf 119311307530389) (lf 9371954888128416448552) (lf 119311307530389) (lf 119311307530389)) (node (lf 16040943791) (lf 8781623031379431981064) (lf 16040943791) (lf 16040943791))) (node (node (lf 14161436819) (lf 14227767363) (lf 14161436819) (lf 14161436819)) (node (lf 1007677) (lf 100067101294636) (lf 1007677) (lf 1007677)) (node (lf 123159866671304) (lf 9298023804341949300790) (lf 123159866671304) (lf 123159866671304)) (node (lf 140204310421687) (lf 1153040265150922822) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 88255274414894044227608610) (lf 954870335063883822) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 125907571875973) (lf 13691191372) (lf 125907571875973) (lf 125907571875973)) (node (lf 942183) (lf 1130485979237498892) (lf 942183) (lf 942183)) (lf 1157564759124345056))) (node (node (node (lf 10000375941) (lf 3490125) (lf 10000375941) (lf 10000375941)) (node (lf 1433647) (lf 117657408552976) (lf 1433647) (lf 1433647)) (node (lf 1630351) (lf 7084324435803647606824) (lf 1630351) (lf 1630351)) (node (lf 15906726059) (lf 1130531064315183192) (lf 15906726059) (lf 15906726059))) (node (node (lf 13758472325) (lf 3408255) (lf 13758472325) (lf 13758472325)) (node (lf 1098979476296319124) (lf 900799098364952592) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 1761367) (lf 8855401020266358947884) (lf 1761367) (lf 1761367)) (node (lf 141303419347177) (lf 8560262104693537964044) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 10256632915856606773254) (lf 878294296917508126) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 8389107765) (lf 116559910174766) (lf 8389107765) (lf 8389107765)) (node (lf 1126021967398977738) (lf 9298239982621621616704) (lf 1126021967398977738) (lf 1126021967398977738)) (node (lf 66528440295481) (lf 9076897092324469669996) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 1026919682631049348) (lf 1144021519816441908) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 15503777927) (lf 138553498501216) (lf 15503777927) (lf 15503777927)) (node (lf 7315726437) (lf 1130533258372415502) (lf 7315726437) (lf 7315726437)) (lf 3178761))) (node (node (node (lf 1122439) (lf 3408225) (lf 1122439) (lf 1122439)) (node (lf 7583834159) (lf 711647914015047696) (lf 7583834159) (lf 7583834159)) (node (lf 1974497) (lf 7822230227550390878248) (lf 1974497) (lf 1974497)) (node (lf 139104396091621) (lf 140754334613612) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 11745239183) (lf 954842291477438480) (lf 11745239183) (lf 11745239183)) (node (lf 16577405111) (lf 9372080975723843518480) (lf 16577405111) (lf 16577405111)) (node (lf 135804250415255) (lf 9298023799943902789678) (lf 135804250415255) (lf 135804250415255)) (node (lf 68727329415253) (lf 7305739397988488773654) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 253979) (lf 963857187447791646) (lf 253979) (lf 253979)) (node (lf 17114341567) (lf 139650057355316) (lf 17114341567) (lf 17114341567)) (node (lf 2072797) (lf 954875279242330188) (lf 2072797) (lf 2072797)) (lf 2072701)) (node (node (lf 1384489) (lf 1080973874818842696) (lf 1384489) (lf 1384489)) (node (lf 14564270279) (lf 756691606870229022) (lf 14564270279) (lf 14564270279)) (node (lf 15906676933) (lf 1130511268676403222) (lf 15906676933) (lf 15906676933)) (lf 3326231)))) (node (node (node (node (lf 286739) (lf 3424567) (lf 286739) (lf 286739)) (node (lf 128105521160329) (lf 1135023667417153620) (lf 128105521160329) (lf 128105521160329)) (node (lf 15772262603) (lf 8264961087021922041886) (lf 15772262603) (lf 15772262603)) (node (lf 16577781959) (lf 1130522266074546232) (lf 16577781959) (lf 16577781959))) (node (node (lf 7379454313395251101828) (lf 3211631) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 16308936883) (lf 7379481334988652527632) (lf 16308936883) (lf 16308936883)) (node (lf 8929188018558074372242) (lf 918826691014000680) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 13503584177088541540398) (lf 1153022668803866632) (lf 13503584177088541540398) (lf 13503584177088541540398))) (node (node (lf 1187983) (lf 12080021539) (lf 1187983) (lf 1187983)) (node (lf 11511308765289750364200) (lf 105564391079976) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 53332287332425) (lf 819754096281436212) (lf 53332287332425) (lf 53332287332425)) (node (lf 2023543) (lf 9076897063737167347768) (lf 2023543) (lf 2023543))) (node (node (lf 12953313425) (lf 918841537910636588) (lf 12953313425) (lf 12953313425)) (node (lf 1630403) (lf 112163608428616) (lf 1630403) (lf 1630403)) (node (lf 193520556818524) (lf 1130493675550572552) (lf 193520556818524) (lf 193520556818524)) (lf 9445881521099734106334))) (node (node (node (lf 1409359877) (lf 3260741) (lf 1409359877) (lf 1409359877)) (node (lf 7315234829) (lf 1144052852273938499) (lf 7315234829) (lf 7315234829)) (node (lf 15906480325) (lf 9298122870339612098590) (lf 15906480325) (lf 15906480325)) (node (lf 132506789388457) (lf 1130537660042870852) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 9887797121270329483274) (lf 3539321) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 101716973740197) (lf 9297978747454954586128) (lf 101716973740197) (lf 101716973740197)) (node (lf 121510599237781) (lf 7084333445201925619756) (lf 121510599237781) (lf 121510599237781)) (node (lf 17114718383) (lf 1153049057083326472) (lf 17114718383) (lf 17114718383))) (node (node (lf 10182981059645083369476) (lf 15033172035) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 94905178124558540946620442) (lf 116559775957036) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 778315) (lf 900819989085880374) (lf 778315) (lf 778315)) (node (lf 140204310192311) (lf 9003056061838852423768) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 99517413531813) (lf 107214061633582) (lf 99517413531813) (lf 99517413531813)) (node (lf 8412634141899923931268) (lf 123159530176596) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1892581) (lf 1130512367516958732) (lf 1892581) (lf 1892581)) (lf 1157563658807279808))) (node (node (node (lf 13221666949) (lf 3359063) (lf 13221666949) (lf 13221666949)) (node (lf 11745452175) (lf 138548129792016) (lf 11745452175) (lf 11745452175)) (node (lf 16040681671) (lf 774711502937882664) (lf 16040681671) (lf 16040681671)) (node (lf 68726792478765) (lf 1130538760896692312) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 1171471) (lf 131954482479139) (lf 1171471) (lf 1171471)) (node (lf 31339772796951) (lf 918813496874467344) (lf 31339772796951) (lf 31339772796951)) (node (lf 65426781003799) (lf 1080958476622889004) (lf 65426781003799) (lf 65426781003799)) (node (lf 1153054011731837160) (lf 9076861010750892507148) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 118208171532435) (lf 878297595452440606) (lf 118208171532435) (lf 118208171532435)) (node (lf 4362592303) (lf 11677925422) (lf 4362592303) (lf 4362592303)) (node (lf 8389402717) (lf 7896161336625625464904) (lf 8389402717) (lf 8389402717)) (lf 66528305946681)) (node (node (lf 12282306695) (lf 900827140743299136) (lf 12282306695) (lf 12282306695)) (node (lf 57729259987013) (lf 139654083887216) (lf 57729259987013) (lf 57729259987013)) (node (lf 7852630117) (lf 1130493676355878932) (lf 7852630117) (lf 7852630117)) (lf 3326217))) (node (node (node (lf 13355835527) (lf 3514795) (lf 13355835527) (lf 13355835527)) (node (lf 7583670313) (lf 6715371526736136437776) (lf 7583670313) (lf 7583670313)) (node (lf 16174915785) (lf 9371756729744811786280) (lf 16174915785) (lf 16174915785)) (node (lf 132507057627309) (lf 1130538762775740532) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 96217938911367) (lf 1080943082922860560) (lf 96217938911367) (lf 96217938911367)) (node (lf 135801968418967) (lf 98966650126366) (lf 135801968418967) (lf 135801968418967)) (node (lf 135804653068487) (lf 900815591039369262) (lf 135804653068487) (lf 135804653068487)) (node (lf 68727329300533) (lf 1153056754604359702) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 14765162636) (lf 86869472206878) (lf 14765162636) (lf 14765162636)) (node (lf 12819226783) (lf 116560447045686) (lf 12819226783) (lf 12819226783)) (node (lf 6510338079) (lf 9371909871923351961676) (lf 6510338079) (lf 6510338079)) (lf 14020088513050138345532)) (node (node (lf 31338833158153) (lf 954875276826345539) (lf 31338833158153) (lf 31338833158153)) (node (lf 119310502125705) (lf 7084324430306089467934) (lf 119310502125705) (lf 119310502125705)) (node (lf 15369543845) (lf 1130537656955863062) (lf 15369543845) (lf 15369543845)) (lf 3490079)))) (node (node (node (node (lf 1138821) (lf 3359035) (lf 1138821) (lf 1138821)) (node (lf 90068884478223274941366282) (lf 1080981571400237142) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1679437) (lf 7527136360068471586846) (lf 1679437) (lf 1679437)) (node (lf 66528037642313) (lf 1130537659237564472) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 1138699) (lf 3195253) (lf 1138699) (lf 1138699)) (node (lf 1089971177462849682) (lf 9371729694952907980816) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 64327403610133) (lf 954855488033030184) (lf 64327403610133) (lf 64327403610133)) (node (lf 140203907735783) (lf 1153029265873731592) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1187977) (lf 12214362166) (lf 1187977) (lf 1187977)) (node (lf 106115288703145) (lf 117659019165736) (lf 106115288703145) (lf 106115288703145)) (node (lf 103972048137830297584173128) (lf 9371810779537410097204) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (node (lf 69826975260759) (lf 8560181070686570725444) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 1843393) (lf 963877534184423468) (lf 1843393) (lf 1843393)) (node (lf 46734412161093) (lf 131954818023496) (lf 46734412161093) (lf 46734412161093)) (node (lf 17248821465) (lf 1130522262853320712) (lf 17248821465) (lf 17248821465)) (lf 9408965512754617893054))) (node (node (node (lf 4630618117) (lf 3211591) (lf 4630618117) (lf 4630618117)) (node (lf 130303739125925) (lf 94567664025616) (lf 130303739125925) (lf 130303739125925)) (node (lf 121509793800333) (lf 1080950780041494558) (lf 121509793800333) (lf 121509793800333)) (node (lf 1080992019110461608) (lf 140754334285892) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 13758472331) (lf 3391869) (lf 13758472331) (lf 13758472331)) (node (lf 134702322573477) (lf 7822284257551779889168) (lf 134702322573477) (lf 134702322573477)) (node (lf 121510330671253) (lf 9371729710346070769708) (lf 121510330671253) (lf 121510330671253)) (node (lf 7584211053) (lf 7969633027961332547596) (lf 7584211053) (lf 7584211053))) (node (node (lf 12147925125) (lf 16107724912) (lf 12147925125) (lf 12147925125)) (node (lf 1466539) (lf 11543707692) (lf 1466539) (lf 1466539)) (node (lf 1810635) (lf 7822338327135587500096) (lf 1810635) (lf 1810635)) (node (lf 1144050111280234678) (lf 1153051261475323992) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 125906229469349) (lf 878307492533633076) (lf 125906229469349) (lf 125906229469349)) (node (lf 12027736550504451858498) (lf 139652204838996) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 1925351) (lf 1130537656284774412) (lf 1925351) (lf 1925351)) (lf 3285391))) (node (node (node (lf 1006706695) (lf 3211609) (lf 1006706695) (lf 1006706695)) (node (lf 3154485289) (lf 6420178585559972954128) (lf 3154485289) (lf 3154485289)) (node (lf 1071978770662473870) (lf 7379481348182792060968) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 68726792429613) (lf 1130537662458789992) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 9961448974183116652550) (lf 878288798419763216) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 11437512784544570728498) (lf 954842293893496848) (lf 11437512784544570728498) (lf 11437512784544570728498)) (node (lf 103367511432038939215151126) (lf 7379517380278345973806) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16443662547) (lf 8707836058382994440206) (lf 16443662547) (lf 16443662547))) (node (node (lf 118209782210711) (lf 878301993499017246) (lf 118209782210711) (lf 118209782210711)) (node (lf 4228309023) (lf 105565196386356) (lf 4228309023) (lf 4228309023)) (node (lf 15101305045) (lf 8855401035659521736776) (lf 15101305045) (lf 15101305045)) (lf 13872496543862660726840)) (node (node (lf 15503646895) (lf 1008913531800387648) (lf 15503646895) (lf 15503646895)) (node (lf 57729259986953) (lf 6346436652957855711262) (lf 57729259986953) (lf 57729259986953)) (node (lf 7852564517) (lf 1130522263658627092) (lf 7852564517) (lf 7852564517)) (lf 3211535))) (node (node (node (lf 1122313) (lf 3228003) (lf 1122313) (lf 1122313)) (node (lf 4362412049) (lf 756683910288834576) (lf 4362412049) (lf 4362412049)) (node (lf 15101141137) (lf 819747499211669544) (lf 15101141137) (lf 15101141137)) (node (lf 139104127393965) (lf 1152998479547695112) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 6420178585566483398790) (lf 1134986279256612880) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 9076653869361651925142) (lf 112160789856286) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8191327264458147414166) (lf 9298113871936450363438) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 139104664576181) (lf 1153049058962374692) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 10551960982613777399830) (lf 1144021518340046878) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 4362592313) (lf 12214796342) (lf 4362592313) (lf 4362592313)) (node (lf 1843423) (lf 1080980466855444564) (lf 1843423) (lf 1843423)) (lf 1153060609606975724)) (node (node (lf 7046897705) (lf 112158239719491) (lf 7046897705) (lf 7046897705)) (node (lf 13490495625) (lf 7379481342685233922078) (lf 13490495625) (lf 13490495625)) (node (lf 7986815079) (lf 1130511269615927332) (lf 7986815079) (lf 7986815079)) (lf 3227941))))) (node (node (node (node (node (lf 155653) (lf 3391789) (lf 155653) (lf 155653)) (node (lf 15637749925) (lf 1008922871206674499) (lf 15637749925) (lf 15637749925)) (node (lf 15638012041) (lf 7822230222052832739358) (lf 15638012041) (lf 15638012041)) (node (lf 16040927463) (lf 1130534359360454692) (lf 16040927463) (lf 16040927463))) (node (node (lf 9740205152082650513412) (lf 3260777) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 11216124825265393434640) (lf 7822194185559232315408) (lf 11216124825265393434640) (lf 11216124825265393434640)) (node (lf 5839167571) (lf 7896107275837910876200) (lf 5839167571) (lf 5839167571)) (node (lf 1957999) (lf 6789140484234552836104) (lf 1957999) (lf 1957999))) (node (node (lf 1140957193) (lf 11274838056) (lf 1140957193) (lf 1140957193)) (node (lf 66524816023607) (lf 10604183582) (lf 66524816023607) (lf 66524816023607)) (node (lf 1777753) (lf 8855446057362144362542) (lf 1777753) (lf 1777753)) (node (lf 134705544077493) (lf 8560262128882793775160) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 14966579351) (lf 1008913530189774888) (lf 14966579351) (lf 14966579351)) (node (lf 140750441922744) (lf 116561118134336) (lf 140750441922744) (lf 140750441922744)) (node (lf 2089183) (lf 9372026971011221946454) (lf 2089183) (lf 2089183)) (lf 14093884496544902529118))) (node (node (node (lf 1597575) (lf 3408193) (lf 1597575) (lf 1597575)) (node (lf 15772016811) (lf 1080987068958376032) (lf 15772016811) (lf 15772016811)) (node (lf 12249124504285601153036) (lf 7896125284738862252062) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 108807751488355205487820840) (lf 1130512371275055172) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 11476770955) (lf 3252619) (lf 11476770955) (lf 11476770955)) (node (lf 31339638464533) (lf 9297969740255699828752) (lf 31339638464533) (lf 31339638464533)) (node (lf 102762974726248130400632852) (lf 8855446054063609479208) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16175194287) (lf 1153030365385375752) (lf 16175194287) (lf 16175194287))) (node (node (lf 14161191059) (lf 13690830883) (lf 14161191059) (lf 14161191059)) (node (lf 516157) (lf 139649252048936) (lf 516157) (lf 516157)) (node (lf 1008925627905638600) (lf 954862085102796852) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 113039213253971786519593014) (lf 9076861041537218084932) (lf 113039213253971786519593014) (lf 113039213253971786519593014))) (node (node (lf 1351717) (lf 1144021519279570988) (lf 1351717) (lf 1351717)) (node (lf 97926681115943859833552900) (lf 117661435084876) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 876645) (lf 1130538755527983112) (lf 876645) (lf 876645)) (lf 141304358904001))) (node (node (node (lf 10000343173) (lf 3375437) (lf 10000343173) (lf 10000343173)) (node (lf 129753983303820) (lf 109960827043856) (lf 129753983303820) (lf 129753983303820)) (node (lf 1663119) (lf 6420241649148895789096) (lf 1663119) (lf 1663119)) (node (lf 7449976939) (lf 1130537660177088582) (lf 7449976939) (lf 7449976939))) (node (node (lf 13758505101) (lf 3539325) (lf 13758505101) (lf 13758505101)) (node (lf 134702322458773) (lf 9371810759746200797200) (lf 134702322458773) (lf 134702322458773)) (node (lf 9002984002601856041108) (lf 7527172396562072010796) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16175194349) (lf 1153022669072302092) (lf 16175194349) (lf 16175194349))) (node (node (lf 1237015) (lf 16913031292) (lf 1237015) (lf 1237015)) (node (lf 4362575917) (lf 105564793733166) (lf 4362575917) (lf 4362575917)) (node (lf 1728715) (lf 9371909865326282195008) (lf 1728715) (lf 1728715)) (node (lf 66528440393817) (lf 9076861061328427384936) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 810742502202318980) (lf 963877534721294388) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 118210990497927) (lf 139652339056726) (lf 118210990497927) (lf 118210990497927)) (node (lf 1990851) (lf 1130512367651176462) (lf 1990851) (lf 1990851)) (lf 3449251))) (node (node (node (lf 4764917767) (lf 3440987) (lf 4764917767) (lf 4764917767)) (node (lf 3154452497) (lf 7526983229984559317008) (lf 3154452497) (lf 3154452497)) (node (lf 1843401) (lf 9371729708147047514152) (lf 1843401) (lf 1843401)) (node (lf 139104127639757) (lf 1108015258624950299) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 96216999387271) (lf 900827137522073616) (lf 96216999387271) (lf 96216999387271)) (node (lf 12416639155) (lf 9298239956233342550032) (lf 12416639155) (lf 12416639155)) (node (lf 122610110881943) (lf 7822284274044454305838) (lf 122610110881943) (lf 122610110881943)) (node (lf 9224480056519836713138) (lf 9076861015148939018260) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 963870385950048390) (lf 918841536971112478) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 12953575607) (lf 131953475846196) (lf 12953575607) (lf 12953575607)) (node (lf 1810645) (lf 1135017065582624840) (lf 1810645) (lf 1810645)) (lf 2089211)) (node (node (lf 126455515512966) (lf 954873085252239432) (lf 126455515512966) (lf 126455515512966)) (node (lf 13490512069) (lf 7527028273677414498334) (lf 13490512069) (lf 13490512069)) (node (lf 15638241477) (lf 140754333892628) (lf 15638241477) (lf 15638241477)) (lf 3211543)))) (node (node (node (node (lf 548871) (lf 3391797) (lf 548871) (lf 548871)) (node (lf 101716168319113) (lf 116556286296131) (lf 101716168319113) (lf 101716168319113)) (node (lf 5167996939) (lf 7379517371482252951582) (lf 5167996939) (lf 5167996939)) (node (lf 16577847527) (lf 1130511270958104632) (lf 16577847527) (lf 16577847527))) (node (node (lf 110512261111941) (lf 3244397) (lf 110512261111941) (lf 110512261111941)) (node (lf 92487031301390908245950482) (lf 6641611572038928285712) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 16309215443) (lf 9371846801737359360040) (lf 16309215443) (lf 16309215443)) (node (lf 110621361578709332567834670) (lf 7969822176946659196936) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 9731956877) (lf 11677319203) (lf 9731956877) (lf 9731956877)) (node (lf 66524279119913) (lf 95668786282536) (lf 66524279119913) (lf 66524279119913)) (node (lf 53332287348809) (lf 9372080992216517935150) (lf 53332287348809) (lf 53332287348809)) (node (lf 1103514964915290292) (lf 9076843020541638803512) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 1302673) (lf 1135014319756378152) (lf 1302673) (lf 1302673)) (node (lf 614467) (lf 12885884992) (lf 614467) (lf 614467)) (node (lf 1585320401457348696) (lf 1130481580922486792) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 141304358953183))) (node (node (node (lf 873778601320824964) (lf 3178821) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 24741897609229) (lf 1135039060579942512) (lf 24741897609229) (lf 24741897609229)) (node (lf 112713566560397) (lf 9371900839435329765406) (lf 112713566560397) (lf 112713566560397)) (node (lf 108807751488355205353373736) (lf 1130531062973005892) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 1155085) (lf 3424633) (lf 1155085) (lf 1155085)) (node (lf 93089501971846011145191444) (lf 7822239221555506102288) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 117112149942421) (lf 1080956277599633448) (lf 117112149942421) (lf 117112149942421)) (node (lf 17114718439) (lf 9002983960264349253640) (lf 17114718439) (lf 17114718439))) (node (node (lf 945853788350218387) (lf 14228676692) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 516147) (lf 105564659515436) (lf 516147) (lf 516147)) (node (lf 778333) (lf 9371810780636921724982) (lf 778333) (lf 778333)) (node (lf 135805995245751) (lf 9076861042636729712710) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 88255274378863047984037892) (lf 963865983540813870) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 125908377247941) (lf 138552156323916) (lf 125908377247941) (lf 125908377247941)) (node (lf 843843) (lf 1130493675819008012) (lf 843843) (lf 843843)) (lf 1157564759124213952))) (node (node (node (lf 11074117765) (lf 3539277) (lf 11074117765) (lf 11074117765)) (node (lf 3154468879) (lf 123154966773776) (lf 3154468879) (lf 3154468879)) (node (lf 1958111) (lf 7822194198753371848744) (lf 1958111) (lf 1958111)) (node (lf 16040943787) (lf 1130533263338471512) (lf 16040943787) (lf 16040943787))) (node (node (lf 112711552835717) (lf 3441023) (lf 112711552835717) (lf 112711552835717)) (node (lf 1098977826827436180) (lf 9298059812248247402512) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 65426915254343) (lf 963864886311043116) (lf 65426915254343) (lf 65426915254343)) (node (lf 16175177961) (lf 8707836057283482812428) (lf 16175177961) (lf 16175177961))) (node (node (lf 10256777044238822162438) (lf 774706001822973982) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 8389107757) (lf 117659421818926) (lf 8389107757) (lf 8389107757)) (node (lf 1810525) (lf 1135012667536113728) (lf 1810525) (lf 1810525)) (node (lf 66528440164409) (lf 1153056760375722092) (lf 66528440164409) (lf 66528440164409))) (node (node (lf 12282355881) (lf 878307492667850806) (lf 12282355881) (lf 12282355881)) (node (lf 8486466154191170060422) (lf 139653010145376) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7852597349) (lf 1130537656418992142) (lf 7852597349) (lf 7852597349)) (lf 3211529))) (node (node (node (lf 13355786375) (lf 3440993) (lf 13355786375) (lf 13355786375)) (node (lf 7583686673) (lf 9297870661063897497616) (lf 7583686673) (lf 7583686673)) (node (lf 1843345) (lf 8264952085320225423400) (lf 1843345) (lf 1843345)) (node (lf 132507057823917) (lf 1130537662861443182) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 96217938911371) (lf 954870333050617872) (lf 96217938911371) (lf 96217938911371)) (node (lf 135802102669463) (lf 92369580261406) (lf 135802102669463) (lf 135802102669463)) (node (lf 135804116164807) (lf 9371810776238875213870) (lf 135804116164807) (lf 135804116164807)) (node (lf 68727597867093) (lf 1153030366324899862) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1220749) (lf 1008913529518686238) (lf 1220749) (lf 1220749)) (node (lf 12819292335) (lf 105565330604086) (lf 12819292335) (lf 12819292335)) (node (lf 1826911) (lf 9298113888429124780108) (lf 1826911) (lf 1826911)) (lf 14020088513050675347548)) (node (node (lf 3825541157) (lf 109964249989192) (lf 3825541157) (lf 3825541157)) (node (lf 15638012103) (lf 9297915704756752678942) (lf 15638012103) (lf 15638012103)) (node (lf 15906676901) (lf 1130522263792844822) (lf 15906676901) (lf 15906676901)) (lf 3359007)))) (node (node (node (node (lf 548883) (lf 3522871) (lf 548883) (lf 548883)) (node (lf 1044936279962452104) (lf 1144030866671910996) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 13758980235) (lf 8855256897381701435422) (lf 13758980235) (lf 13758980235)) (node (lf 2023655) (lf 1130531062167699512) (lf 2023655) (lf 2023655))) (node (node (lf 900812293645844612) (lf 3244399) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 12282388627) (lf 8855220860888101011472) (lf 12282388627) (lf 12282388627)) (node (lf 1744981) (lf 9298077839840896450600) (lf 1744981) (lf 1744981)) (node (lf 140203907735787) (lf 7305793433487435923464) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 9731940489) (lf 12080144436) (lf 9731940489) (lf 9731940489)) (node (lf 106115288719541) (lf 109962437656616) (lf 106115288719541) (lf 106115288719541)) (node (lf 66526963769429) (lf 7822284277342989189172) (lf 66526963769429) (lf 66526963769429)) (node (lf 69827109511255) (lf 1153055657374416952) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 15100797073) (lf 954857684640227372) (lf 15100797073) (lf 15100797073)) (node (lf 1663171) (lf 116561655005256) (lf 1663171) (lf 1663171)) (node (lf 193520556818520) (lf 1130504670667014152) (lf 193520556818520) (lf 193520556818520)) (lf 9445881521099734106302))) (node (node (node (lf 2483101701) (lf 3293509) (lf 2483101701) (lf 2483101701)) (node (lf 59926403915789) (lf 1144052856904466556) (lf 59926403915789) (lf 59926403915789)) (node (lf 13758931085) (lf 9371909846634584522782) (lf 13758931085) (lf 13758931085)) (node (lf 128108474212521) (lf 1130538759554515012) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 9731940491) (lf 3187075) (lf 9731940491) (lf 9731940491)) (node (lf 101716973740181) (lf 9371765723749927010320) (lf 101716973740181) (lf 101716973740181)) (node (lf 134704738771141) (lf 7379481350381815316524) (lf 134704738771141) (lf 134704738771141)) (node (lf 9372026984762366017710) (lf 9076861008551869251592) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 12147925139) (lf 15033983072) (lf 12147925139) (lf 12147925139)) (node (lf 1564851) (lf 117659287601196) (lf 1564851) (lf 1564851)) (node (lf 104576584825608356753915930) (lf 7822338321638029361206) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 135805189939383) (lf 1153049062452035672) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 95119098552453) (lf 1135014320159031342) (lf 95119098552453) (lf 95119098552453)) (node (lf 8412670170696942895236) (lf 131955623329876) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1925349) (lf 1130522263121756172) (lf 1925349) (lf 1925349)) (lf 3187075))) (node (node (node (lf 13221798021) (lf 3424599) (lf 13221798021) (lf 13221798021)) (node (lf 16040452267) (lf 139647641436176) (lf 16040452267) (lf 16040452267)) (node (lf 13624729743) (lf 9371720700947792756776) (lf 13624729743) (lf 13624729743)) (node (lf 68727060930637) (lf 140754334449752) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 25840603766799) (lf 9664225296) (lf 25840603766799) (lf 25840603766799)) (node (lf 65424767508503) (lf 9298077826646756917264) (lf 65424767508503) (lf 65424767508503)) (node (lf 65426780905495) (lf 7084360467899201519662) (lf 65426780905495) (lf 65426780905495)) (node (lf 7986913395) (lf 7969669057857863204878) (lf 7986913395) (lf 7986913395))) (node (node (lf 118209782145171) (lf 810734798842003486) (lf 118209782145171) (lf 118209782145171)) (node (lf 4362592287) (lf 138550143057966) (lf 4362592287) (lf 4362592287)) (node (lf 6241820749) (lf 8855392028460266979400) (lf 6241820749) (lf 6241820749)) (lf 66527500640313)) (node (node (lf 15503646889) (lf 918841539252813888) (lf 15503646889) (lf 15503646889)) (node (lf 40136939708425) (lf 16912449656) (lf 40136939708425) (lf 40136939708425)) (node (lf 7315693637) (lf 1130504671472320532) (lf 7315693637) (lf 7315693637)) (lf 3178765))) (node (node (node (lf 1237127) (lf 3539297) (lf 1237127) (lf 1237127)) (node (lf 4362444817) (lf 7084306408210998558736) (lf 4362444817) (lf 4362444817)) (node (lf 13758963857) (lf 7379517376979811090472) (lf 13758963857) (lf 13758963857)) (node (lf 139104127590605) (lf 140754334679156) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 10671480967) (lf 1080971122617221136) (lf 10671480967) (lf 10671480967)) (node (lf 12819292311) (lf 100066161770526) (lf 12819292311) (lf 12819292311)) (node (lf 122609976533143) (lf 9371846805035894243374) (lf 122609976533143) (lf 122609976533143)) (node (lf 68727329169461) (lf 8560118002699601379364) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1302559) (lf 107212987891742) (lf 1302559) (lf 1302559)) (node (lf 17114325167) (lf 117659958689846) (lf 17114325167) (lf 17114325167)) (node (lf 8523604055) (lf 963886876543598676) (lf 8523604055) (lf 8523604055)) (lf 114852565098911132447113276)) (node (node (lf 57728185999397) (lf 954875284275494988) (lf 57728185999397) (lf 57728185999397)) (node (lf 128106595147913) (lf 7895981169550786134046) (lf 128106595147913) (lf 128106595147913)) (node (lf 9003074085041038983332) (lf 1130538756467507222) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3522847)))) (node (node (node (node (lf 1204357) (lf 3391803) (lf 1204357) (lf 1204357)) (node (lf 11745468587) (lf 117655797940291) (lf 11745468587) (lf 11745468587)) (node (lf 59928551710789) (lf 864777997927317534) (lf 59928551710789) (lf 59928551710789)) (node (lf 66528037642281) (lf 1130538758749208632) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 1006739467) (lf 3277173) (lf 1006739467) (lf 1006739467)) (node (lf 1482805) (lf 6715425569931664982032) (lf 1482805) (lf 1482805)) (node (lf 64327672045637) (lf 9371900844932887904296) (lf 64327672045637) (lf 64327672045637)) (node (lf 16175194343) (lf 7969885227341442498568) (lf 16175194343) (lf 16175194343))) (node (node (lf 1543675923) (lf 12885450816) (lf 1543675923) (lf 1543675923)) (node (lf 105565532897460) (lf 123156577386536) (lf 105565532897460) (lf 105565532897460)) (node (lf 12691900403601495457864) (lf 7822320306140008218676) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 69826975260727) (lf 1153030369411907652) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 123158188507280) (lf 1008913530458210348) (lf 123158188507280) (lf 123158188507280)) (node (lf 55530505150469) (lf 13422755912) (lf 55530505150469) (lf 55530505150469)) (node (lf 1843417) (lf 1130531058946473992) (lf 1843417) (lf 1843417)) (lf 141304359002353))) (node (node (node (lf 2483200005) (lf 3260743) (lf 2483200005) (lf 2483200005)) (node (lf 130303739125901) (lf 95667175669776) (lf 130303739125901) (lf 130303739125901)) (node (lf 130305886822541) (lf 9298239963929923944478) (lf 130305886822541) (lf 130305886822541)) (node (lf 8855486620552901755048) (lf 1130522267014070342) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 112711552835723) (lf 3416479) (lf 112711552835723) (lf 112711552835723)) (node (lf 134702322573461) (lf 7896071233846752313360) (lf 134702322573461) (lf 134702322573461)) (node (lf 134704470204565) (lf 7379508371979579588652) (lf 134704470204565) (lf 134704470204565)) (node (lf 7584211049) (lf 1152999579327774732) (lf 7584211049) (lf 7584211049))) (node (node (lf 14295408773) (lf 983075) (lf 14295408773) (lf 14295408773)) (node (lf 2056371) (lf 138550008840236) (lf 2056371) (lf 2056371)) (node (lf 2056413) (lf 918839885153534016) (lf 2056413) (lf 2056413)) (node (lf 1112522164304265398) (lf 1153052360986968152) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 125905424130181) (lf 900827139937992756) (lf 125905424130181) (lf 125905424130181)) (node (lf 12027664485213765386246) (lf 123159664394326) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 1990887) (lf 140754333827084) (lf 1990887) (lf 1990887)) (lf 3293443))) (node (node (node (lf 1543577607) (lf 3277145) (lf 1543577607) (lf 1543577607)) (node (lf 4362461229) (lf 6641539514444890226704) (lf 4362461229) (lf 4362461229)) (node (lf 1679561) (lf 7895990182247599030312) (lf 1679561) (lf 1679561)) (node (lf 68726792233005) (lf 1130538761970434152) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 9961448981879765196810) (lf 878294295977984016) (lf 9961448981879765196810) (lf 9961448981879765196810)) (node (lf 93696104730989123407855638) (lf 9298113855443775946768) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 119311441748167) (lf 7822239238048180518958) (lf 119311441748167) (lf 119311441748167)) (node (lf 16443662515) (lf 9076770939857856561166) (lf 16443662515) (lf 16443662515))) (node (node (lf 118209782145159) (lf 864777994370547742) (lf 118209782145159) (lf 118209782145159)) (node (lf 8523341879) (lf 109963242962996) (lf 8523341879) (lf 8523341879)) (node (lf 16980386013) (lf 963880279473832008) (lf 16980386013) (lf 16980386013)) (lf 13872496542763149099064)) (node (node (lf 15503581319) (lf 107215269593152) (lf 15503581319) (lf 15503581319)) (node (lf 57730333745221) (lf 6420223629252828135454) (lf 57730333745221) (lf 57730333745221)) (node (lf 6778560549) (lf 1130531059751780372) (lf 6778560549) (lf 6778560549)) (lf 3457297))) (node (node (node (lf 40134926016521) (lf 3457381) (lf 40134926016521) (lf 40134926016521)) (node (lf 7583834153) (lf 9371702673355143708688) (lf 7583834153) (lf 7583834153)) (node (lf 16174882961) (lf 7379562412976084877352) (lf 16174882961) (lf 16174882961)) (node (lf 9298240007368016167116) (lf 7305550239107557474312) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 1187857) (lf 1135014318145765392) (lf 1187857) (lf 1187857)) (node (lf 1515577) (lf 116558836432926) (lf 1515577) (lf 1515577)) (node (lf 9076798002144061571222) (lf 9371900848231422787630) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 134706483601589) (lf 9076861023945032040484) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 10551960982613777399822) (lf 878296496611885096) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1441187619047702584) (lf 138550679928886) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 17114603743) (lf 9298239993616737894484) (lf 17114603743) (lf 17114603743)) (lf 1153060609606975708)) (node (node (lf 7046766601) (lf 1135019264605519939) (lf 7046766601) (lf 7046766601)) (node (lf 128107668906181) (lf 7822203200455068467230) (lf 128107668906181) (lf 128107668906181)) (node (lf 7047274567) (lf 1130512369127571492) (lf 7047274567) (lf 7047274567)) (lf 3260709))))) (node (node (node (node (node (lf 90119) (lf 3457325) (lf 90119) (lf 90119)) (node (lf 12416524425) (lf 1008922877850550356) (lf 12416524425) (lf 12416524425)) (node (lf 128107668906121) (lf 8855247890182446678046) (lf 128107668906121) (lf 128107668906121)) (node (lf 16577798375) (lf 1130537657895387172) (lf 16577798375) (lf 16577798375))) (node (node (lf 9740205152083120300038) (lf 3309929) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 11216124835161132302352) (lf 8855211853688846254096) (lf 11216124835161132302352) (lf 11216124835161132302352)) (node (lf 14430150867) (lf 8265042157312772997160) (lf 14430150867) (lf 14430150867)) (node (lf 69826572574827) (lf 7969732104954111623176) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 1224988445433233416) (lf 13087604776) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 66524279136297) (lf 138549069316126) (lf 66524279136297) (lf 66524279136297)) (node (lf 53332287348821) (lf 1080959576134516782) (lf 53332287348821) (lf 53332287348821)) (node (lf 1135041812513980628) (lf 9002983986652628320312) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 12819095695) (lf 1080971124227833896) (lf 12819095695) (lf 12819095695)) (node (lf 1597507) (lf 117660629778496) (lf 1597507) (lf 1597507)) (node (lf 1826975) (lf 1135024762164019286) (lf 1826975) (lf 1826975)) (lf 14093884496544902398014))) (node (node (node (lf 1204363) (lf 3506497) (lf 1204363) (lf 1204363)) (node (lf 15771984011) (lf 1135030264486920288) (lf 15771984011) (lf 15771984011)) (node (lf 12249124504285601103884) (lf 918821193455861790) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 108807456308923179341512744) (lf 972885277557686299) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 13624254603) (lf 3277175) (lf 13624254603) (lf 13624254603)) (node (lf 64325255864357) (lf 9371756716550672252944) (lf 64325255864357) (lf 64325255864357)) (node (lf 119311307530437) (lf 1008898683561574440) (lf 119311307530437) (lf 119311307530437)) (node (lf 17114718443) (lf 8560262102494514708488) (lf 17114718443) (lf 17114718443))) (node (node (lf 12013723795) (lf 13690830915) (lf 12013723795) (lf 12013723795)) (node (lf 499763) (lf 95669054717996) (lf 499763) (lf 499763)) (node (lf 123159866687700) (lf 963869284357554228) (lf 123159866687700) (lf 123159866687700)) (node (lf 113038991888536552793096246) (lf 1153051260133146692) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 55528894275589) (lf 900827139535339566) (lf 55528894275589) (lf 55528894275589)) (node (lf 117111747322053) (lf 123158993305676) (lf 117111747322053) (lf 117111747322053)) (node (lf 942181) (lf 140754333794312) (lf 942181) (lf 942181)) (lf 141304224686273))) (node (node (node (lf 11074084997) (lf 3391821) (lf 11074084997) (lf 11074084997)) (node (lf 1062944631225090188) (lf 112159850332176) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1827015) (lf 6641602578033813061672) (lf 1827015) (lf 1827015)) (node (lf 16040960235) (lf 1130538759688732742) (lf 16040960235) (lf 16040960235))) (node (node (lf 112711552868493) (lf 3359103) (lf 112711552868493) (lf 112711552868493)) (node (lf 828761849185206420) (lf 7527172381168909221904) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 9003002017000365523092) (lf 900814491527741484) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16175194345) (lf 7969876222341210996748) (lf 16175194345) (lf 16175194345))) (node (node (lf 47830836371475) (lf 17046683715) (lf 47830836371475) (lf 47830836371475)) (node (lf 8389140541) (lf 109962840309806) (lf 8389140541) (lf 8389140541)) (node (lf 2056403) (lf 8855446067257749012544) (lf 2056403) (lf 2056403)) (node (lf 66528440393785) (lf 1153056760107286632) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 1026915284316102788) (lf 1080962874132160564) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 15503909063) (lf 131956428636256) (lf 15503909063) (lf 15503909063)) (node (lf 1089999768121016514) (lf 1130522263255973902) (lf 1089999768121016514) (lf 1089999768121016514)) (lf 3547567))) (node (node (node (lf 9597689991) (lf 3318163) (lf 9597689991) (lf 9597689991)) (node (lf 7583686697) (lf 7822131135164449013776) (lf 7583686697) (lf 7583686697)) (node (lf 1974473) (lf 7379508369780556333096) (lf 1974473) (lf 1974473)) (node (lf 139104127639725) (lf 1108015258960576620) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 96217938927759) (lf 918813493921603600) (lf 96217938927759) (lf 96217938927759)) (node (lf 12819308727) (lf 1134986279257047056) (lf 12819308727) (lf 12819308727)) (node (lf 135804250415303) (lf 7896071250339426730030) (lf 135804250415303) (lf 135804250415303)) (node (lf 2007157) (lf 1153051256911921172) (lf 2007157) (lf 2007157))) (node (node (lf 963870386419851398) (lf 954849988058832926) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 12953575599) (lf 12080578612) (lf 12953575599) (lf 12953575599)) (node (lf 16980353229) (lf 1144024264971583560) (lf 16980353229) (lf 16980353229)) (lf 2056435)) (node (node (lf 126456052383878) (lf 963880284506996808) (lf 126456052383878) (lf 126456052383878)) (node (lf 119310502125765) (lf 8264898036627138740254) (lf 119310502125765) (lf 119310502125765)) (node (lf 15638241445) (lf 1130493676490096662) (lf 15638241445) (lf 15638241445)) (lf 3277079)))) (node (node (node (node (lf 155659) (lf 3424565) (lf 155659) (lf 155659)) (node (lf 128105521160357) (lf 116561319755860) (lf 128105521160357) (lf 128105521160357)) (node (lf 12175328511995280900106) (lf 7527091324072197799966) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 16040911047) (lf 1130512370469748792) (lf 16040911047) (lf 16040911047))) (node (node (lf 756683911430455428) (lf 3309933) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 12282405043) (lf 6715398548333900709904) (lf 12282405043) (lf 12282405043)) (node (lf 14430134419) (lf 7822338313941447966760) (lf 14430134419) (lf 14430134419)) (node (lf 13503521126143666995246) (lf 8560117987306438590472) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 9731956873) (lf 11677491246) (lf 9731956873) (lf 9731956873)) (node (lf 66524816023593) (lf 98967321215016) (lf 66524816023593) (lf 66524816023593)) (node (lf 66526963769431) (lf 7084369478396991160372) (lf 66526963769431) (lf 66526963769431)) (node (lf 9298262528114529304756) (lf 1153049060304551992) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 1581215) (lf 1144021519011135528) (lf 1581215) (lf 1581215)) (node (lf 680003) (lf 138551351017536) (lf 680003) (lf 680003)) (node (lf 1585320401457348696) (lf 1130484879457419272) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 141304358887647))) (node (node (node (lf 1089541) (lf 3195205) (lf 1089541) (lf 1089541)) (node (lf 3020201997) (lf 1144046259834699888) (lf 3020201997) (lf 3020201997)) (node (lf 130305886871693) (lf 8855401012569777553438) (lf 130305886871693) (lf 130305886871693)) (node (lf 132506789404841) (lf 1130533261996294212) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 42334217707533) (lf 3449251) (lf 42334217707533) (lf 42334217707533)) (node (lf 93091568025198314593337380) (lf 7896026197850478526480) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 121510599237829) (lf 1134999473396580392) (lf 121510599237829) (lf 121510599237829)) (node (lf 140203773452463) (lf 9076770936559321677832) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1220629) (lf 14362001475) (lf 1220629) (lf 1220629)) (node (lf 516123) (lf 109962706092076) (lf 516123) (lf 516123)) (node (lf 761939) (lf 7896107283534492270646) (lf 761939) (lf 761939)) (node (lf 140204310323415) (lf 1153055658313941062) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 88255274414891845003001860) (lf 1008913530592428078) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8412670172896167502018) (lf 139651667968076) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 942147) (lf 1130504670935449612) (lf 942147) (lf 942147)) (lf 9482770506746634698944))) (node (node (node (lf 13221601413) (lf 3391829) (lf 13221601413) (lf 13221601413)) (node (lf 7449600047) (lf 131951059927056) (lf 7449600047) (lf 7449600047)) (node (lf 1826959) (lf 7895981175048344272936) (lf 1826959) (lf 1826959)) (node (lf 9224444023324234301610) (lf 1130534362850115672) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 13758734477) (lf 3506559) (lf 13758734477) (lf 13758734477)) (node (lf 1098979476296204436) (lf 9371846788543219826704) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 48934106488855) (lf 9371909854331165917228) (lf 48934106488855) (lf 48934106488855)) (node (lf 17248952557) (lf 9002983962463372509196) (lf 17248952557) (lf 17248952557))) (node (node (lf 84023517546408279781031942) (lf 878296495940796446) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1564735) (lf 123156980039726) (lf 1564735) (lf 1564735)) (node (lf 6510321749) (lf 1144019866925072448) (lf 6510321749) (lf 6510321749)) (lf 66528306077785)) (node (node (lf 11745435783) (lf 954870335600754742) (lf 11745435783) (lf 11745435783)) (node (lf 1646665) (lf 16107110512) (lf 1646665) (lf 1646665)) (node (lf 7047258181) (lf 140754333843470) (lf 7047258181) (lf 7047258181)) (lf 3227913))) (node (node (node (lf 10134610055) (lf 3473761) (lf 10134610055) (lf 10134610055)) (node (lf 4362444841) (lf 9371657637358869921808) (lf 4362444841) (lf 4362444841)) (node (lf 1974417) (lf 810740299956912168) (lf 1974417) (lf 1974417)) (node (lf 139104396091597) (lf 1130538762373087342) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 10671480971) (lf 963849490866397200) (lf 10671480971) (lf 10671480971)) (node (lf 12282388631) (lf 94568603549726) (lf 12282388631) (lf 12282388631)) (node (lf 118211661586583) (lf 7896107279136445759534) (lf 118211661586583) (lf 118211661586583)) (node (lf 68727597867061) (lf 1153040261929697302) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1810581) (lf 1080950779504255006) (lf 1810581) (lf 1810581)) (node (lf 12819292319) (lf 109963377180726) (lf 12819292319) (lf 12819292319)) (node (lf 6510338135) (lf 9371900864724097204300) (lf 6510338135) (lf 6510338135)) (lf 14020088513050675347516)) (node (node (lf 2751766537) (lf 1135017070347386952) (lf 2751766537) (lf 2751766537)) (node (lf 13490512009) (lf 9371702681051725103134) (lf 13490512009) (lf 13490512009)) (node (lf 16443547845) (lf 1130531059885998102) (lf 16443547845) (lf 16443547845)) (lf 3408159)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211577) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1400875) (lf 1008923970718318659) (lf 1400875) (lf 1400875)) (node (lf 1925323) (lf 819742001653530654) (lf 1925323) (lf 1925323)) (node (lf 1892551) (lf 1130533261190987832) (lf 1892551) (lf 1892551))) (node (node (lf 900812294115631238) (lf 3285391) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 16308953267) (lf 783705508053106704) (lf 16308953267) (lf 16308953267)) (node (lf 64327403610181) (lf 7896161319033439420456) (lf 64327403610181) (lf 64327403610181)) (node (lf 16175194347) (lf 7969876220142187741192) (lf 16175194347) (lf 16175194347))) (node (node (lf 9731940489) (lf 13087703092) (lf 9731940489) (lf 9731940489)) (node (lf 101717107974313) (lf 112161460944936) (lf 101717107974313) (lf 101717107974313)) (node (lf 66526426865737) (lf 8855301945472603127860) (lf 66526426865737) (lf 66526426865737)) (node (lf 69827109511223) (lf 1153056756886061112) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 1581201) (lf 954870334929666092) (lf 1581201) (lf 1581201)) (node (lf 1728707) (lf 117661166649416) (lf 1728707) (lf 1728707)) (node (lf 193520556802136) (lf 1130511267736879112) (lf 193520556802136) (lf 193520556802136)) (lf 9445881521099733975230))) (node (node (node (lf 4630585349) (lf 3342661) (lf 4630585349) (lf 4630585349)) (node (lf 90673421238057828838834188) (lf 86871082516496) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 15906611405) (lf 1008893186003435550) (lf 15906611405) (lf 15906611405)) (node (lf 132506789159081) (lf 140750642249755) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 95117487743115) (lf 3219847) (lf 95117487743115) (lf 95117487743115)) (node (lf 134702591025331) (lf 7379562399781945344016) (lf 134702591025331) (lf 134702591025331)) (node (lf 119311307415701) (lf 7895990184446622285868) (lf 119311307415701) (lf 119311307415701)) (node (lf 1974385) (lf 1153055654153191432) (lf 1974385) (lf 1974385))) (node (node (lf 14295408787) (lf 16107044899) (lf 14295408787) (lf 14295408787)) (node (lf 1564843) (lf 123156845821996) (lf 1564843) (lf 1564843)) (node (lf 1827037) (lf 918834387595395126) (lf 1827037) (lf 1827037)) (node (lf 1144050111280365782) (lf 9003074076237361938520) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 125905692598437) (lf 1144021519413788718) (lf 125905692598437) (lf 125905692598437)) (node (lf 8412670172895966150788) (lf 14228062292) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1990885) (lf 1130531059214909452) (lf 1990885) (lf 1990885)) (lf 3195139))) (node (node (node (lf 7231862348606289805445) (lf 3490135) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 16040452239) (lf 6198817656675055681552) (lf 16040452239) (lf 16040452239)) (node (lf 14966907023) (lf 6641611585233067819048) (lf 14966907023) (lf 14966907023)) (node (lf 68727060930605) (lf 1130533264412213352) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 25840603750407) (lf 13087408144) (lf 25840603750407) (lf 25840603750407)) (node (lf 65424633258007) (lf 9371864802941729341456) (lf 65424633258007) (lf 65424633258007)) (node (lf 103367511432038939215151174) (lf 7896017207143898185774) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 7852679219) (lf 7969732108252646506510) (lf 7852679219) (lf 7852679219))) (node (node (lf 100615985488007) (lf 878300893987373086) (lf 100615985488007) (lf 100615985488007)) (node (lf 8523358271) (lf 139649654702126) (lf 8523358271) (lf 8523358271)) (node (lf 8389369941) (lf 954873080219074632) (lf 8389369941) (lf 8389369941)) (lf 13872496543863466164312)) (node (node (lf 15503532167) (lf 954870336271843392) (lf 15503532167) (lf 15503532167)) (node (lf 57730333745223) (lf 17046683768) (lf 57730333745223) (lf 57730333745223)) (node (lf 7315693605) (lf 1130511268542185492) (lf 7315693605) (lf 7315693605)) (lf 3244301))) (node (node (node (lf 13355901063) (lf 3162467) (lf 13355901063) (lf 13355901063)) (node (lf 7583834157) (lf 7379454313390888255504) (lf 7583834157) (lf 7583834157)) (node (lf 16174915729) (lf 7896026211044618059816) (lf 16174915729) (lf 16174915729)) (node (lf 139104127590573) (lf 140754334695542) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 11745222791) (lf 79172890812432) (lf 11745222791) (lf 11745222791)) (node (lf 16577454263) (lf 105563719991326) (lf 16577454263) (lf 16577454263)) (node (lf 135804116066455) (lf 7822338317239982850094) (lf 135804116066455) (lf 135804116066455)) (node (lf 112434528969722038816768052) (lf 1153022670682914852) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 10551816850382935736334) (lf 1134993975838007326) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 17114325151) (lf 123157516910646) (lf 17114325151) (lf 17114325151)) (node (lf 6376054815) (lf 9298122900026426048596) (lf 6376054815) (lf 6376054815)) (lf 141304224719085)) (node (node (lf 57727112224777) (lf 1008918473160097859) (lf 57727112224777) (lf 57727112224777)) (node (lf 14564270277) (lf 9371720695450234617886) (lf 14564270277) (lf 14564270277)) (node (lf 1892455) (lf 140754333909014) (lf 1892455) (lf 1892455)) (lf 3178789)))) (node (node (node (node (lf 1597573) (lf 3522875) (lf 1597573) (lf 1597573)) (node (lf 11611234443) (lf 117660831383638) (lf 11611234443) (lf 11611234443)) (node (lf 59928551661581) (lf 900806794946347038) (lf 59928551661581) (lf 59928551661581)) (node (lf 62129453998121) (lf 140749836845083) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 2885804043) (lf 3309941) (lf 2885804043) (lf 2885804043)) (node (lf 31339638579237) (lf 7084360451406527102992) (lf 31339638579237) (lf 31339638579237)) (node (lf 64327135043605) (lf 8265105207707556298792) (lf 64327135043605) (lf 64327135043605)) (node (lf 132507192058031) (lf 8560181037701221892104) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 3422740499) (lf 13087801408) (lf 3422740499) (lf 3422740499)) (node (lf 101717040857256) (lf 131952670539816) (lf 101717040857256) (lf 101717040857256)) (node (lf 123709622509781) (lf 7896107282434980642868) (lf 123709622509781) (lf 123709622509781)) (node (lf 69826975162455) (lf 8560262135479863541828) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 303139) (lf 1080971124496269356) (lf 303139) (lf 303139)) (node (lf 97926090784102505085681668) (lf 138551887888456) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 17248821465) (lf 1130533257969762312) (lf 17248821465) (lf 17248821465)) (lf 141304359002337))) (node (node (node (lf 4630683653) (lf 3293511) (lf 4630683653) (lf 4630683653)) (node (lf 130303739076749) (lf 98965710602256) (lf 130303739076749) (lf 130303739076749)) (node (lf 8707854107422429315212) (lf 9372026940224896368670) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1049465172316979368) (lf 1130531063107223622) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 9731940485) (lf 3441021) (lf 9731940485) (lf 9731940485)) (node (lf 101716973625493) (lf 8855301925681393827856) (lf 101716973625493) (lf 101716973625493)) (node (lf 9003002018649834406084) (lf 8855247897879028072492) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 7584194665) (lf 8707538819708075819020) (lf 7584194665) (lf 7584194665))) (node (node (lf 14295670933) (lf 983107) (lf 14295670933) (lf 14295670933)) (node (lf 2056363) (lf 139649520484396) (lf 2056363) (lf 2056363)) (node (lf 1827027) (lf 9298077853035035983936) (lf 1827027) (lf 1827027)) (node (lf 1144050110474928310) (lf 9076897081329353392216) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 99517413499013) (lf 918833285130903604) (lf 99517413499013) (lf 99517413499013)) (node (lf 12027736542807803314182) (lf 131955757547606) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1892547) (lf 1130493675953225742) (lf 1892547) (lf 1892547)) (lf 3318163))) (node (node (node (lf 4764803079) (lf 3293529) (lf 4764803079) (lf 4764803079)) (node (lf 3154485265) (lf 6715326490739862650896) (lf 3154485265) (lf 3154485265)) (node (lf 1843405) (lf 8264925063722461151272) (lf 1843405) (lf 1843405)) (node (lf 110016382146554406048989228) (lf 140754334580840) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 9961448981879765196806) (lf 878297594512916496) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 11437512781245968695318) (lf 9371900831738748370960) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 135804250415315) (lf 7896026214343152943150) (lf 135804250415315) (lf 135804250415315)) (node (lf 16577880275) (lf 1153040261392826382) (lf 16577880275) (lf 16577880275))) (node (node (lf 819742003734659206) (lf 878307491057238046) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 4228243487) (lf 112162266251316) (lf 4228243487) (lf 4228243487)) (node (lf 1843421) (lf 1008916275747618888) (lf 1843421) (lf 1843421)) (lf 1024123)) (node (node (lf 15503646855) (lf 1135014321366990912) (lf 15503646855) (lf 15503646855)) (node (lf 48933166948361) (lf 6641584558137745408030) (lf 48933166948361) (lf 48933166948361)) (node (lf 107598678076773038304034852) (lf 1130533258775068692) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (lf 3195157))) (node (node (node (lf 9740061023700435124228) (lf 3178857) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 7583637521) (lf 6420241635954756255760) (lf 7583637521) (lf 7583637521)) (node (lf 16175079569) (lf 7896071247040891846696) (lf 16175079569) (lf 16175079569)) (node (lf 9298240007368016167084) (lf 7969633025762309292040) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 9346855575561) (lf 1144021517400522768) (lf 9346855575561) (lf 9346855575561)) (node (lf 35737953558581) (lf 117658348077086) (lf 35737953558581) (lf 35737953558581)) (node (lf 9076770979996205891734) (lf 8855401021365870575662) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 139104664461525) (lf 1153055656032239652) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 86441664369572064459407374) (lf 900812289282998307) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 12953575609) (lf 139650191573046) (lf 12953575609) (lf 12953575609)) (node (lf 1827031) (lf 9372081013107238862932) (lf 1827031) (lf 1827031)) (lf 1153060609606910172)) (node (node (lf 57728185999369) (lf 1135019269370642508) (lf 57728185999369) (lf 57728185999369)) (node (lf 119310502109321) (lf 7895990176750040891422) (lf 119310502109321) (lf 119310502109321)) (node (lf 7986864231) (lf 1130522264732368932) (lf 7986864231) (lf 7986864231)) (lf 3309861))))))
set_option maxRecDepth 524288 in
private def p35762 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x18241c983f120b510ee1c985e5009e0fa41d983b5087600b4245854aa15f180c1df50ad887a0eca855c05d010942a6276854aa14f15fc2a542f58726181c1f882f4a14b18041df50a380be0efa850c05f2125427e36e8340914316143cd42f785e20bdc1a04835916e21e42d847bf8f7e20d2044c8b51141021e04380010111427617581e6a1370e2401b83a2a12b0e4484a507fa0fe19f284cc6d90eee1c1a80dc225068120be80d882ea12f00dc83e509580a642527f6c60b1fd942561fe83b4a1270e2c30184cd07810ef61c584cf077942462cf8528a11f41ec042508d892a14aa845cf971075409e306878b204e42262e086b489cb172c31444e189ca13842a55087a10218a2842c62921070efc840d00b10fd41fe2e08706a0fb0e242ec8497074541ee3e9882110820efa280c38b077913fe27f853f0a0141e624384fca0ef12641d145998b3241d629583c30a4d404e2f784b5202520a61c88828a0e700dc0425071899e2e5a837c60309aa0f02836d04d00be41ae4439069810a1f4643387d0a0cf01a404a50658c2601b41e641098086042481b50638bc618fa801c19f20054186036860f09c60f3282fc70705261c2a82ec4b10a55416e27483cca0b3007400c815ea0af00640b047e7912e1f9a82ac213080e025a829c16b0ec215c41b187871ea205ea828c57f078613e27cac0791f29413e2c286a10f253e761ba8f9c82cf14f429b83710f2d058e0b3802302c51c461848b67061e2d6a385c7110b6e1c2a403c8c11132201a6a1c6ef0de2350a826c5fd0c51412e2f981ca895b12b42a550498db21c22823c6d9208b17bc384504386de0dcc0f450418242058281fc5b30b6a1ad2444c821111106b60cf8039046a06b281ec121028540ee09f82caa073028c07d50378146034281ac7650ec61eb2819c3410e7f1b8414d473b8e7616f439f50318c2a07a2817c3671f4540b6468881f866620ac40f502b919a204e4578812a0531c6438a8b7ea04f18343c58738a04b1ce439b82f909f5406624486e4913720ec45b889a9e7f087c0164f1380be40621dfc38b077d3c2678987510e9e3c22789cf130eaa3cfa44ec7fd112e2272811c28f0681408630885c6a03f081c308806b03c940760338ffe954b407455286ed1541407637786f115b91fe604187f9203722dc3e64809914a202280cc38b077e020c41cc839116a1f2a80bce1b054a378280ac6ed18d5214625088bf115e2142809c39107fe01241da50118c0a18ea45dc8bb0f871f0c4358590915b22fc3ac87c58f8a22b2807c5530ed90e861c483a0a01b0e2c1dd500b916a20e2804c19f03591dbe3af876ea00f01a4048500583f228e23b6c75f0ed91b6e3b386db0a95400e15285d1007a06ba800c5cf07ba18a27ffc21d015203ea7fec7030ef93fee2c483770f313fe63b285810e661e5a7fbc6ff0df2171a298c34d0cba1dca213c87110e6209a211c4230a62109a3dcc36b0f31136e26d8f8b0fe11dfe2b3877e841b1d8c3be877f0db217a42e34099808e17c4160820d0391025e04c8019012d1ede02983b08857005c3dc87b6814f029c21580d09feb164c3c48ff3918e21a27f8c3750f353fbe2f382050c793fb6174820903cd3fae35e85f90c553fa62e881ac9f8b0e4c7e24fe786e21e527f2c4b90a4d0bd627383cc85df0bd417783409fc702a412980fa9f8300340008fc09fc30a5c1a04fdf87260fb430483cc90bb014c0a148179f92205a3ddc7bb10ba14723cdc7650f35206644b88189fb30e447ec4fdd872201540164fdb890e152a7ecc3b708ba0ed27ebc5610a953f5610e82408fbf002400087de913f1a3c43f8891916a22423dfc7bf113d3f4e220844709de152a7e8cfc911013f3e2f9805507653f3643388349f9706040af802701f51f7e09987df0a393f2645b87f89f8f1b6439e4fc589d20fac1e64fc389322e52400c12306811f063e088009f83173c3148f7f07453e3644b885c8fdb3e343f64fbb88963eea7d4cfa90fd93efe34282588f931fb43e48fbd90d2164a7ddc44904b13ee63b281e90c2218543cd4fb78c2a079a7dac12702bd3ece21982449f6304840af4faf83222bda7d6c6b31f5703e412c4fa9919221a27d3c13d026e00b27d2c0f91f47087412c4fa18ac213027cfcf910b253e763b285850d661e627cdc61703d1223641887d7914a1f5a3f0c8970fc1216e452888c8fbf216c3ef4f998ec61dfa7cbc8b7105d3e5630b81e69f272234452883090a721a44648852900b22f44024f919eae21aa7c7c8531f1b232445c485790e6215a7c5c7c510a93e265848f87831e2e427c2c83510ce1ffa7c1c567087d216e45b885a8f2b1d943ca4f81801a00042e783a10c523dfe41788b711013df61ab836119c53dee377834b0ee13de640788af117d3dde10e8679036e090a321c5b30e71190632085b30c853dd63288f6e9ee7183439c4f71918e22e27b7c21d04893db63b1867b0f013dae7ad837c9ed306cc120480d917a20327b3c395072e152a7b2c50b090a12927b1c48509b53d861598f5c9ebf0a3c7aec21d06813d6e7ab882490ef0a2c16e48298bde0ed23e3c7c710511ed63da88770b613d6624384c29eaf22f445d4f5590463d4e46487ec9ea3233c3f9c8730fe5231e46488c69e9f231c46488228b2f05ac2b9835502f516562cb852d0b29) (ReplayFast.packedGroup 6 0xe8a837c3d12285418679c8ef10a223b840339153079e0fbc8a7840509923cb47928f451dca0194267803b0bfa41bc8305153879e3bc479c81eb22a60fbc20283fb1e5a13fc7a28f2500ca133c2fe803b0b9e0f0441d883f1f2e221c1d186270c520a0428a8b8703362ef28a9c0ad0406454a8abc60b0bce44760f381e503923d7c0e345118a2204047788f3907de3cb427f911ca2ab17cc0e44511820202b479c851109fe01b4048804722a73bf4124822f147514465228a4b0a2229428a8c25d1475453e02483fb012545362f981c68f771eec41e514b88923d228a4c57f09f1451e7e481aea28b011c04747fd8fc21ff28a1c44b1e59042602085d10c4e22047cb8fc90742402420d822b0211445e80483a10456445a885c041074606bc24a910aa283095c259c61103d1124624886e1025912ae25984aa90cb0194432513f8c2a0be47e3513d86ca0e1289dc5910f7a21aa2d2c5a5225d44e614782c6a26f18540f25135852e175a821c2250b8d037e821912a81bb3dfc316400781be001c06e5133825a00b2898c8810c4544be128868ea25b12f41db50858bfa173c842512b8b0e062a894c64d014a08a2893cf7f0c4544965e7850f177d22362ea809d007608cc058888d07411b0630285e10d8218ea891c37106814486034808ea23f17ac33e511d899e292a88dc50f1495446616a84d116e943ce36c90f2a22f106c068511582e2152a889c139025944462e687510c51443e2ec83a2a20f12dc1da51038b0e0dbc0c550ed877e420431650b3852204b2677ccdb029233ba852c20b00d6024a843c295025941be84583c08c5b18b42d1862aa0db21fc3114829897a20a2812c58903153ff620a80aa9fd337f42a54fcb9f5e173c01f88811f2e0e8a5cbc50f172d3ebe2e786269ef7106401648c9816a00b245ec2d10e8122de30b83cc915f18241e644bb9ece12ea453c615204922961ed906c9133172c883489787fa433243ec06f1f9521ee3b4854a90e70e44843487180ea440a433c3d721d9218e35d90b290c30e2c837471186f21c4242fc19f1fd114c63af853090971d8c7fe484983363eba0bbc16b02ed05f60b5817c8eeb1d7c3ba41ab833e06aa0d8c19f036106a60cf81a8835f067c0d7439f87120e7a1d2c389074905fe0b5817e82f705ac0bd417982d605e21e0c38b07811e1e3b087868f0b1d843c2482b8ebe3dea3b8c75f0ee11dce3af87728f131d843c4459987ba166240ac82b10291fd641587f4908f21cc438482190e6212a3e9c8210fa5005e43380169087219c42f483f90ce20fa3f4c8670fd1177e44c85de903b226442447dd91321f72407c8af101d1ef645e87bc866722f41994811917a211a29ac8c90a69202e46488109007225c453440f914a103a146c8b70519086e45b821a8bbf21f42ef45b190f616c229ac8610a691ef64318534881f210c2074333903a0cca146c80b0519086e401821a802f1ef400b50a180c6429280cc3d92141175e3b39018835b175c0d6504f8eca413a3bfc7630efd400e0fa90028f6f0e443db47b98eca1ee27e2c0771f893fbe3058fee9fc701c47f146e58ece1b923c9c7650f251e5e3b287968f331d943cc43b187220ec21dbc391076d193e3b4864e8efb1d8c3be477b8ec61dea1e6c3930799124e1cb84928f031d8c3c043b387220eca1d7c391075d3ede03a8fb6a1b7161486d50d78c26435a7f6c0751fd93fe61b88ff89ff71d947fd4f9b80f23e6a7e7c3911f9d3db62b38f6ca10f10d41d943bb8bfa0e2c84383baa21b121c27c50fd87ba43f2873c20721cd41de35c8622a0c30f7483b4599807e41da229c3f300da0e4c3079061079a1374229854b09621662832c3f30726139c83250ad8bd642b27afc36d1ebd440e0909102a2170a740a1510980d6081c84e510783f642a2882c3730339440e17c8164a2030b941a050ff87060672879c60d21e543f601f90011efe41da7dbc2f91f6d43ee2a28502a1f30bac87bc61503c543d6250886b109f22f442750778712173c83b48658716219225dc6db0a9604a424944ad897612b21d1c389074543ce3c58736a1e301d417c9030a13317a484c50ef8bfa0efa876c5cd0e9e4132875c033010943a6078802c90cb133c1e0485589ae14d442a88af10c9439e1748f94a1cb173c2fc86bd0c4d1f0e3e1884ea1c717f4841509d8c2a4272870c6490a95437e11e834091131f4c4448626a1bb22243e950db8d663fc2854c6bf0c4d20be417808489e713cc854505b80ee416a86cc7cb00fd12ae255854a88af115c2a550d7872601dc27b83cca1ab040c03f48798d1e16c444988b710f13fd62b88ff4a1a7144c5db40138bfe004a445c8b711154346208854aa19f176424f86f6a19b012404a48b581b61f6645a87d8912b229444a50b38466175420f90b2a197011404a481b8bca206a84ac18102c122ae0248090914716147b3481b896e42523f5c8c910360cca009c6450e4e228c45588b7104221e43f585b100260532864c49b0a39431e3e9882110821402862c0d51e25430e0228090a18312e429544c9808a023a262c4c50a7213221dac391076915062a2854109f142fe0218115011d42f602190bb822a02423f1c8b50fc542e62a284f8a15b0e4402790aca16f0b0c25c870ca16b0bb419042b5856a0d02859c6450cbd42c63708738a0b7)) (q (ReplayFast.packedGroup 6 0x455a04dc45508ad000e7a483f31d6a3b8402d825102060a143ec80db013a3b4c0b68ee100063c441f98eb51e920a14104900b0fb2016c081825101b60274769809b1e5a3e5416880791fda3bc43f18ee5023a05342658fde850b000c788820f07e63ad4081805b01024362107c3f31d6a00bc01a80331dfa3b9404fc20f0bce001e15f81c880070fcc75a810301023d248468ed3000e00bc0018035006e3bf479285e7013e1f2c04383cf10e5027e1f98eb50206094402d88b4800f423476983f31d6a040c7a4825100b602048b787cd0f963f2480588910c16026c79683ed000e16a435b8fef1dfa003c0088f4a8137422c8504011854e45a2007c5e30c71001e7a48e671cca020412883f31d6a040c846805b22de1f343e588910f9e20243ec800701b60044007809f050a1adc1f6809b1f923b4c734857906c61e1c46580791fde3bf4223844108763c942ee81af05460a7c19942859f920a1414385a9068a0dec2bc87871196233c40283330fe608dc14f817b035e0b4c2d3828c8b531a442d48692a11b0fcc75a81031e92094402d808100620274846916f87e601fc75a516b8bba0e828b4c5db035d456e1ea83bea14b104c3274817851e0bea3fec817062504ce3fe8132a1170fcc75a90a507aa013c792408187e63ad484591691e8a45ac0408ed3009a456a040d1691e8a00bc00c81eb07e63ad40fc81ef020a3c4477e860b1fda01442f381e71de23b94168805d023a02043e587e3029a132c7ef8f2d099e3ce4200863ea2db1004320516788963b821f8c60907e218fa846c8b50f95422e7a483f31d6a4234769908b22ce45ae8b58efd0bce0f3c0f5860b0c7d45ae1f981ef1d69422e1f98eb521163cb48b383f31d6a456c0f58e6900f2455a8b4c3f303fa3ad28afc61703c9422e1f98eb521163b848af916783fa3d128afc1eb07e63ad473481ef1dfa01c48ab508b806203fc845508d87e63ad4846915b83de3bf2852c3f31d6a0f3c1ea915aa117016c845508da14a423478850a587e607e475a508d83d60fcc75a8e6903fa3d142f391570c1607240e38071056608e41a082e703c640bc190508ba14220e641c808087eb01ac85f43f387ea0fcc1038f1087eb0fd482ec40308a7046c04b44078b3a14a21f9c3f5080e0fcc1fa8e691e8a1d447a58f4d20263c94201859b20ba3cb41e9845300c63b84294852b09621114288505d80d60fcc7a28f4d07ea166c20187511e9639a445b84dd09c6110482e854a88a701ac1f98f451e9a0fd42cd84030ea23d2c8098f2522be07ec229811b21863b9401f908b211a3f2a845c6b7214a1204796841b077e422c1d0516587423dfc313445387e60fd473491651e8a1d442fc85fd1e963d347a484531e5945961fa8407880e082c32086d11e99458e01c822f2011458601f82a5035d457e1fa85cf0b9a3c948098f4a87e70fd420183f2a1030f4c032908487e70fcc1018efd21020a9477290a780d6451a840d0a71e8a07ec840806b22a7046c04843f387e601ac8658ee522a60aa41528f4b1dfa011c8aec5f10391454e03590a71e8a07ec04a90818092011c79290811df9429e1f9806b07ea39a4203820b214e182c8658efd20c63b940f68f4b055631ba1f9c3f507e6454c7a284070416182c831515387ea0fcc8098f25053a01ac0fd908122ba3bf2840c5cf00820ffc0d78f2d1f92429444090810c490fce14e806b05fa3d2c8af8efd059e07b42ed915304163d141f991478236430a1ffc04107a606bc7e8904c87e70fd41e783f307fe3cb4792904d0082451c4405153a2a6432a8afc06b22bb011c101809522a7100c1fa514f8a6e13f28a5c06b0129429e108804700d6455a837cfc91102189a1fac11b07e9144624390a689eb01042ee9159054a20dc3e081ae87eb3ce428883f51e5a13d48378efd229600bc024804500863c947728ed307a21264117914ea2973ce428883f51e5a41bc8a591531e89456624c83a2a2a701a4105808ea2973bf427a85fd07ae17448a9914b1e221d54314888110fe3e5c7e4900b20063b94090910b1e4a456414e82a7028612f47a55159835e00041df5153805e012402280431e4a3b947698499045e454a8a5c207224141be28880470406448227ac1eb09ea3bf4457c047224113d60f881ed1e8a3fb478843f58a2201a479c914b005e0124023804500863c9477e8ee51da6092424c822f07ea454c7a288af09de13d48ae822f0bba39a48a7900920de1fec3ff8ee110123f34220844902020e942a58f49150a106c128855b050a1adc240515383e20f748a743f5879e0fd48a781f11e89452e28883ef200d429635e914aa10317e48a54511a1023cb41f790811e5a01b428890611da5420677891531dc201842888ed300863ce4267915900d642940498f4503d6081c10185fd07ae3c4477e83c10eaa1744840515d83d6025a8adcf250bca21ca8acc3cf1de2133c7708061080a3d142fe83c1107e221c41d8f9700d60fec79285991dca13240f5820720021d5478851538a223b4c0218067011e3bc479c81eb04063bf48a983cf040e082c7888f450eaa17441f78f2d00ca133c2fe83c12103420482651538a223b4c033906180860242288cf390a223b84830806722a622ac7925153812e019c056906f22a608bc1018efca2a7024459780470491453e2ee90091f0a) (ReplayFast.packedGroup 6 0x445e16e902ba0561e1a158c34b05621dc23f8c8130fe1443e30881e2a2171a8c1ba807104b1441e4638788a1b30a54245812c91671f1c45950d58e2a1e1a846c2410bda0722845c777048541ee0d982c8a023121c27d4fefa0560b6a7efc07100593e163388f989ef319cc06382449ee30d841b18bfa9e9b143c2ca4f4b86c61e1c7a8817c9e931b6c3864d818e2e1c8c6c042b19ef20ac27a2c8cb1e733d5c4154f378676090a796c33704853c962ab86ed0ee13c867b887708a130e6c2848f209e270d9c12c44a98952152a788c7230f0d3bf61ae8ef18e2e1e1a772c28b0fd5215e42b88ce904320844614ee1917e1f143ae4ed38dda3cda75ac8c1103a1092734c2411ccf088433e4e658bd21c242e0867c916b12e438541c580a207120bfc36302fe1e1c444c1450e260bea439c5dd22c520be2f38829808e071a3fec011054e1ff202dc05b21a9206e02080111f0a41f23f1d0230e191a468b181050ff118f6091829a826704cc1a045a380e24502253c035020a1fe42d344578d8e18f207fc49f221d000e001845101fd0fce2f983f706f50fa62e0870c877b10d43db4285809a071a107c5f3094d03fe1f98eb51dc2016c0018103050a03fc7a283bd1e22083c10487e31e960fa477284571dfa179c808445783de176c155869087d303fc7a283bd1e220fcc75a809f1dfa07bc1f4409f80a2027a1f4c0ff1e8a0ef47888209041e0a141f98eb51dc2040c02d83e90ffe1f4404183cf0c810fa6001828501fe3d141de8f110fc63d2c2ed881a877b03fc7a2828507e63ad477081030006184402d81f907d23bf401a916f0f9a3f242d18ef1077a115c79282a50bba3b9440dd16302da3b4a2d1c07501fe3d141f98eb503f20fa477e80351dc2016c081916f0f9a3f240088f4b0bc63e5c14280030c22115c1528ee5024218e41e785a31da6458c2ee83f91e49168e2d1804b1e4a20162ee910a87d303fc7a282850006179c1029010877b0fcc75a81f90bca040c02d803508ae0a948b782a71dca1f2c7a5881b097a014c8058f39076a0f3c1f483bd1e591f8e2f1820920211f3e10281c88b531b7414d45a380960e4425e802d01760eda22bc3f31d6a07e401a810300b601fc3e68fc900223d2c3e5900b035e168c2ee8f25001e0fcc75a805b07d20f3c22b40ff8b5203fc1f98eb503fa3b840818a3908d22c52349c07505d2079a2d4c3f31d6a0f6c2d48f2c8d2306bc3ff87d100fd18ae02885f1058a072207fc0030c5603fa1f3c3e7220d18ae1f98eb507b617f4770805b020641ec0f583f3010e3ad22d4c4490005169e2e891628b4b17cc02a83b6850b000c3648f4c8267193411440ff88923cb2040c5c10b6a1c32001cf490102000c7a281331da603fc1428efd09c717442fc86bd20de458a142cf4900063d1435e8284895f048415f8142850b0a1479c84e30fa2221c2574285850a138c3e8888701fe3d240018f450bf202047d786270c563c942e485cd0eaa01547a58f11058208040e444e381fe04cc769808107e63ad426ec105010d12be07f8f4900063d142fc80810c4e3ebc2e485cd1e4a3d2c1fb84b5094f01541da4457877e3cb2218c889010510a67bf83a081ff000c7a284571de210a477e85d101fd10a61f98eb5079e000c7a283db1e5a0f8c79c83e11e4a39a42f98fcf00aa10a421883b5094e111c2a5445780063d141f98eb507b63cb41f18f390547185c7e240ff82663b4c0018f4507e63ad41ed8f2d01fe00c4040805d00fe0fcc75a80031e8a0f8479283e31e720f6c79683cf02663b4c01880811cd21f347e481af00f20a8c22b84410351115e21884af075e1edc2f78ee505563d2a151c3f31d6a000c7a283db1e5a0f3c45b41a989c613742a540ff87e63ad407f91668267000c7a2808107e63ad40d483cf07b60f8c1f08f2d1e723c94027843505463f3c1d885c90b6617bc77e8495096e3f147a580351dca3bc4155811d026606ba0d4c45701020fcc75a81a91dc2016c04281a91dc23d240018f450bf202043e587d11122221c35e85a50c4d06a60d4914288af06a479683f31d6a00d401b8efd1e4a17cc151443b84720d02151c3e506f50a160018f450d7a3d220d4c3f31d6a06a401984568353000c7a283f31d6a017c7a485f90102423a001c08107e63ad400181a9020a3b4c2258f2d00be422c1438f250546100479c843b050a43ac22bc16d1dc910ee1f98eb5006e422c026804b08763bf477285dd22b10a8e1f98eb50352041476982871e4a00dc001844b1e5a422c04082a3009a012c77e8ee50bba10ec8ac83a31e7212542ce852a88770fcc75a80372116017c41742a387e63ad40d481051da60a1c79280370006112c796908b00be02041428084853f1674292428587e63ad40d481051da60a1c79280370006112c796908b014603f40408e690f9a3e5c7e48071050a3bf42ee9116850f17941fc837a8353000c04083f31d6a39a414f8f2d00be0a8c1e7908b07b20f547698f391e4a00c440d8ee508ae1f347e4860b00e210ec77e822f22c606a42ed82a51e960a1c788445787e63ad4769803100fd0a8e1518f251e920a7c796860107e63ad400180811cd201c421d8efd006a3c4a21dc05505090fb6029882886f7013c43942a39e920a7c796860107e63ad404080371e250a7e2258002850f08248314285840a))) (q (q (ReplayFast.packedGroup 6 0x4aa606a817ca54f16dc2d9873ca54b0a4c1665265a4ca0b32951c0751f714a860e08248a53f3d9c79f529d809e0eda94dc02702c94a6613d826918bd4a5e36f85c6a52b019c81252938b120672948c06b03c13d8610e8f61048102a60548228a51f0a0413a8cd0a51b1484808528b84864a261598340a50f16241bb879aa50b04fc0b952838d5e171a940c27b0502329293fc72b0b8d49f611090a4a4f70d447b552798f8e0df293bc57702f949d60678244a4e70dbc1a052718366489c163526f829215dc0bd526d827e033c0b951838caa460a935c1bb042949a60dd85c6a4cf0a3c83d52658676091a931c16d058d498634b869d0b8d497e0d98214a4bb070492dc21d0485496634c869f0b8d1a460f786909feb1d847fa524d8aca4932170c3d305c1449e1f191269f870f7c7e151bd868e46f28eac3d923a9129e0f884a687ff17741ff508587a642128d4c5ef2351459e1b091669ec715bc7b150778bf241da905c5cd241548262ed9208950f09a4543515b80be456a03fc03300fd2236080888c87fb17941fe44e383e2138a84ac06f2129456601f9158972f14645cb428d83460a3210dc1a10435103e1c6840ea49315e49244f1186ba3c428b5c04122d547de30691f6a2e3155c8b8509787be425a07fc03f01fd1dd61a68774a27f13ac89f43e780a60f9a3e7c5e70f9d218603288609e130944322868e9e0f3c243a1874b0e923c1a922c5872489485e2f69216a4270af4909512d8bde44b28a6c055229920be2b5877c8423084441748b780f222da825c0552095495e3b187810cea19942a5848d0b8d49561b18f53118e15e4924817b0e26051427e52538aa2164a928cfcf215a0902927c5a10901493686785ed039204f609e8172a49709448c4524986c61e1a788c5751e2146a61d785692351491e2bc8f53118e05ec16a8786a48b0dcc07c818aa48715c42c8524185223f7a91fc7a50f7148f63d98f9ca477030c7af853d02e548e66da854aa46f056c88144db89b605ea91ac5730ec2164c7fa88690d0a3d4c81780d302f948ce2088f6d0cf63e0c12485ef00aa3f6438181c8a4631644917cff30f0d3d8e2838f62a45b16241bb8796a457109c2c952298d423fea913c33b0366090a7efc25901463f7a79bc1b31e6e41ea912c3471e49488e0389030a44319ec3bf521f8b16067290ec7c902f9486e1ba86a30f29486616381351e7d40961bb9024a42f013411f81caa13b080484e432d8bd24782170c0370b9e17f404288a50f9a1f2c7cb900b0746142c8f142df85c20cb416f468d8c8a1a3290ac0350ba22292909c1230b51449e2e790970e9e449a402cf971f922012896c053225941de2e59076912f01ac1058896a42315842088510a0ff17a483f520f8eee48362cd87aaa41717ec3a18628a4130aac0d752078e3620d2635c49f055631aa902c4330cf905a60378168a4070bec7cd52018082177480451ff887219f28b0c0250b8d41a68b090690ffd45862ee9160a3fb20dc3e9808687e308241f851fba10644428fcc5cf074147de323878b0d861ad27cfcf9f0ee547d62198fcea19f01348fa47bf8f7e433a8fac5ed047e071a8f9c06b011d47c63a687baa0e313ec8384a958bde2a528f7c1170086024a8f6c5dd00821fe63fc9008a3d707fc04351e58af205f27aacf5506f9457e03c915ea3af17ac02483fb23ad237623a88dc9e9715e47a54a9587ee479253fca7f150e2a041308abe950f09741358a8694ff29fc54a8277152147a61e78638a33701448cd51e7a016428a8f2c4b5075d169e0f885a6a3c7017c1e051e18c8e40828efc391072610228eec5fb0e9218a241cc83910c1476e0df8240a3b317ac1fb91d788660eca8eac05f23a707cc04251d18bc21b34200863887fb0ff431f407f80ba01fa058c09d020202c28e7c05f0d7e172c0fe83db0bfa10c28e6c41f07c20e82446c41f1119223e4478fcd0741472e2b991a4a1bb437426e51c989ce0bea8e3c39308b547161aa837ca0df07c4837885e9097158c42547bb899a1eec84951c38a26145456551c1872e0e4c27d51bf8bd617a425f51bd8aa63dac3b951bb82a6056401651b989fe140c243852aa36f121c29084c0a3370b148cd51b5844609628d9c66b0cc2171a8d8c6fb0e02171a8d7c5711de246b67f98590a35716f42d9870c9de30d7477851a98bde0fb41da91a7819605ca8d2c17d23473ea42c851a1918e3d4c1b1918902fa1a14069845aa1f715fc87d845aa33f121c2bf83c30a42414427d90538e260514829519d8ad63e628cdc5f1039546662bf83c908b5465e07586a504b114c62a888bb0a61465636d84928f471e8c8c9c6a306ea1e628c8c5531055463e247812ca31b01c40f0518b8d1646261b185790f11461e2c087b8a30b106405543e98bd20fa434050898b7a42228c1c5590ee540b63b08717051640b43c35181839e076418f517f8dbe124a7dfc0d31f7d45f62a785150b1945ee2f885ed0f0145e609784a49de315c477847758cba15643ba51778ab214c2158c6f5056145d628586ed0eb1038e20c80e30155198e33686630b8d43562ba90d4a2e70d5c3c3517186961bd43b848b1908e22c28b1c0c122c545a610e80eb0d6645a28b7c21d22d30dd412c51678d161e228b1c0b70059455e14782caa28717ac1da51418af23bf2410c8210841) (ReplayFast.packedGroup 6 0x3ace0a08381233a19c434c4e918b0a1e643cb86a724fd341635691b0993f4bb435a469984ca09fc682414182821a641b38c3986e64cca61bc0b90155304e34291888d334d340a0837f02820cdc19a869926d51b06331869fa572171a34cc1b3267916de1b1857925ee4622183c2930e7105069a68141043a03f4183831b266230e42db85b30b7618440ee860b0d3e2c7434c80fd043a0c6c34f8467263230da34cc67d182644722dbc31b062a079c012821d0dbe1a647ce86ab163a327c2db81c10e72090c3608bc9178e2ddc30e8f470e2e2f32745ceb303e23a2a61cc383060d30de6d38eb31eba07c41598e8a9827369c0fe8e5e860f050410e830703663da40e78935267d0c1e0a08385060e076c7af87650f56497449a8c12860f050407e818f217e0e1410e907b0f561a9481786df01a61854305830716ee2f341ad91e50fe6233c8a08bc8860f0c1c61c4c139ebe1d9c3b485c6860f2f9c6098c37060e1c5c74881fd1e1941ee35990db0c2a1b7a7bdc16d0481327e9a0902088b3116427f4141a65605045c44a0780d24a520a0ca07028131e67ff8340940f0c6c9b549af84760d024b6cda70206373a450c043011d05069958141171105de965912a82832f2c1c281410366063c0bb828f03a641ec16386e7269e05b409f816f026a3da4124833f1e7e194484c89af12da3d9c50382fb01aa15b42ab814502f21fb43b6417783660e140bb82150c16228483d82c726d24bb40b682490d9619f422e800e91433e6c0d98177042a182c0f48075004a0cec14992271ed2178436591e1019e05b4167800f20fe1eac450873d0f1a4a320bbc1b300d64c8c0f485bf267e3da419d9218828305040bb8b4e930b36540fd8d9c82ef0e1463c828f02ee01d44c282fa82ef0e1463c828f269e079430a82fb04ca05da62fc5370a76116a0bbc14503ca18442df915f18be2f9c1af81770fe6233c973936f0f4a329c6559359193e15fc0aa8f7b08b54b9e5f380fd1fc64db41a086cf0eca32949ad8caa98f331e45a74141a6a20a3c9a99351051e457c03a8181030a05440f285bd0b7e16cc308937125ce0d0479f81bf02821c1c16453758822116a9b9c34126e3152422d536f84da099465250bf80d642fa966c06902bd3d2e1368bc6930b099414792ed0e26261462f8be71e9632ac3b2927f0e621cac3c6930b03824b342f48248a6db3ffc81c8244a6d72d3c1328b1c98f309b41328c79194a317c5f387a5194e32ac38b8f4aa17f132485f808f037e0b1c19d8240a64706cc0228043264549b62b2926ca6d307042f182c8a6cf388472f81ff1b4d4d961a0854901554d8e30a807103c93d467a88b00a6c3181c39c535f803603ea249c4930a954d762bb83631e22052497b535b86be3d429acc36121a94d5e15c8340a6ab102c212535385f618540f2807122554d460f0918d00ea44aa9a7c1bf02760b1a99fc0c9267d4d369958b88a697010c120469f8d3e023a9a4c06f1ffd4d1e0349121268b00740b2534380d6079a34fd0bf23b51a6692e86990d3e49649a0c76725694cfe0b680b9256e0b1a99ec2c702da3da299dc215267301ac81844b380d612ca7a8c68b25523d448c4532b86f24cac963533780fa369a99ac57522cd4cce07e819ca6634acc06782bf04814cbe10e8faaa65b0dcc7ae525d8cda4972995c0fd263e08740ce8fab86e63eaa994c0c904814c9e1b986a325921b7a992c15b05f54c8e7b4932186760b1a98fc269169d4a162b292848e4315fc1b88733261d1c7638e872120db1ed4836531d80ea43ea98dd0f71f36078403a84fea63301f45cc53178b120ddc2d1531588ce025a989c3470ee14c46399879aa61f1a843cd530d843a19c43c082c104854c2e93183409f571a947d5530983660922983c78123624c1611292b8a607105c353864e8ef31de47b391b0a6033d9c10652ff83720b1a97ec1b9059d4b263578615250d168e96485a3250d4bee3bb82cea5cb1a84972477f8cde1dfa62fcc5f01aa2f9a97cc39b0845490619a833b24814bde7a8817a91134924444817aa5eb083c979c5390a8a10fa978c6a31ff53246652918319214bae1ab92ea9f7f46247df91e49f4b1acc7d252ef866a0b1a976c76904420d02954c57925514bae45c88c524f3491c93c52e980ce024a959c0cf25654b9e1a082c7037e3cfa972c5850f314b2e07a92caa5c70d7c0be50e981ee43a2970c2911eb94afe07992bea5bf1ccc17d4491852204d409682cb0922122c38351a78276469a93bc0d506be49da96ec81511891ba63748834a5b740e400c9036a5b315947b352638472498a96bc07503c94b5638382ca9f273e4c32f52d3826a04ec01652d18c8e090a967c33b05720902966c2c9059607040b78f670b8d4b2e077802ca59343c47dc80712049168e2d18fb900ea062a963c281178d4b162c28796a5870cec82152c186760b2295fc0ed0059471e1ca91c6a57b0a4c37247bf8f7e03fa95dc2c9059601440e34fa586ea3e9295cc4170c9d447610e82591ede090c0518071036606fc88e8f5d0b7e4ade148802ca56b3d7414985c6a56715a40b952b1a19e0b3293fc73124fd1b7e95682588c270a3c95844138826105411444ed8eca3fc42a586130dbe13b439e52b186ea1d94398872b2087410c1a052afa04a051416f52ad80e2079a955c2930681)) (q (ReplayFast.packedGroup 6 0x3e492285871ece4e7c9cc86810c9212ec4edc45b078612024cec82f0df646749dd89db04ea26729ddc1d123654ee62c38f6727694ede324845aa76b0dcc7d581d125854e569b58780a5334a649ca53b383123d9c95f53b184f22cda9d7c16d219e0b3a9d6c16d27014eae1b38384a753008400c80d0a7471cec78b5399a48a161c208845b0a9613bc25d53978f423e72983c7810e021bec9cf81d1260d0ed6208845d076a3e0a9c9c57906c605ea9b2c7030ac61e02923c363248d47961b191e4a5334d2c1b382370f4e4a641c25351838e011c163530ba0b2401a97ec58901f2491435990db26ea117486b52af844602ec7fe4613a50e1c4c95742378282184c11b929986364e9a947c521090e3e861d38fa0a0bf00b495f822326c932ae9478b88944b185439e4237846e0504309cb3704ea2e2211bc237179509561119184846f4d2c1b38237051e0e140a08255059604ec09a86130f561d941a08223144a4e5a309c28f059604d409d934b06ce0e140a092990d92417a12ac237051e4d2c1b383850c2609549a583670c261b241c24613846e4d2c1b38385028232ac3098a25933a09e451246138f560a3c86d861326fe04ec97e4caba69608dc0a08cab051e17142dc87071a8f073415d4cab9a8e4d2c11b8367031e1b9c985834d051e4d2c0a092fd02764bfc163804d02e615343b888b904e232ac4448be6a5fb0a3c82f8135039a071a94cc28f0b72073495d505fa1d24e6211bc23717953b0e20b8510846f4c2c11b93929d7f16043cd42bba50a04fc9c04237a69608dc352893502822cdc9a5836705760a4c97e8806857724d49a5836720360b2c164813b026a4e9c0dd93a50446073c0164237a6961a940c78d47126a050459b934b06ce0e1411b833b05260a4415e82bb04b24ea40388fb5100e074439c935125324a1482f85e91d863afc9d18002a5333f7c02182150d9618cc9829298a6a30cec12c8071052224d4328865d174e15a48d390a524824eaa11bc93502822cdc9a58367274e4bfc11b813502da466c0e79351203600b41118341274a17a46dc822f1c054d4632e9350a75700b41118415274a17bc21f53a782822cdc403c2711639071e163937f038d08de0a08b3727520b1c0d2937f26960d9c80d86e7069a4e949d382170ede201c11b53a9815a02bc0b98569174d4e9e9a5836720364dfc9d2822325fe050459b80fd0cba2e9c2b4817308c203429d2d2ab25314e8e16a8b76a74317b433f52fda7420cec148825921d204ec97e53a1a0360b240dd9298a0371da480d42558f561d9412a8340a73f1aac35885c69827231c609876106b605ac7a988c723ca0b5c06987eb042e09620a8c15702a200b29cec0f9248a4e6e03a9390a73346d49cbc1d900594e569c9930a85af0d742bc924905ae05ea9c9c279178d4aae3b392aa99a3012c02682ce994b3344628827919493346138827f19a14e4612c861103cd3f6e2b08fdaa65715ac8ce932b0c8e3fea9c7c18f1711281e503813b008605ca503ca070121469e2b491a6a71b04b40bb48a1899222840b946438db2190c38352df86ee056c96f538b890e131c261852121594e2642b84d6a70f123c2a552ff82764bfa9c2c57f26e940ee381903a8eaf1c4c3ab538382da0b2c9bf86db0e0d4e069bf8285058d22262bc83631ea6231c444537f858e17c4165537d8e26140a9bdc18509754de6233852aa6ef106422d536f80ee0592939c28f24e549a609f903b059e0a4c934536b859217b495d5369869a3c929a9c21500d607a2209c41306814d462308ba68cdf159c3378780a69b01bc0af5325851e4c929a5c141169e097c59b530b82822cda949c36b25c9441630a87389a8f0dac3d2838484770dac11d46998a8e14f4260423b8f4a4b920a0c0fd02821d8c34c823b0ad6441441787810cee19c43338d470f620dd40e892932569441611d81b30d32050407e8d4724b61ddc985910525ed4c2e0a0823b0366351c92d86670ce2087412087010df61a6407e934b033a0dcc985828114494d2e4ed929983a2171a949d2931ecd4a062c48f669a8f4c7c94c4d058e32121426dc57709b533a63538d0499034a04640827f1a8d08ee11d8141253215ac674930d25014d060c2815702a24a7a99ec3750f6130e61e184fa847733a434c81410ec603f461c819d1eba15ac11d82bd057605cc98585871ecd4c2e3b1856b2616199c99f81dd236130e6674869918714c2e7bd930b26630cec15d82429ef709241628172847715ac3b1878104760cec9988f7b059d4cc615c8eb284770d0411d82c8a6571d8c9168ffb0b12183498052998d322e22674c699253232041328ce8a6470b14759c23f02e51a660a08699063606cc7598367043a0e147b482430eee05b41674eb382821a6418d81b31d664c665e38f2d84da2d3a759c7a70ce23cb41c2469982823acc34c838306ce4bda34cc69916394bde3b1856b105e467416182b721be05ca973c2b3135d1a6634c8141252b1e9c88ec67123393ace0a087631d663d7c88e528d85ba0514922511d9d660d9c0a087631eba0a4c970821d0ad6486488e861103ce009494682430cee4782946c29303820aec8f08780a43306fc994511d843a0d9c81786df0b7e43a285fc1bf26953d1e3d0836b07093ace7598b1c9e1b184435a4eb382823acc1c287a70d31) (q (ReplayFast.packedGroup 6 0x145458c53778ae60d5490e51cf806204148e753338b8202a495552dd86a20b6a0becf5502f94b561af91ca929f25944a7917712f12fce8bb8a6c94eb298412f8bf284b7096c12f8a749adb154c2a8854f1ad94a7e061819c85670acc3d2929b8b164696237819ca2eb05cc0168539025942d60648248a13b2e1428a8b8ca1332cec2878b34940f15cc1aa91a48b47162c99942ed8a8a116a159c2b305da168a438cb97178214345ce461385961b647b145a38b0a0ddc7d285a285db0bb4159876506ee1a84943879d0b0a0a3c3958731282a0d0497680f50c26281c4388f63a6fe4b52503c5850e421d941bb82b3051e1a84943872b0e620d0497686131f4a1c4c0c6879d0f4a0bf418b8a07171e2e345c38b850a1e4ddc8ba4a07a83e2676134827b161921c609a816f253d184e09f92850aca08e47b382cd0e0a171a248c8470b290bb615986a1250e04ec0df813d0192090419d82cd21320922159c7650d424a1c3d28585056603e492291c705da4a6ca0a92a70922161435080f9238e491494383770eca4ecc12c8871276a0cec36c82ca8923491485a93b5039e0a4c36c909d10e20b32176c5850d420acc07c91c7248a4bf47b192870e2606341bb879d0f4a1d9400e801902760bb40b28a070e5213dc17e90b508b64ed412c853b067605cc4ce8705283609d459e8b3b1656184c9c642ed851e1cac17692dc85673d8c3b283770d424a1c3ce9317051e0d04a0e94150922118415954158d424a1c2c291c72829124607780a90b8616d4965815109210ace3b28377051e0d04395818d05da409405490370b8616d494282b302ee1c1c09a82cca83b0a3c35092870e56063496e83172841311613a826904f631129c6c55328390ace15982bf068205cc05481810a72170c9c65421a82e507e51c8263147950761a392250ee62ccc32e8ba2a82f09a4569c275164d2a265738ad322ee2a227b1c76506ee1a84943879d0b0a3d8c147872b0682505c07c92450446471c17692dd02a1505681281510832116c23390d6a5bb04ec97f937f05960aec3834f8f8ade135a7b1c6a1250e1c4c0c6879d0f4a1614a0b92fd01f249148e392dd05fa281c94d802109764a14a0a8f8f1ec5281e92280f90d424a1c0c68585003a006409d816508ce13dc22d853b0da205cc50393b3009a085296ec6a10f4a1e74a0b92fd01f22db4a0a8613a5ba184aa0bc18d0f4a505a9bbc8b10b294a6e27b937723750086010929aa83729045298a4914a248943768515060a22b27b1c145123e2e148dd8f63170d5066132825b1501505e5968b4504be290aa0acb2d171e45dc5c15413918e3d4c10e836d1f7d50462e285b90e194ca6994818aa81f065c52653198ac63fdc3be42e585ca3e7498c53018ad64c02a06c5f10e1141a601b9068a6bf3f8c17b4ca5994a171a9a6c06726be02429a5c07503d14ca6640834082d33c540b452c79e2a4d32099c027052a04ca94bc1b526513d462b284c099030bcc6404f15804e008c07d4ca99ece4a5c2a54ca5a2c200a407d4c9185360d02640c1270e7d2f9e1808f1485bb0d6c16e476f8bd21c3a172cbcd26964b1c1728c80827b1594064813c85cb32943b78763258e05047a8821d06ce0d041c282e5063d1dbe5e38ca5258e3d4410e8367031e09fc6538ca917ce1bbc1a593e5117232443b7865124e9502e03a8fb49ea3063c5e38b4f06c23d42406c1730c560902156c80d05594aa61b092a8a0f3160c83c540986da4ef2652d2c71949501e21e84c4a71f014412052c7a58e4e3aa02c15b2489500e1a38772a80315942885061a75241829ffc39b09414ff63399274a7f7100c861538fa71e4ccc9e58bcd02822d8c5808b77279e2f224edc57f13b53d465e68f51169d4fae0da93eaa7f301c481c53f78bda19f29fac3710b0a4fb4353879aa7e71c642858758a7e3199c33b927e9dcb149c27593de86b30d6477253ef8dba1c229f6c5850b8e49fc356879aa7d7033412046e38dc6123c14d53e985fe4e9a9f3cfd10c490a663b3829906813fbe1808feea7cb3d4c4638fbea7c70d0c9ea53e18696460a9efc45122554f760da80cd04914f6e39682faa7b316cc35a53d7852a0bea9eac35727a70c2c1be53d19046231c86a53cf8e2e4f3a16fc71905bd4f3e1ae830105163fbe7f79248a79b1b6439c531186e24c429e5c36506320e129e4c79d24514f1e36c91ab0e714f16245848905354f0e38982daa7830a541a0516f8d6645ba9dfc7a51f394ef67a988c711120cec7df53bb8bce0922956c60b25594ece7db9244a74f0d441be539d86ce4e727dfc3631f7d4e7610e907aa4df0d6c9375399917220aa8aac21d0fe30dcc9ce457780aa455216ec1490aee0b743f8817aa69705045b153458bc61c2294cc01d0046023a941c245048601348ae4e8f83e207bc747505f872e0e4425f4cab809a012c16342378f3a4bc20a0c141253208dc6554fad86e63eb2324c6a9250512ee9d4934501a108de9d384bb046e1d8c9a580fd253206741b9856b0282192433787810cd6198436181cf27324ecc0b9813b026a417c2e293b8a76705b44ce539986e60cec1488259274a007c9d9499d86820b3411181b901a1192694c823726964e9c3b180fd033a15ac37d8701277112ee0a0934b046e4a6407e819d274e26743b1882f233a15ac42586fb0e02) (ReplayFast.packedGroup 6 0x9c053923723291de60c78778929742e422d477981be162c15987ad206a161c2b5825b1f56491419d822300ea4ccc9d681728d2f507c91b931a89df15442a78ba281bf162c1598587031e1eb42b58781206a037c34e86970ef1037e083858708c20bf4159858b031e1eb481a856b0f021b9c38086fb05860b040b993a90da2119c1bd852b004e037c22d8545082e1064053943f09de0c849dc903109f221c40b2859510da1f144a58985020633d45288cf70eb926167558ea91d2e3a9c7438e9d04a208c41e98cb492973b5476d8ed71dba3b6426a8231166913be0ed822924e5037e2c38441286646541e380de804f009c00e80d081bf0f3427780de8953162c87f444f8ad61e02083c6c9020d05fe1ab8ff4820f034c08389851e3e12a42308467089e1b3c368844b183e03dc92e8f6f06f6159409f821d24be29e4159858b0f5a0d9c9558c21067a1a6428285290b2a21a47a988c7114a05fc36f86152372051464a817917d62f848d78bee82ff0acc0ed94191296263c2b9817e984303247b38d3e983f12a43678f1f14c9303660f8c0d235e3082254cf1f130a041c159846108ce113c36786d1089611149b2858b0f5a40ac9b28ec706ce03dc0698565250a40dc655804d06760cf410a84a90a2221c46248f05192b154c2a88c949d8f3b1c942502ba5b64a12794c703275e4a1278fc58b0566041c78cc6cf26ca3b3e0c787ac98cb0d8c6324a45a3462912567c48b2225175e14985d695572b2c56791af15553b365238a5514a615c42988a3a930b041c159858b130929e63389364930b0e0c36793650f5922964c281f903fa38523eec13b0192015a083c7dd020e0e0c1c087a7114a113c3678a6501ee03c410e925d1ede4864955870702da05c4a1c82cb067a3d9a532c07126d91f760c7810788c2041a241c5710b25061e67b8f1f07aa3ca2083c58b033a03d407780f90b0e162c233852b114a0acc3d68671206a034c0c381810ad61e047b38a6525a61b9c99891a9015a032469f92cb05fa04b4241848f10e2112c2ca886910d621bc43688c7109e1f743e28107062e29e467a8a510eba3b2e67b8e971a770f4c74e4cf787b60f8478c4cf5a8962b2a53cca7904d229ec66dc5510a9e34ea53dcb8d172246bc5b64a7994f215442a78cf694f326745a593ff169126766798cdb235e33d2083ca77020e29c44ce93b5158129c653d8a7114fa4d6453c499d84c64ed454b4107820e01f44ce8b129d93154c2a78a129d8f334481b4ec1a5a64adc8ba4ad18aa2153c5684bf386c6472a452d02b0b16119c1598461089e1b3c36892bb042a01c40dc9037114a1e9c532c763033a15ac077933302e52296225844f0b161eb46b682150376513c29580d30702063c7f192ab25721c1c4528871282a05e40a284ff2382296630a85c6914b08540dc90371fc64aac0dd80d30b2a21ac7ab91cf0682229414793a5286e253a452c1eb01a632940ea8615258e50dc75788a514ca2fcc52c48a5914a3b02757c4ff1d523a0c7578e9d09aa446a452c1051d963b347638ec91d9e172c01b88a49d833a340828ec0a577112c36886cf089e1184815858b08ce0acc95d87a728754aee2c587ad07024aeaa27cfcf075e1edc2f782cea57735b42c5852b01a6063c95d80f71fc63124438941502f2051427f84fb0c2a151c9af81e6989316544358f57289e0a3c7da86df0c2a13fc6248f059e0a07e40fd8ea69e0b3a340fe8f04a89f4eb41a091cf9c7a36d46cd8e4d239e392a999c16f1ece4b4a624d43718922fb48bb8be4a5774ccc03881e5231a16cc1478707257518be31781e8a89b178c2f382c8a8972aac5648ac7159e15548d7502b8b160acca2584670a56118422786cf0896111418d8317033a060481580f901ea40c427f544b8706162ca1dc19d01f2096a815c7ad0ad6465400e813528750b8e81582e2a8932e142838b86a88f154ca22c54f1771510e7c8877095172a2c54d825d1589499602a926493eb15442a789f4a88315448d7543f803e50f68d887809893312462a8c4f26ba2f6a539ca7b14fa46bc53952318ae248c2249c291067a0a4c249543ba06e05caa1cd2b725a60b2a8cac7ad286615ac8ca8780a86f472ca1ac36306b62dfaa19c7ad206a15ac2a55431a1e213e2a17c145284d22963a888a4a85b3f3c16741798ae61f240bc51a38a32294288dcbf51866197461251138522444a414c5ed1051338e2b991a302f131f638282c88baf1bf42eb4ad58aa6154456a4ab7a29a130416284be9527006c00c80fa8963446c52844a9896212a253bca77152609ec1328ce295272adc1318a9294ef29dc62d826918f950ae19082cea85317ac1d745098e32142294ec5eb2539331620f8cc49f533ea40bd54278ae6468c0bd541fa83e143c28a8bb0a5d3011c97451238eca0a3c89154258ade1642a11c1810259508658a851916414996027805324c9507e5e08507176d507619082c8a833087492e86c09853154c2a88c28a67f154c9894d3f8172470c11c933e84b7508412d4abd8aa6154469f4abb95762b0455493f31579470e95b83409967211c2c94c59a3862b6c28c8ac8989708540dc8f9b08b614ec053817284b73164a0c825b189531666598c5904e22a42a0dc5bd0b661c1aa0acb050a2a2bf29dac6210eb94ece19d86129ed748941a38f6aa71b))))) (q (q (q (ReplayFast.packedGroup 6 0x1d9c1c885f30b8d429644c91111cc541ae2d087aaa05b475c720502ba3ae38c27ebd1d71c993eae71f8e2d07aa36727d4c5cf0b9a38ca049c06b008e080c0494f9f8caa2b827bdc5cf07a641327acc4970bb21bda31ec4cd0c061c9a15cc2b90c793c7e21393a69d070d5c2a98e829e3314542a792429dd31a2c7fa4edd81aa3b72771c34d0cae2b8276ec5730aa6487276dc57315c13b6618293a69daf10447eb4ed5806e17541d14ecf880647ba766c03703fe17f48358fae9d6701a48654e9b9d363acc7524ec780d2454a0b4c113030205a275dc2a5054e3ba2759cf1d07be3caa74dce9b1d620f547914e9b87a20f6474d488f82023b7a431c41f0076223c4314eaf846206aa756c2312401227644e81ae9d573d0424f8ee2989315c462491729d5315cc2c98ff324913a8e2a2853b097d3a865da8bc70a262e6a610c57118413a7619b83849d1b156c28f8f589d0f46fc33e876921c13a0e1a39243246221ac43a8f570f8e39fe989874706f922b64569312883b145437685590ebe12142b7917d10d221ac4278f5709421dc43b68329083a14d273ec293273e490273cc7a70efd35be24888268f2b0dd43ca4d458b2a109c9ea4d3f9fe6165269dc665214934d633a86ff0f01340e1b190d499ef0d0c9e94cf58ade143c2c84779a6c61de2677c36124610b66973853d05b13386367920e85c3017c17041f783ee485266ec03523a932d601e920884ab03c412a4c958d564c12647c3632469307e2b59256982315e48d04c0d86ba40b2570c5531f3d2b7e96992b705992b36237802692a70d844a94ac78ae2307c2c8407789d201da555c35706a60d446704a77960a143c57f4a738a32434a538c34d0ee1295e2b8857317dd1a7e34f89e70a0e279234fc50d0a26280a254cef11821089e2b885730ade30d2013c6c9004d041e06a92d481bf15c42b98a6e814f035497140278b16037c01390ff0da2041c113925f042a49ac0dc846108ce14ac29492850aca121c09f857f014e32cc8e3845b10f61b6c541422781be162c0ce8381004e43fc083846108ce1b3c2958529250a1594243813f0afe32cc8e387050dfa089c1d79331078e498c9b94227a7024ea419d828f15bd009e3648107004e2aac81784a90da2119c2308acd18be0bb4113813f133a4a12113c2b3020e037c013846108ce1b3c36884a915561e9c1c086c9205e2b3492f86b7289e35b41138f050b2a21a4463869f02da4b3c56b8a5714e51a7e62f925f02e629dc147933126363c1434f8a7094ef2b1c7b1469f9e0a0b2c14781e30d3e17dc0c38e971d4e323c53b4acda4be457a564c57f09f52b1e93192aa85db14fc176407780ee0f32544cfa90b252a0e30b85c6804f1b2401381070aca04fc942846708c2267429f8545090e22dc22d499d89861304382804f07651a7e606899d01aa50da013c6c9004d111e1b18ff4804f12a401384670d9e1b44113c2b314fa037ca0a8107283e15fc23091c70ae6162c0ce83810f4e35b42c9886910d63d5c92a85452332116c1e3822715c20cec34f825924d60792113d41f14fa495424685470a72111c0b9821524d60ae499985c7044e0d0253ecbd70a322e82223cf530ae6507ca1088a51f2a457c1478889236a2f6499981730596184c29c86e709fa1dc40a2832502f5009e254846708c2513c36886cf01be041c159858b033a0e042ca87a710d635b47ab8a7d042a49ac0dc8447004e2a243ee8ac9159a2a0c56386ed0ee9323e7468ea70ea23ab2013cad7004e4ea405380d108b600a405291b50a8615fc95c92ab068205842e3828f0c2a323c7558e971d4e3abc74e8e7f1d0609441e98cee991f061c08194371819111e1c984470882185c34f8ae115ae3b32570c171270529f62ca88691ada3c1453e8a7315ae4eb49d4833b15bf09640f04a7d851e4eb456b8a5794fa222452b4ad7992a39fc0828eba957710f494e469f86760a4c34f4aaf9f6e13e2555c0df243d29ee2a8854f191d12a625480df8d92037a53bc5cf07a618947508ea31cfa21fc32286c1912244ba34bd26507610ebe2e382210d810b6615f8eb281bf037c159858b08ce0b647678a790a550b6606f82b30b160b6453c8ece85b3063c233810708c2037c16c944f075e1b4492f932f0d2e29dc3eec1870a110ebe06f858b05661eb42b586710f023dec998810705b2119c9318fab131d0b7e2a78b1885b3037c2c582b30f5a19c481a8467020e161c23091c705fa32d422d840b0a7610643c0930d0dce1c0416083af04860cdc89581450fba46ec9a088710b2a21a4435886d10ea231c40587c50f8e0b642a8854f1ad635bc7788d3485b321c416f82d9157629441ab91af21aa2aba16cc57110e20b6453d45099d2e34ec75342d98ec20d5c134837d064e0ca416c87bd19ba121466f42df8e7621c467a82df04d22aac56f8ab515c229442848ad685bf34b46a782df1a8933d66818d0b19c24fcc67e4cb581be162c15987ad08ce041c2b5930d131d32cea1684c681bf037c2c582b31e31325608081031cf1312e2a2853b0985037e36780de989332cc4674c21a45e164a60fd10710d12f862c8885309b126162b891728ef33edc88190f681bf063c3bc80df020e0acc2c58984931f3e6c91b88b6930b1eb481a86d1042a06e493586c908c2161c2b587810df60b149dc81731896) (ReplayFast.packedGroup 6 0xcf42a38dbb1b9a3b36051816d226536d63a8862d1102221c7cb87d101fe358c6e88dab82da36aa6b1c05d20e513766b184dd1b17040c35f92089ac7040c90a44dd81fa04140818fc51a6213742258dc09a63112c6e644dd806e1d4431688811f2e47e484b841b1b6a40dc6e340878e3a06f40db85f10bda185c0b4820f040208140f580871ac613746984d6383d60814100820f0e3a17b42f881690c2e021c0db85c9006e1d8c72d8e571bde017404187cd1f2e0e8484b841b1c960fac5414d319a62355e6f4805d1d9a43942248e189a6313948f587d1110e439406ec4491cd9021e7e280dd010e137635f86bd0892398206ec0371cb6392c8fe907c810f00dc0438e1b1c261d3c06e907c810f021c3e8888724c618b20b4c169041e00c4100820503d638947068e2d0e3a17b42f88e2f1c661afc3a8862d110e1f4404381030896370a0b4c20f0062080410281eb0ed21d9c2a1833d0a8e0e442f990b920421c740e881d503ae18547218e0f1c7e391c35e81b90e9613e431688870fa2021c26e81031b6637140b680a302d204b47ee4a83973e2e4c32e8b2e8e3b1da43b38393150513963a8862d07e7221c3e891ea841f00c41008205040607ac3b487671b3a36546cc83930c2e171c2f685f11b3e368c35f87510c5a21fc44891ef1b3a367c35f85f90c8a112c8978d8c80630804102820303d600c46ce8d950bfa083c1f98d9b0eaa139443f900b0e3a365c85c86151b4a1334806471d840600c41f98d9b041e08146ce82011b2a1d541dc853d0a8e0e64204871d0be2368c25f89e9892e355a38ec203006208146ce85fd03d60fcc6cd82011b2a1d5487e8d8f00a20ee41cc84090b9e3e0410784e510fe402c4328d9100ea22047cb838b0ed21d9c3b28da71f5e367c6c589eb1ac627a481085c71b42075430a86451a621c746d24d8b9b3636742fe81eb0eaa139443f900b10ca364487e8d8f02420ee41cc84090b9e1b246d090a110c636346c580a313da00b27d7c6cf0ed21d8c9d0867d047e106c6c5803b23f13e060f58203006208146ce820f040236541f98d9b0eaa139443f900b0bfa1da43b186b70d7e367c2f6867d274e106c6cb8f8121dd13968268f7b0c5a17249d38d9687e7083c1028203006236742fe82011b2a07ac3b283f3107e221c44c91111b3e368c6708da687e700c410181b91b2e083c1028d9d0bfa08046ca81eb0ece1d8c1f984e50ea2368c6d3940d0e0e0b148df84951b1e1adc7e544e58ece1da41f98203006208146ce820f0372365c2728d910b9e3ebc7f585c7005643bc03190951b193fae0e881d50c22368485081691b193ebe0f584cb077513961078205040600c46ce806521dd0fce1028203006236740dc8d97041e17f41008d9503d616cc2f685f1037a06ec6d190a50ea222047cb80ff1b1e4ebc2fe80651f824b8c6c841b984020cf41fb81b8841f081410180311b3a080419e83cf07a60f5c6cb8d9b03730fcc1074031877208041028203067a06e401883cf07b23eac1078e4b07e712d425b82cb209500c610281b90402385402f84e52172185472e8feb10821f4c7d780311b6e0fcc72591f1092a4b9a7f5c4e5217217dc85144e5840a06e402f8e2d006e13947d7c1eb0109139602f87cb201613948578e5c89cb017c9dc84cb0a010efe8638084837307ac3b487670bfa0f6c0dc83910be642e48108615077e499488884e50eaa1d2c72992571ce513963b4876309ca18b435b8feb240a39821dfc1b9217218543b487670be60e4481083db0bfa017c10081eb1c32387435e924121d906e61ed85fd00be08040f59083077e383470d91fb037206cc7668faf0d6e4aec7104ecd806e22044438f970fa247e4041841b01fa04140818daf206e37021dfd083077e485c1ed805f1d9a1adc95d8e74a42f017c0f587670ec617c483987cd1f2e1c1c24a9372a3f71d9c3b1940c877f420c71983db0bfa017c0f583bf108220fc3e98887010a137444c80331b6238bc6eb82c5242d1d063b387650c2a0be43a0508387b617f402f820103d6420c8fd8e0ca10707ac10083db0bfa017c17090832469479e1ed85fd23cd4ee63b38765277148d62fe8faf22221adc91a53b98c2a1cda9dac051095d4ebe10181eb217242146cb53a987a603fa9d3c7690ec61adc35f92051b3d4e963a79000a70738cc3a78e2aa6e7173c1f0909aa6c33894999c4491c61412e82591d980aa0cfc8ec530d8ece1d8c160940ca60b0e0c81a51d987e6476412252e7886a1692971c49520794b5638a8e76a5771d8c3b2906aa5730f54724529d8da246fa935c6d11b4d49961ed805f21c5498e3aa87511ca1495e2f987670ec6483a920c7630e86434c70d84b5283548d670991bf1c4148be3b18765241a434a8e6c0310b96473290ac44b1b91483e25a8706a413112c6e551ef88923682839c3e120e547561ed83e11c49473e2e586b90c49470672583db1b350f5671d83d51b4d46fe3b187652419468e8d18d9b1c7a0f5471551a3a346365c1ec8e24a3470f441ef8d98a3431d9c3b29360a32b384c1eb8e0ea2eb12e4383511b892a1492889ce210e9639da883c4491c9d341e3a487551c39334e6698d0704ba3522881d10307a60f5c71551039c7a0f74712437b86f6091287fd1d71cc543862d09034821f043c43e50d38e961d2470950b98ed2)) (q (ReplayFast.packedGroup 6 0x191444c81fb110221fc80588611bd6044c6cb91e31312481c65847b58ec61d941c185a10f5d002e95d800a895f011c71585cf0c060a1c29e8547013212fc72887430c46220443f8f9720164ea44308ddb095e37b2089c0470806419a005c00b0c06027c1438e5f1ce238ec2e781131cd6181c35f862310fe402c22890ef00c6373a303c713073e4c3488941138b9e0a1c00487690ec6433c2f6867d274236f420d822b00760e8441887d7016211446e7400b82261af404f800b0b66044c95d8e55050e0024303930d0f6a3584656840326cd181e301809f050e00243038fa91ac232b4311840311024d9c7cb800711bb39d471d93a91bc9001e028800691a7385c0ff8d9e8d1b229458f4211808e100c8a54113813e234c725400b813e1da43b382110016171c089868d11a746fc72f47b58e2648bc889468da61a002404f82870d1a100c35e89ea82271d9c3b485c722c2027c089809f0c0e1af4515468d914a1af44c341138c0e002400f81c9053a0a1c3b487631c5a396c36a87bf1bba0afc3468d9d0226395c867867d1b6e229408288dd13011a3620180948227002403d86bb114a261a005c5ed00161aec04f86bd1cad002e04f82110be2181c2f685c90c060a1c004800b1cae38bc7318623110221fc7cb900b275221848508ddf1be2372c090806f022642548a284cb23c6367a005c645013e08442f886070b92180c1c58287001646fc3b18d61145236242908d7b1cbe39d4375906c8c0f46fc1cfce5f0e8639d2005c5f10b92084404f828700121d8c3b2800b241a397a005c6450c060e2c311887f2016224443090a100161ed436a8df31b9a01bc1cf871b0d1a092c0f2439f9ab6478c2018da28017180c311887f2016002c87742118c061c4c04f83b907160a1c2a185471c9638ac27c85cf042217b42f88e4d1ca21ae432286d50e86188c4408a29106908462e7828700121da42a487670a8614f43b187650a8e171c1088e4d219e19f491c841b00761af41d08a2f14363e5c38a913084231ae432288d3145e286c38a871b20d9027e30384010422179c14380090ed21d9c29e85471b92181425f839f1c56394464d8ddb013e384c3a381f91316338264dc60300be1d9424f80ff105a402c43083c11bda3e0464e871519350e7e30384011b9208442a183b90a8e1c4c27c82870012133480c883b107a3e5c7c68ca3073e1d1484b90c91c1a027c6eb439f801208446e485430772181c20085470e2613e42f38605099a328c80c883b1f2e0a1c7198e1b073e027c24c8de099471d340fc8ca2873f00dc76a839f1aae106c6da4faf892e35d27c0c1f91fda384a766c7670a861d942a388a69b93181c200854707721d9c2a18765114e179c004860b0c761b4473b4d578a8e14f425f8543077213e47318e2f1c9a355c001460580121d9c3b1862b0c09338630585c68c0f182c2f382870ed21d9c49185c68423179c10884579b6a1b3422e80090c81084630385e7077200242a48543080a084422b87e125d2116a3f0c33f19c1181e2f383b90012150c29e85471b2e49ac3f08da30c8218ec2008607097e366c27c8da51aaf125c3a284cd1ae91f862f380090ece1d8c315916d0c0b1a643834287879e05a43f08d57050e3f3c8d18605253a0f526dac7690ec61b3433e46058fc20f3c1438fcf02d2355c8d1929d1c91115e3028456850f355c1e780090c8236d41438d5700120f3c32087e102d21b4495c4db58012152429e8db5229a1b3421f4db5867e19cc1224d579aae1f840b48fab1b3a38fc1ec874b2381362e8ea8d9907a6365a6abc1690fc2355c6cc83d707a6366c3a58d969aaf05a41f083db07c638943a58e3c99c3045c12247e1879e0024229474b801247648a6465f8a864dc2272c74b0e8638349868e3287e7191435c865e854717c438e420f9c563ea47178ce11c7506e6004809482d30024098c33f06723eec8af4087898e0a7a018c2a300120ce419e8f95239222da004c33f06720cf41018205040200241e780310c2e22dc85c813102d236741ef80871c9505a61e788b70c2e0cfc19c833d07c20f740438d9a82630f3c45b8617067e0ce419e8d971c5a0f8c71580879f7601dc27392028063002401882050406366471f83e307c238f40dc8e24801300c4100820503d6083c0438e0f1c7e002409881690be213947224169826200240b482050062021c71f82011c1e083c0f587e11c860fcc87247e18ed21d9c81084dd11ea11a44f544dd8d923922214c16d1bb104c60048031010e081471f87690ece1d8c35b86bf0d7a390472185ed0cfa4784231845d11c900260188087040a38fc10787690ec604146d980090d6e1afc72085ed23fd00260438031041e04146d982051c7e08047078169040607ac3b387630852002492f81310c5a22047cb9373092a1c3c0b68e45093e3762098c7670ec61d44a068e448013021c018820f020a36cc02681031b8a03f40b482051c7e173c01b81eb039640dc14e816d083637641d08833106e1f843e98131001241ca214c0870062083c0828db3009a040c6e280fd02d2081471f85cf0402383c01b81eb0be206dc72290370ea2106c214862c810f05a41078201040a07ac19e85470726185c03c871d0bda17c40db81bd010e13746ab8105020636dc7668dc89aaf0e4c6c5810502063e046da8d569f03) (q (ReplayFast.packedGroup 6 0x24c0328dee8127125c28283b90a86151c0a284cf09f62ec2002c0010a0a151c29e84bf008e0a1c004833f067217f47d480051c66083c4328df3012600140a7420f850e20ec7cb91591bc2044c0a7c1fb1c35044e0048007057e044c2f687e10389019602380090017046c890400580021d3c2fe85050a8e14f425f8287001200140058865107a200c0328497093638d46eb86d50c7a0b4416a93431c1a16cc0034065899e150c1dc85050a8e13e46ba400b8a860ee400085050a8e14f425f800509f21d3c0238009067e0ce400580931bea1334032409380d64484174811127224a42032c7631b0e35d437a84970936349c15f8dd68017000428285470a7a12fc002874f03f6150c1dc85050a8e13e470e8e0d099a3eba002c5fd00020a1c00491091f6e00144328092800b002430a934305a2151c1dc8543000214147db84fb22121c4c3a782870ec61d9441d883d1f2e1f9c7c6814f00ca083c24b907d000a002a107c1fb1c19053e0048fb72212024e0fd8de88017133c6bc851b1aee053c2a98ea88003002400584530002083c0498e2b1c2607ec70987511ca63edc8408dec8127083c0008453050e024c2018283077e369c71085fd222221fc80583c11c750efe14180930806114c04f93668507024c2018001041e114c005809f050e00242cd85cd0bfa1d8c3b287ab206a1adc2398379114a189c43f82830ea2479c6ca42838bfa189c44188090ec61d946538c93196232bc2a985710a6233bc1414093841e002c14387630eca0efc2cd80931abe359c6b285fd0aa615c42c6886910d6231c7ab87870f0a0c941b087730d72191444f907681271d943b18009050e0e2c0058001041e17f41df859b0b1e114c04f87510f56024c706458f8b9a25fc6458c8d190e154c2b8858d10d221ac4638f570f0e1e1419287730d72191431388810dd232221dfc453013e0efc4c59366877f083c00084531c421d4471d859d0b9a17f4373800b050e00243b187650c52322c6468c87110221fc2a98cef24623e5c8058c5b06ba23741e08c7500a2369c08d81d901210846429858e841f002c04f8e5d1c9638b422980090ece1d9410785b30e6e132c2758def077e08446ce43bf80ca0a1c01b8a29077d083e005809f1cba114c72580090ed21d9c30a85c71452241a000c00b013e00047258e5b1cba1d8c2f887670e0e0a1c3b48615131100063b280010b9e172c1074001801222bc440887f110e3e5c80587d11936000471983c10422368a1e0c5fd22b50006805800b050e00242f8862b0782000471a8dd714b2100c6cb805f21d529663b4876713022962000c5f1050e1d9c3b18707092a0e8c00090ee915f22bc64dce510c0b17c430248af8bfa114c14380090ece1d8c45785f10c560f0431386b7237e1c1c24a8e3b1bca00fc1d188370fa6326c1088da69937017c83943c1801218ac2f885fd08a6002c14387670ec607ec70e8e0d1baa00fc3838495074620b4805913f277237a42658065078126269dc85c70a42248a457c2871c3607ec31386b7237e39d2229c4530016181c73b859b2609181e30a87670eca0bac39c44af880611e63f0809688a7002c72983b91d990a7e6458c830dea319a089c047057e4a640a1400b813e0ee400586b7115e044c14f8e4b095e102214fc113115e002c35b8603013e0a1c004930d0806114c14f8d9d1b46173c3a18623110221fc7cb900b275221846c78d911936001a14fc00b115e044c2298603013e0a1c0048479000e17242f6829f1af6220443f8f972016426c4308495276a37c48e68daa853f002400385ed0b9200dc1438e57053e37bc430883b1f2e0e8420f84e582da36da23cc00b115e044c229930d08f2180c04f82870a7a151c26384e51cb6377407f882d2016478c265852689cb017c30182870b9e438c6bd4453850e4c3404f8e2d1f52180c35b84e50c4621fc80588611bd6100c6cb91e3099611e429e8547053e131c293429f80123272089c8af00161adc301809f050e002429e854713124c342298e2d09ca3ea4311887f201621846f581131b2e478c651829e88a74c3435b8603013e0a1c00484530226181c2e78cad092a4ed46ad8da31af621fc8058d569af71adc14381fd0c4d355e3018d569ab712542e786b70c061d0c24f862310fe402c6c78d57a3c60a7e265829e995b027c35b845300124c34143853d0a8e326c00384c71729326e0048c9a8c0f027c35b845300124c34143853d0a8e396c3038b951947131c64ec007193716cc3494607892a127c9da8ddc88a71c4c1dc85430a8e140c22990911cbd114e2a182870e26151c1dc85030c0600242e786070c46220443f8f9720162184229859d22364dca303d0910c0d114e2298d90931322bc00586b70e26027c1dc82870012150c2a38e4b09f212bc6cd89891bda13540fe8c849313002c35b809f1c9622bc2578d9b050e00240fe854307721c4c2a384f90eca3234642872305d231d2457c00b0d6e180c04f83b9050e00244c48c9b1c96384c86985cf0c4621fc80588611bda22bc0fd8e4b21a63222457c00908fa22bc2044c9b8012002c64d828708ce2c5264dc09f1453262c45240938b9e0a1c36786c91c2e229470c8863080636bc08b80929317002410849899c1a38ec04f8e2d09ca38ac005860307160a1c00487650d9e1b247178e310b96) (ReplayFast.packedGroup 6 0x1ff2019c64727b219f2005c0410745002611881ed2011000600480010be6453419f805b0002002c0198047001215dc16090b907f2044c00083f90066011c85c874d0eaa053a019c00100ca0f94042807b0066011c00480010aee002c31590b90be601541438fd9053a125459081ff1b1e366404986151b4901ee00090b90be601ec38e860b1c7d01ee0048001229a0cfc0b4807b0b4905a60198047001200042bb800b0c5642e414e8287092a01941fc8ddd0126053a019c009000215dc00582c121720214019860b1c2902160048001229a0fec8eb847880670024000857700160b042f980330e3a383a019c009001618ac0008577058237546ca8033008e17cc1c882870ed21d9c02f81691c3a40643dd8841107e12543e988870b4a021421988d3204241dc70c41698002185485c414f8c2a3972089ce150c2a341a058ce210eaa397a023c009000245340588009001618ac0238ddb000215dc1608e13217217dc1438fcf07f60fe41f28d9b1c9638f401981ff00be423a058c33f00f710d47d9400b80120004023800b0be6001c29e8547098601547ec400b8002002c02a85f31fb1002e0238001217200242bb829d050e125403283fb07f20f9403d8d951c2a384c70d8e0f0e9e173402f800b0c2a387204cc8651bd102263a8808880f7000485c861500f5022607f8e5080f7000403283e507f20fec004804700f600c44528b2080f7150c2a384f91cb6392c71f8e5d0ea613345e04065801200042f9914d067e016e8fa837a808f1d2c0004031a1a6341c729400b8daa424c44d86f68003002c000800902d238fc2f3860b1c921b4431d400b800201949b080650062002c35f8001050e002429e854700b6011c6cc8e431c1e262c71e875503f618b44408f970b3237643158e45097e125c26e8c9880b7016c023c04723dd016e986800b0b9600041438d991c8a02647cb8881131638f43a786230bf64424723403180ca1864000828700f600c4721805b01124c3405884dd237e3922058ce450a7a151c71e8409097e125c26e8d548113000403d8e430c321374004868c80b71afc005403180ca002c143800900624c342248e6d00b61adc3da8e7080b7172c7ca82d105d639bc2fd87430daa188c893887f1c9e02241f58727099622da018c05b07d600c202dc39300f6019430c800b050e00243b48767114a02c42fb85fb0b8e17c435f81131f2e053c31688870fa2016c7298d631f6e37b20a7c0ff1c261d4464d41138c3201ec452828700121f34440862d1e0e3edc07f8d631bd903fe3a787551c3502c630c807b114a002c2e5828701623e5c44090a88163186403d88a50016172c14386bf0c4e221c3e8910700b700dc84b805b054634c2023c04700da0fbc0dc4065801204c400585cb00020a1c71288631b66019487288811f2e02c46cc8ed5092a0a1c0898e4501fe10a2089c7670ec617c438340b1800238941438009022e01ac7678e3d016216643158dd88163389472280ff0992376204cc0011c4a002c3288287001214f42a380991c8a03fc6ec8113057e12fc25781c480cb000400582870b9638944318db3001207f41fa8d9880170004143800902d2389472085ed029e38fc1078d99008e072414e80b11c861af400581fb1c1e442404c82bf1c8e39146ec874300c9002e00490cf1b6600ec0a78e3f0162390c14390e511023e5c8fc841b00161b3c72440b18012083c6cc88290456433c6d9803b029e38fc14387630eca1b14005841b23f220c43eb80b11b8a044497484710f563922107c009029e38fc2f682870ece07f410790e51c861b1400591e108ba2602107c009219e36cc14390dc829f17b422b409fa0fa3dfc9d240658b9e03fc3df8f970b5644c2005c7690ec64fda002c3610aa648c2000c0010a0a18140a785fd000a0004282809f07720a1c00487670a7a1d8c3b28547097e3ea410793831c6618a443f8885201620644328deb0016126c6eb80650812365c14f901923c60a7415f8e350996383452c83130b6622f2005c5050a8e14f425f82870012320c20480470015083e00085050a8e14f425f814f0bfa001404f83b9050e0024170820f0506320c204804702260efc433874f110221fc87e8f97201641f4432803b1ba236a408b9120877f17f43b187651bc216647e5882d0d6e402c73a87ab10ca11ec8908df28507125c24c8da302263782107c14f000a000417085fd050e083c24b8e1b1b461d5403290011be621fc8058864841f053c00085050a8e14f425f8005013e0ee414380091906102403285fd0a0a0ee42a1854709f6325c2678de90eaa3f04842414f800a0004282809f07720a1c00485430a7a151c716814f097e396c24b8c830812019427d8def099e325a0a7c0010a0a1812002c0010a0a027c1dc8009000a10240a78e2d1b3a083c31586991f863772107c20f013e053c7168005000214141dc8409050e14f42a384bf13d2396a107c09f029e000428286051cb61d4c3a28e150c0e39720a7c0010a0a0ee43b385430eca151c0a7874f0e9218144538e72829f00140a781fd1b2d053e04f80010a0a001400487670ec622940a785f10c560b0434c870e829f000428285470a7a12fc04f80050772102414389e903fa368a002c0010a0a18140024093899a1f7c8f840058002141404f853d0a8e12fc0028e2d1cb6)))) (q (q (ReplayFast.packedGroup 6 0x19f426e89350fbe1e445158a1b083a27e23efca2124ee26d23c8c4dd126a0b044d98809106111c64d5885311d9016e26e89350eca0c4c2dc85c507221e3c22686b31ece148c2b2816f123e1c1c02d87911e463aac23847918f221f7c1408a2a90a70b04509479190521454476405b8eca13743c7844d1ece05c42b28451126a0c4c07e811b031a20a43ef805a8f1f1e3c29187b280b71d9418985c30b720e4476f8f231d623b444468f3b00b61eec291867c80b70e44791803707263cac189802b004a16043c881611e86016c777483d920646244a448398b8616e433e84dd126a25c44ba896512f225a432a8830906f159482f48318a2a3b4a414c9ed08d223e215fc2bf09f51f6639b87d8901326a432a89b490070d1c8c140c5872a0e440628569087e194457047e186261f6623489228e4f15347b3455f8e4e1d942af85850f75157e3df87651146157c3f04737879e1cda2afc7650b16157c2c284671ece27b42b287368abf162c1c98395072e1f642c487850aca1a8422d846705660604295831309f627bc2af89bc8fb31f6440146e986ea1ba23ecc7d907260e542c286a108b6034c9bb48038fb20e4c0128395005225e42c286a108b611bc23382b301f625844ab90db0a321ff618586ef0e2622b23f0c53723260e4c012839500521f823fcc42706f91f9e15992e48fc31a8422d846f245203ea3efc51512591f662378393004a0e5401485850d42116c233923f08c2274c4ea83130aa214143ec80fb12be3e742b9879d056616344ee89df13763ce443547d98b0a1a8491f846713a60c4c282846113aa1544914879d056627744ef89bb0faf11e441547bf8aa615444ff47bb8ad23d9a3dad2ef0709188e3d3882f233a19c42b581970c4605cc8cd85bf004a1ed49d5838506ca1efc3eb87bb099218dc9a947d78f4e20bc0cb856b0c4605cc29184b90afe149a3e0cad1235d1efe3df90c106251efe472899104be269a3dac7a7105e15ac0cb86230f6a05ca3ddc6cd23bd1ed62dc85c5216e0c4c23389228f1b030c7b747858eca4a02378c6f11ec91d3e338877a8e971d9445147378a560c4a2d5c395072219cc2d547278b0a148a37bc5630dd71e9c7c246e98d46096234fc67124b51a663d3884a8d1b3d6c8e246578ad203140b9462b81863da22ecc3570bb1188e00f80291cf21e9c88e80d08c0b0e441cb8f508c0715ac08c81728bcf0c5489e45d986864f449ea42dd85160c0438c82dc8a471d8c2b58f66893b05bc773447191da26ac13489d685970a3c18a82ca870f0d8456341b19ece11c43b187650b7e1714302849503621cdc2938e77070e1bb451a871514410e1e3b285c50b7e1cdc73b83931c9200ac0128a1f09aa37dc0c881608363132c000833d0c0a1254015801f072238ec24f8de502860b242f384710bb20e4c72487630b7e00941cb8623079e127451886eb0c0e140c73b860305d206c441d91e31b4e081c0f341b1872238ec0008e0b0082067c3b185c30b720e1c7cb8fc9106a45ac0d88653083608ac3418e6a893b148c000833d092a00ac00f83911c76127c6f281430592127428287630eca16fc2e286ed144e28d431587130e720c544ef863d86ae48c2315c001067a0b241c983970a0639dc7f6839e8c471d8c2f989ef0dda27b2302c471072238ec2ec8001067a18142f389c10592188c31583cf0be518ae1c88e3b0002382c02083930b7e0e5c00588370f8206bc0f586070d26140a311ca0f0eca28542df85c514061cdc96a460587220e5c263813f0c0a188c29085f31379188e3b289cb139216fc2e2873725aa2712302c0011c160e4471d85d9072639243b285bf005600942e282a71c4218141e7852100161cdc4168e77201621846fb82e902c918163b185f313de1bbc4f645f3872639241c88025003e454c1ea45e78002382c015801f053a0aac0a18de488e30e4471d8397097e11c472a45db872a0e5c73a854a8b77051438984fe8b5715a4067843e8abf154c2af89e50b3321ac2c7cf5722e1157e4f3869f284907162af81c48a1328048bb89a489bb119423d44918002380c72b8e6109c636e223dc313124510a621489f90cba267a214c6550cae264a06cc7d901b10f7e50d88f104f2266a189c3130236007c1e7802501220c4e1c883930626061c1ef842888f3124446144538056007c1c8839708f6050a214c5b907220e4c1898453030d0f7e3688e9a830f061c1ec83e307be3c6a189c31309ba1b44214847889bb0e441c98e9a895f16042a5442987260e44214849b87a20f5c74c447b8aca12fa23cc39307221422229c5bf23d10c4e2dc85bf079e0c4c1c883931d9618e475343138b7216fc1e7839308a60f441ee831288e3125c496445787260e5c8a44453872216e42df83cf1d2e0e4c74a83d70c723a62214ce9507d70f7474f42c5858a09221f2c57306b62a221e0cf1f0b290efe3228f9286f7009400f8090862718e474f42e78342068c19942c186be3b7215fc73302bd0a8e22e8922853f117447442878b7e17143c6873685070d5c1be420f9282143c49841ff925a14544a041c58eca15f47b341b985ce44020b4c6470c9609620a7c5b30b761a02089c5db008222747ac409380d6432a032c05d00c9021602f80350ff101ee2e8862680cb00d48e9405b80ba20e202ac34d0cae154c3b940478ea2) (ReplayFast.packedGroup 6 0x3c2b28f670ada05e449a85c30b72007c01486230d023e643c087a10bb6065c068818f02e615fc25c820f050e111c2ca8869118e25041ef800311fe28bc13c89a480073bc438a8003249207344ad40038e2a114c9ac80030d7626c22edc1790c4624d42408603032615fc25c831313c627c44b089ed13ce1544284c7151d510a8e00785651ece05e422e857f0a520c4c15144478b7e16e4012801f088d124649a856d0921125e7808eff0e863bea248c90b12763b8c4a2447d942a3bc44e7447187060852165c55f05950efe778837b9fe645f2086c82b0a1e22ea06ac99113c645dc4f7403f8aa62fca007c54300b60e4c1ca845b0ec61d940bc837b001e0c4c49a80d508ba26444f7803f13e103563b1837b0b8616e433f810d001e0c4c02d85f301aa12421bdc46708c2003c189876313de2644284810d0b8616e434185f313c619743c2416f800205ba0d8c45d01a905be6ff8dfb092e381a086c7630b8616e40b7867f021a10143b281790f561d8c0008543067214f402d85b90b8a369c7058e71036239ac1c281ef0e121aec18d898682df119c086c00f062600043b18765132227bc4f8810d0da21b347058111846239aa086c179126a00fe2b88ee313d5003e2a1853d0b7e00fc200929d0c7e003c0d8403f82221d8c2e185b9007e118433f403f8222106c284853d07260e541c8843f021a0dec431841b0002016c1c8803f1c6237ec71686b90462267c2398990807f000402d8393077e00fc7218dfd0d7217e40b743bf8baa000472c8e010d7645ac11883be807f00942fe85d500021afc0b7803f22ca07ac0fe8ecf1b2500fe0008037007e364c9fd8dd286f7000402d8393072239047308e031c5e395c35e81f10c0201042ee83d322c9044628485db0b861d8c2dc86830be61e3c31f811108fa11c4201837a88e300043b188a5042a11c223ec5db00b6170c3b185b90d0618fc1c186d282231d8c1c98391022211f441c89e3132219744f7463f867216fc2dc86d108020e14104863e8f1f1e143688e6a8f0b0e4471783931c82016c72b83d3092117ce00f8029021a03422edc5c30ec616e434180d5237e39aa284c54300b6471a26ec8bb0ee506c60d885da82f3167426e405b82f224d4235805a88e3260c4c6865d12f9114e8c489530f1110a60a18172872f45d416341c58abe25220bcc05b0abe05e421489e10d4a11bc4db826911fd05e60e2817900b61b2436283970abe1a142f389491fea0d8c1ae818f12b510a6342817900b61b2436283971fea0d843528910872f46743df41c580b605e42af8685038a24a44a4855102fd071602d81790abe1a140e287bf128a247c4a48571072e063c41e4397922e0d2c1c888cb119e3d5c42391710ee2163449686e70a0a114c26242cb88ce27c215fc35d1fe9071602d86c90d8a46720bcc46100b505be2e7804103e245920afc0e7272103562148a2d134619644ff405b8a12063c0cb805b057e07143b285850f7624d47b385650b72171429187070e4e1acc2848505072600ac01283970f0a1e2c3c7850302be0514238859510d63d5c0b789b512f223f406a817882df17cc792917102de0c94165942712ad1e3e2b285268f0b1d947b38565038a149c7fc80250b7e07a2238c47112d117ce47c89b3058225d2284c2bf038a1e3c284819d057e1d942c28f670aca071402d84690a55142615f81c500b61e14916856506ee3b92226c363158d0afe02d859d057e200c22685090f761202284c2bf0b8616fc22686b500b61a1422e850908ba24d428285c30b721654291867d031e3d9c3c881711edd142615f8935089a16fc2e186b500b61414342859510d221ac4638f570a4624d439385c30b7219f44148f6702e23dbc28484290ae21e241928772857f24d4401844d0b86016c34285b90ec60cfc00085f30f5e214c15f87270cfa20c22f9c93507260e442f9929d1012218e1e7837b1071202649a8809057e1202404c45d1011214e1c98e4907220f3c1bd83d48be7202422e85f3057d20263b185c30b7219f440448399b163eaa401c5c30b7e114422686b500b61a14231846908da24d428285c30b72046440181930b2a20e433e8f6f0f2120e63b18f670ac614aa401c93510061c9e39387630f7d200e28289350b2a21ac7ab8839145e27845008523100628d241cc505126a16544348393072a3fd41ae8c1106ae257c4e692370a5112762ca85930a2a15cc4ba4447811e18ec8ef405b89ba24d4189868500b6113429182bf0f7e12740c78903088e252224ec05b089a20e47b3856509ba24d429186850626170c15f87bf0b7219f41c887af1052247c1a3885308523cec24e8f27093228542b88ae090a7137449a805b089a148c18985c30b7e1ad415f88391ece05c42dc867d1edd20e626e893500b6113429186850626170c15f87bf0b7219f419f800110121ebc418ce6b1052090c214482993be05fc51a48098f7e063c22b87910b261f7e2b8857312f51e46434886b118e3d5c4a791890a1228d222bc001067e090a15fc52308ba1eec4f589ef13e20cfc00085711dc6264414fc0cf0481016e02d8197031e137449a87650b720e4c01580250b8a0e5c22686b31ece1eec29187270aca1c1c41c85730b2621a47a98471053e0afc22b429f89ba120449a83130f2220a414f88fd083a23c23c8c5c30b72)) (q (ReplayFast.packedGroup 6 0x443ff8fcd212e395417a807705f5019600181171c4200047058769067e1d9c19e80651cbe182c2e385e30bca1784a268e7507aa39ac12182a7046232f2032c3b91c42000470581171b4e07cc01a87670a860ce43b2833d0a8e0f6c2e882f91bee0bec03287cd1f92229c1d081ae85f3000470581171b4e0be488981f683bf0e5471080011c16045c6d381f3006a1da43b38543067201c40e9807900ea077c0ec8dcf031639248b084371cbe0f6c2fe8c5b218a2f8a21bce210002382c08b8da703e60cf42f185e5289a39d41ea82a718cd0e5671080011c16045c6d381f30ed21d9c2a1854700f201d47248df7072a39dc28182d509aa31dc69781d707aa0f6c8b085e51cbd0e563b387652209045e0358e21072a045c21680011c1607b429e8763067a151c1cb8e750592225c10590cb18e231bc2639014872f00043b38763067a0e5a216c0011c161d9c3b1829d054e4d1473a43978bc60e5c9a241179c420e541d0811687bf412425c82c6874300047058763053a0a9c1528e75116a379208bce5f072a0f7c8328e490bfa000470585d11c4207b43b18117202638ec02083d3035e1ffc7e48fcd1102002c1d086271132125420d86b720fe39aa08bce5f072a0f7c8328e490bfa388473a8751022d0f7e72f8e770bf6444c1ca8e2107be392408bc0011c1617440f681171f9222043128f7b0d7e38ec8eb8e6a822f000470585a7200636f46f2811721850f7e19f8339067a185c03b82fb08590e5619c83851c42000419f8e55072a0f7c2238e770e9a114c21b8e5e88a739547108e770e9a151c1ca88b70a8613f438e80011c1607b419e820b0bc651347598ebb18dd111e1ca833f0672111c1058fbb226d111e1ef83951caa0ce41c28001067e397c058843787ba38ec2248fbb23ae39c43698e6b04861aec66943df872a1c7472a83df01622e72216cfbb1f350f7e0008e0b1c4207b43b1833d0416178ca268c8b191239d43778c66872b1d9c2a187650a8e0e5445384f8872b39547248393072a38843a08e770e9a13346ae43959c9239542a1854720e237da1c9c0030ed21d9c1eb83d11cbe38ec30583918bca171a189c045200d024e0f580011c1607bc0498da685c738ec73580011c160cfc2a4853d1b7a091c21f823519890a7e243851f097d083e0b984c10986013c2f7842d076507fe1b58ebe838b0f1c87d40bf800602fc464417996262c841858b0e81f751245c440e9800617b48f040c5803a415a02dc355284d00961a18d44803f0bf4a044003800605e449a40038006141400f883703fd007e0018505003e07fc09f8604803f000c2dc85c5041e1c2400f85230ada160c2c080c5000614141c98949122e240c1a191c500b6208a001c003123e00940e280e9050224ea012c9411d06251429185870b16000c012819c81d3009446b40d58b06067202dcf53118e165c2dd91728053135473b40258fc205e449a80250a4615fc2348528804b00a406a80250eca161496c40298b0e016a012c0250a0a1f82012c00308c61efc48f846f004a24ec4a480291289009623787df12f200944b8405b80b60e4c1ca80e908b50316001891e80571f1c1b691c505fa4ef2014c355068e2b1c35d8eda804b0d1c7cf80c51251007e001891f12820c2c48b4003832e063c012829f11b6007c47a800302f224d41ca83910ad2033c3a5843f11fe19ec1b188fd0aa6323c77488de804b05e449a829f11d2154446d8003004a00a417180fb0056323c47f42e382f224d414f88e90aa2007c47a800300b60e4c1ca902f08b6237c2c2835f1dd223fa165c8690b290a8e14582e2853f000c0bc8935072a0e44151854d0aa615440c7829f0afe24a4067845d087e14a433d831313dd0a7e2a6800302f224d402d8393004a0e5422d8f670e4e3ffc000829e8547063c0bc8935054600ac3ef843710d23d4c1ef89028057016c001821d205e0d9c00f85bf005600942e287650b0a436c1a08f670a464d7c14d82cb244e079a21bc1790b2624d21efc05b000640bc06991e512910a8e00f805b0b8616fc2dc8393072a1714652845b0b0a0a8a165c5c30b7210dc33e400f86ca003a151c93b1292240c9ad8910850f15c48b341b186c23ba2047c515235d009e0618240803f05e449a855f1292000c0bc89350362065c0c782870abe1f7c2c98869118e3d4c151821d06ce21ac7ab8025003e3efc4bc89751dfa20ac4ad8957039a179c0478026854724d402d85c30b7e16e41c983950b8a329422d84670afe14a418982cb13da3dc486a89e6850f000c0bc89350b561efa0d8c1790c4505863d087b881ab05e43ec400f862a205a001c197001e15ac0bc86230b8616e406a86810f02000ca0886e71f321e8449a89f50a4615b40158025003e00a4068818f07020e0c0b9857f0b2604bc15e816107be0a1c434886b05f6231c42789411eca11f206ac00f0a4605e4001845d0afe149423d400f82f224d400780031d921cdc0c780d510d63d5c233899113de27b49b489e4801f065c0c7800302f21cdc49a8ec901aa21ac7ab800f134626444cb89a10dda06c4807400f82f224d40018ec9001e03562c9849d0ae625a2007c86b1eae003c47e82791459003e02a834d14163c9451540038546000c00785651ece05e42488179126a1efc2b6859310d63d5c233857f01aa14a418940038546) (q (ReplayFast.packedGroup 6 0x1124020844b0bd2393c6e38e4d0bf21ae4322912f11263f240044213800600046ff81f50ba21da43b385ef07da40842e38ddb1fae393c2fb861520061ae401893e680ff0f8c1ed83e11ca238f403f8e2a83ef366c6d183d707ba366403f8d9681ff384c1f18d948113022407f8e1283e71f1c9f441df8ece14f43b185470e121c2c2f784c0833f1c2c82384c082bf04741eb8116823b384c1538e50822f39141538e0e82231da43b185e10cf9027e000809f1bf2381c1548dd2813f405c15382ab1ba9024e04980170ec61d94368906a812b000470482a51bc5024e02e8001067a024c0358095013e0b1c85e80011c020cfc6db8241045e2ca204fd0a701250256049800100d6380470a82a5228e3772049c0011c0238540f6833d042a02541648e5b054e319c04981311071024e0008e010092311c118822f0125025605880011c02367401a8e1503da38fc04f805f012a38b42ee90690d2213946ee40b180020854098409f9b3a38fc41c83d90096392a04ac0010ece1d8c19e83ed0bde0b1c38440939b6e42b472b405d80ba005a043c04502e501ee35e86bf1c9e39841ee902a80cb00046ff82311fae440a02ec38321c1012e3b387630bde483a014c001009600a4701404b846208bc6dc404980020cfc12090ad08ad011e35f85d5008208c48374029846636b200bc047002e39240248e5f009601ec72a80931bca000470580651c7617741e89159105a402c0438da70932151c29e84c11fda01748848df70052354a043d0190c0e39da03dc0491cbe011c032804b012607ac00b853d0a8e182c02e9063010d019600180491cbe17943b4876719c1012e0248e5f002e011c02e80491cbe011c1048047002e39240248e5f00960e4c72a86410c160ff41ea905508fe14a2025c0491cbe011c3b2804b099608249dc8c8d25aa3222025c04b0092397c00b804700bb150c2a38fed0c0e140a025c0491cbe011c1048c848093011c303804b002e39242fe80011c1639dc0248da7006a017c1ed805d1bee218441d8841107e3f243e9888710be020c13c807a80bb01246d38e770096005c724804705d2000c1ed85fd0002382c2e886190ece0174826807b073e1af435f8e71065a39aa02ec3db0002382c02f84a71b7a00d42fe888110fe221c7e4900b0fa2217c8f18083045608c426580fd1cd6008421c84ba8093012c023833f06720124034820705d2025c833929102be4162024ce77002e39242a185471bee140c26a80171c92011c103806b190a02541e980491c75012e00081f11c15005e0008e0b002e012c0f88e5e8097005c0498de503d602c473b80470002382c29e833d0a8e18248318e75059a0aac08b8e3b098e127c68e804b1caa19042379055266e2a82025c7451a49005e023804b1caa005c02e8e5f0bca0fc202ec04b1caa005c0008e0b0ba201946f2805d1f9222043fd885b016239dc2248e71022210d404f8dbc822317ec0008e0b0ba218643b48763152a0e7c31291cf0d6e447c735409f8002382c2e8841b086639ac11a83f280cb000470585d1002e012c72a83e7096e17ac3db8e6b0836027c6de8235035a1fec42d83f300c9027e00b804b1caa12dc1de407f8bde1c7202ec0011c1600f43b38763035e32d414e90451ce9005e0258e55016239dc71d801700fe369c02e8e5f013e37dc2748406813f358c0008e0b0bba01043b187cd0fa23e5c7e48887001606bc9058495053a1c2c73a405d8002382c304905b089637dc8e88dcf00ba39ac081823123d901fe00b809f1cbe01b40008e0b089242f473884e31b79005e71d807f1cbe0f846d3861700da012c72a90bd1b7a000470580410712067c03b844b1bee373c03081111bca047404e80170ffe21ca088c047040e432a03fc0011c1638ec2ee804100963954304905b1bee027c6d3844b23a2373c73581031d5a1ffc3e88fcd00fe37942ce852b092a0e9420f816d1b79027e3048e3b008e0004705853d067a151c03682132196418c6f282cd1cea131c635404b8162150c2a3850503be04440588e77008e012c7f68e5e809700047058e3b0bba010402387670ec617ec3a483dd013e43f48008e751bca220416181211f2e2014005804b092a1dbc17141118c2e141405885430a8e04440efc4fd116d04460588e77022e397c0008e0b0ba2077c8ee88811f9207cc6d3803510be1c742f5811083e7439c02341df8162045c72f8505008e150c2a383e31b4e01b41e690e709f9045e00187690ece0e42089c70b092a002a058c607008d01962248e70808f02c472f804700ca045c6d380011c1607dc72482151f2902c602380651c42000470581171b4e07cc19e80b11caa077c73b82f51cea0b2415386d51a42044c1ec8e3b1c92179438e42f580061da43b385e319c1077e02391a08163011c05891a11ced02c60018e21085a011c032811700021da43b3833d072e0b246908d1305aa37dc30580770b8e39242f283d480cb388403291a11cee1d1c3a68e75072e3952032ce2100021d9c3b18765067a397c05887512226395473a87390c8616cc1ef404780ca392445b81df1cbe011c058911309ce3952023c1171b4e077c72f80651c921c740008e0b1c4200d40f982d1008e39d42f78e3b07c22e720efc0651c921c7430b81df1c42000470581171b4e07cc01a8339067a178c2f28e751c76) (ReplayFast.packedGroup 6 0x419e82c90022002469090d7116e132c38e85ef0bd601e404f8053006e00e44408885110e3f247c687d1006237cc1538de88063147401e8031054e398c6d181ad012204546dd40318ec600c470d403d806a42aa01cc71d0b9218a431685f901ba0a9c35f8e16806f000426587631c06381c018851d1086221c35f862c80631bd45cf402f802200bc2a385490002150c29e8fe9006e01740498031001200e438984f91ab900e60018011005e151c2a480010a8614f47f480370126017401880090ed21d9c70486150b8e17241dd40378002132c26684cf1c121d046f3402f8006017404980310016002400087690ece150c3b2833d0a8e174401785ef07da171c16385f70c2a18a427c88811f9200dc6338d231a3e06bc0ea803d1a221c8c6f140378006024c2e8805d006200243b38769001600bc2f785c707da18540088037007213341dd40399c1e0a946ec4037812a3872017c0030126174402e80310022002c00480010ed21d9c2a18765067a151c164802f0bd6171c2fb86150c5213e443f8d5d1912359c690900b0aea075408b88651a6613341ae82a2805f000419e805d0592024c0188009005e385c73182a71a4100be02e80930ba200c4008800b001200bc08b809f0bfa4134029888110fe221c7e4900b0fa206b4432803702da36ba01bc003054e33746dd8df31b4601d4090802d016a0242017c001067a017416480090462115c65e401180160024049805d000215242a1853d0a8e37fc70985d103ea00bc71e8031209a22047e490031bb60fb4728811d002206ac01c9239215a00da017c093000237fc02e800b00120cf438e85ef0592022408e8d2080170024049805d000200bc6ff8e131c5607d4005871d008222048729106808300046ff80411c2607d42e88fc9240206bc023811c801700046ff8e1303ea17443b387631c7a00c41ff904d053a04744408f971f92002c90084950e1e011e2f4803784623932017c0090126017401780370ba200c40238e0d1c4a07d42fe904d110221fc4438fc920161f44801886519ba375c6f58d97008a01d404885a7022a36c2023c03100ca383c0f885fd0ba20b8482690fd1b2a220443f8dd5008e402c04c40318ece150c3b28547114e00c2032c5d10ece150c3b285470eaa07d440d806500f60b84722807f008217443b387631f2e3f240059201035e125414e870f0bd208c4720407b8ba21d8c6cc8da307fe413414e88811f2e044a032c1f50ba21d9c2a187650a8e019403d807f910247744538e4680f7206c72280410ece1d8c7cb8fc9001645ac90081af092a106c115829d0e1e17a45418e4080cb01ac0fa84f510361d542e887670a7a1d8c2a383ff209a0a744408f97001612548a38de1033e1c3c2f4807e808f04840228804806f00042a485430a7a151c6fd8fe90bfa00046fc875503f60b8487e8d93214e374a017c0090126017400080471bf21d5401786bd08923812017c0011bf207ec6fd80790e3a18b4440887f1f2e2244032802f006e00ec6c990bb1b5901960008dfb0b920e8c0b785e91c0611242258e051b7e17e478440478012024c02e80170ed21d94032807b0162011c35b86bd1e1a3862023ce0d01fe1b2470c85f90d9e011c70b40ff83e21da43b28f0d19e2386412885f909c637040848dae81630cfc19c8fba80f718640584065812607d43aa871d0b92002402e80170ec61d94032807b008203fc0d78fc91102046c31640ff8126002402e871d0eaa1864032807b116e005c000829d01fe17d409886cf1ac104c63b1876502371adc83540ff808207d43aa84cb0b921d8c3b2870b092a0e8c4198f971f1a220428d862d0b161adc3d5407f9bbe378c2fd804680f7000419f8e330bd208d41188243165d0196000833d0dce0a9c1648b5c8013024c30c805d002e000419f8339067a002437382c901fe019488184490e3a112c2fa86cf00fe0f8c1ee8d971bf64ccc6e182a71f7601ec1288cd880ff440c22480ff00121b9c04485cd000237fc7158e4f03ea0f8402085f91b3600447e4888100f61892032c01700ba024c07f80090dce0224000833d0592173403f8dff03ea0474032871d0bd6393402482311981019630c8e3d0bfa47047eb80651f92220435f862480cb38f430c91c1000237fc03281aa80ff03fc00486e70112000419e82c90b9a0f8c1eb807f1bfa057c6cc81f523ae390408d8e430bf2473c4408fc91d5d046e0008dfd0d92012411886bf197d01fe1f1811b00f2112403f8da082371c742f5807907c6046c03f8d9e823717e41f180ff00121b9c04480010d72191408d8d93089607d46c691cf0d8221fa08dc0ff00121b9c044813081ff384c8ca80ff07ba01b4706807f823622aa004c0091c26465470d83dd0e3a17bc706400980fe07dc00483d707ba084c0ef8233046a1c748169102846b17bc2f48e2e846743fc719421387ba0f5c109871d266617bc06e421380061da43b391031c8a390c2f7902083bf00243aa83d7000217e40ef91031c8a37f41f681f51bb2473c7e8900283bf00243aa807f03ee04c6000833f0c2e17e403586190672112c0988fbb03d64d4c4c791cf1102221444588190236451c0ef85cb0ca2493c20d83f3217a00a20efc001067a0b1c16881eb08d606741bc831103be027a004c07f03ee00046ff8e510ba2084c8818e2b0e3a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xa5c0fc449b800226ba146c56305190f361ad83cc87b30f6424d43e38f3a0f8a196c58306590f5e1ba83d6853f156c14f45bf8ace34d204cc337013116ee334927c8b73000470545ab8ec64c022d3c36d220112ee01084ba8b3f0dd483d420da8521a5a089c113041905be1b8816e8b37000494440ff86e203fa04cc33f013115f62c083110f2d15b62c0855f86d60e4a2a1c2970dc9148e243852105c10b7e2a88b170a460b7c58d43938f420e4c0b042df85be0e9428e45238aa22c5c2a78b190a3a15345908d350a4a2c947a688691ea60be49378b0d0a462c42298c79d0efd1496681851f119d148e86d86b3075e025228fc8471e9914762a98b228a37467c21b450b828a43ea27ac21d27f913a63fc8590854f1e7c15344e78ec60d02272c3750681138e92591e489bb2b340a044cf890e30e2219c34308650b0e161831c883f186c20f44b788b24a1a256c09b07860022253c57d0f45127e3899050893b0bfc24cc34724f61dc2248c55308ff0d1c185868d105511f62a9933f08f73e4467a43cd82920f32229cf572321111e2a98590886f002490844358eca4842219cf4f27a910b62b58172883f0df4459875a880f15cc1a68f9e87ff3f4c4a543fd89f213ec3898145222d0fce3d88f9887e312b421f43e78e66436a1f1c66107c61e6429b8f9887c70cdc7cc853b0c9d0f7e04a8fe687bb1cbc15440e986da087412c8341052a0a5c07483db8172032401643d78d461e6a164c6fb023907e6044825880530b240fc8367070a0f5c014823f25f500a61b383d700523d74998844e87af0b241b380291eba08741eb82430382013400143d7859210e40fc82c9047e0b3c2f483db06ce00a410e92e10cfa191c1eb43db85920d9c10e92ab00524b8492e807707af032404942c980523d7c1b38f5d043a3da412081bf059207d4078939087a719ec3d542c9843a09041b38f6f0bda4aac08e8071205d07e610e802906ce05b4967834083db126c74a4139827207b40fd81f91d1107b609c8ef503fa3a1209cc1ed1d1d00a619e87630ece0004164802908ae17a4383833d00020b1c1b3833f0052090465583850ec61d9409c83d320d500a61b383850b420cf400082c702da0cf400082c702760cf400082c7026a0cf400082c90ece1d8c01492850e0d0f5605a825880530d9c19e800105920cfc2a4944d0e0a17a4014818f07aa01ac01680f101550f56000833f0eca229410a8c5318aa31346288bdb0ae245f49f2886887a7000419f845704821b0c04943d182920c0438c835b10ed0f362858d04877b3d540bd43b98cf649d21d7c2251a750e963b19210874719dc11f8003058d0e862868594873f45c41cbcf9122f90e56359902e872708d43cb43918ade08ca196c48f02a613f2188c72f0e5200ba17cc573014d0bd6208867b1eda033c22e91a91f050b8e2b8854f117645c2170c3c3159103a610e80e885a708747d180e99ede03a412042ab843a02e40789184855316043c942a78afa15743cb82350f310a96377830b11590a8e35686a7005d0a36381938b26c908d63068f990c8e00c20a6c6470c1e00ba08fc11f05a60a343f2814c8467153c2c8404f809e2aec1db85ef0f01000e0018e7c8463000ca1c421380062b7a106c003075d07de001943c83eb000c95b41df80063b020d7c003238506b60019318833f000c969417780064fc20a8c00302a105be00193ec82bf000c9fa413180064c1a08ec003273d046e0018648822f000c6744115800649a2089c00324c10426001817681ff000c74840e3800643a206ec003259502d600192be8163000c95a409f8006410a04cc00325850256001927e8127000c7ef40898006478203fc003065901ee001866280f3000c60f407780064962032c0032375017600191b28097000c8d8404980063e9a023c00322c501060018f3e8073000c810403780063fda018c003041900be00185c6805b000c01640178f560b92008c5530ae248c42c883252885002e2a9857109b90026049861900ba000401b82150022051401888a50ec6322c00b80090a0a002c069859b190e154c671818117c5002e049861900ba000401b8215005e004496b86110012002c32f40118126186402e8001006e085401780170012002c3b485490a860ce43b2833d002201c422d86c91e1900c629e803900d600c201cc05d0126002400586190002229410a8039107100fe1b085531dd100e602480170012166c282805d00021d8c3b2833d237e012c36782c9007e027c6388c73188e31b40148571086a14c4634402f802e017404980090016141430c8001067e0ce419e91bf006e229410a80391072166c364804b206a096416480d3005e027c01fc4b70a5500be3b18765031e00ba01cc003002e017404980090c32000401b8215114a14143b487670ec61d9419e8c89191632342cf8c870aa615c48d7859118ea21ac0ed8f570b8e20ac6338c7d0a5500de035853d006342f48a38172805f31c46398bdf007e31b2005c33d116e139c19c861700ee0bec0588f9a8013002400580930c3201740f588a500d64332008d13705f60782004c00300160174017871d0bde0024049808900020cf416480111a42027c02980790a8e22dc2a184fd024200b42f5816d00020cfc123825501c6331c679825f15950046049805d001600bc38e85ef0112) (ReplayFast.packedGroup 6 0xd0c1688d6f1db20df44ac83e70d8514fe311879d2326253412e895085a30634995879d05a114c64aa818d2792238414089c68a3f0c2c48a4495801a24ba16ac56b076d00563418015142e287424a89d905aa1c3a24ac683142e0b542988a230d06285c16a896b06ee147c2ba8a190fce270a00ac9470aaa0b543b285550aa61dac00a85af06ee063447b869711c61a3490888e70d7e23cc29f87e7092916be46c86970b5e11bc4b745af92e6257432f89670eca1afc9088962802b16bc00a89008b5f16bc49f464f86ee1ccc99245af8aaa15d42d782fd060a246c39983710c1e205c48a460f82b624022d7c2811ade0d1c1bc85810ed63b641be834f0b5e1ccc4e887e7137116be34185ad8f2e1e6c35087b28aeb154c3eb455f87ae1eca2aac683126514c64b5818d11dd147e16a896b0b2a21ac7ab805504d226647d289ac89b30e3c1c6816b0ae644ea26bc48f02a604d485942d58ae60b5225ac3471db112563fe88e0888f1a0c1e88a050aaa27da1e8c54f0aa227ca16ac16b071a0e3c3af85530f7a21ac223421187120e3c33786e7141a153c87a8590801b24fc108818d0d0624cc0068551124e154c4a182110996235400a86b9128e0a04298893885a323541408938842308443418933001a153c4958551124e154c4a1838b1202135c4a387a105a2245409f865703390b463418933001a154c4a182110716135c4a387a1123a0d54185834306fa147c41342118d0624cc006854f125615444938553128616fc1c4838b233a20bc42586650df2245401782111202135c4a382d10e32246c1ef860f1e5612d478e42d18d0624cc1c7838b1f1e216440a83d112361cc41ef860f1e6108463418933001a154c4a184cb2656251c35c8015831e2472006c68312660e2c1c7800d0e2600520a5c901031a2352006c68312660e2c1c7800d002b3e3c7c5886d2849003634189330ade132c00689430aea251c00a893f0e32246c49f87a1123a1a0c499832b092a0bf4185892b122a0a3c81d40158d0624cc2b7838f07164cac48092c506e2193c48d400d801a246c34189330ade0e3c1c5821109b2052416a8901031e1c7448e400d8aea1d7c34189330ade0e3c1c682d10abe1c9c3af8683126616bc00a800d071e16b41c681750296063c3f4859122762474454886b06521c743928f570e8e1dc2108c683042224ca2afc6830abe24ca2bac575127d0cc6147868312660bec1b78901071e0e34198472792020cc60b5913a86570e3c1c68591066221a419583290a691c762a98347066111ee2a9847b10551c461c4838f071a38e471b913a86630e3c1c684e9065e0cc489d45eb84ee26522afc38b071e15bc5f043b78b0a157a027c56b009e10b4029912d076e17ac2274697831e065c46c44958a9e15ac24a868307120e3c1c682330a4e21a4435884f0946128409786e702e6113c55d8e291c4e14d22bac575065e1a5a387c18f12d515d63b0838f07160e342ba871510a91bd61e480908d07066c341891c89a3134492446838d0611ac49c46c386a60d544a8468d91ee23ac32f88fa8d071adc1bc86830d191ae635c893e8d831b9c22742a786ea0a9a35fc3470ab21a421d4c3a9236d1ae61ab892f0d2f0e3c1c585750e2a4e2486a469187120e3432a882123051a360cc88d48d0724e4140891c8cff0d1c8e24663890e1ccc828465f87120e3c376855710a24892327c14909b221643fa926e89b71c641ad814909b5135e26b88571a05191e1a383551cfd18fe2c190108c5b05b49c781428a7f1614987425b836e18cc10a41f186de4a140c7818d0c5a096c0c8818f0c5a0a3c09f92850aca0dbc80d863f03e249cc29f87050dfa076c017463f8c5a063c589863f248a193c316928506de311431f86468c9f063c0c6862d250a0dbc327825b8c7e191c12d464f8c5a063451c836f051e406c0c8818f031a04fc13781f11ebe28ea0f8c767000240d42dc82cd03e21c1472f860b005d192605a818a85774a1409f82bb04720b1a29fc0a506de0a3c166804d047245340a88285098e2b3c2da853f005a08a4079818a8c8f0324314463f85d218b4942828f057632ac05c81508c5b4a1409f828f062e4bfc163800124e602943128151159d18a656781088c4f4d9438192b08c4b0a3c18b92ff03a600b2142c28f22ae0b3418b82848b0f087414a82431ede013401645178aca012426341798e2205e2271cf53118e138a169d2110822161c07c92450a96145c957848b023a0b4c9b793748c4719c43ce919c8c431564241452d871a0e3c3de44d78a5e14b438a84d68c33073c0244617860a0c045ad460996ce0bfc5c646078aa63d14778460586ae0d1c741855306fa1d343a98f211309180e2b88573185918062ca85930ae215cc6208515185917ee2a884828bf30dac2b383928bef154c4388590899b13442668eea86070c0c5c042b185160ac22f9c7230c7917be32393b68bcb427c3be45dd856648a22edc5731dc517567908d028ba305149be45cd836e496a2e5cf95155d171e2b3878081070a548c74035806a17443e587f710fe020c80482790c4d145e2448ed6803b007400c816480fb188403e85171d4d04660ec811901d10b4e0a8924482330db43b3811905a517161b6821d03b21d8c2e293c1008d17163b1836d043a3f8416945c3861613a22adc36d0676)) (q (ReplayFast.packedGroup 6 0x1c7467f8279196d1c76136825f19951c6638c8c5d04fe33fa38cc26d04ca328217bc2f70dc22892388c2f91ea621a4262c57324a50eb61d684c4877f33346648ccf198615c41df470f8f4a464a361c7650822436c2c2917f0a951afe1ba87e68d73154c2c98f9122ed1a5e666871719851a4630e830d0eb91a0e1a68396894f15cc3e482f8888f2f0c52584470d06064457f8269169a0a045df84a7178a15e413d8b1b039a2dd42678bc08d1f1b5415cc68f112a16c2123c7671fc1004e06792b306820ae4123400d801a004a2d8c00d0b611a360068834885700342154683970e066c2234665977e2d341368a4a8cbf2ffc1368c2e8bef1b9c3b644478bee111c5258b8705022efc1348b4d265e195e13a8b348c9f08741b987650b120f5c96483410dc20bdc39e463b86de44ac31d81510a920cfc61b4291843a0dcc92e92ab243201dc12c83d5026a4b841488547284518ee0a893410c43106461b460f874e14a462545f7831e111a2f1c34b1f3d111e223819c8b0f00341a683630aa6164c7fa886910d6231c7ab924914e21dcc36a85ff0ba6194c43c4447977a292c2c385e317862bfc2238bbf04fe2c6a223c5730aa62efc5e08ee30b262cd44358f571056111c5b045e394962f0c57f82c11699161e2c385ad84762f122c3cbbd0b0e292c2b885e30b5a08741b38bc30aa62bfc9f28fbc8b5b16b42a985eb169a4d6c5df45eb97fe06c461745e38b0e178c10e836709ea17dc57f93e510d217aa2fbc4f506ce08746198d7127ca21a42fd45e39496178c57f8b4d25523d4c43484610bd718845d245e3949630cc68092a91ea621a42fd84611ae116be0d98f6902da1ed22c3cbbd0b0e15c45e18b351dc62efa2d6cc331a024d6c6c14587949615541b38bc315fe2cd41a685ad18262dd40e685868b5b15c443484670bed163659a858784e22c6a2aaca4b166a097c5a6453f80f6161a29ac0ad085914b622e85288a3f448c18a809503824b02093c12702c90e5e1cb8f2482cb01d40b2451b8d7605fa213c4270c0912f62b5867b1eda104417a80cf256612f421f42d786c61d840b58f53118e0b5c3f544d980824612267c3471dfa3d3c76c44b988ae12de0ed807a877308741dc44a190d2494a24fc1371f41111e18d8028887b0cdc444443386e21ccc1d2442fa422108622e800887db1a9c2be43e3891a4af21e8c69507c50f1620b887a87531ccc1eb43a58b0a16b21c7c48f01b90e3606181728717160c032818a801b1a0c0068932871312dc8124015865618ea006c00d002a0e22029c053235214fc21640cb8176032c01643318f1608d2195c5e30bc2113a168c3c91591005600a8943127e003400a833109860cac282891505a224040c7891d06ae10cc48085710f0e3bc4389891b0c1e41e2168c00d0a32248424385710ec214140b58363074a249c2a8852d11960b42198c93f0a1e24ba195c5650a0a250c4a3893f0a32143c490892f0b0215b4261891d122a147c1a1832b120215cc1aa83bd028a133a195c9470aca1d8c2c084870a96141420c832b078618fa195c56502b2019402483a8802b0054006832b128e24040c7891d0662143c49f433186620e264958515127d0cc649783470eca154c90889270d2224e491482b30e4224fc48a851f12360cbe3778498865715cc3af855302d60e341c785351f790ca61e2863e85a3127c3c34015801a15c42a9875f071e0e342c9886910d6231c29a8f57065e0ca43b887870e8a24fa006c0150aaa003416885530ec2136446a8901031e247413482750502243c484932f12710b462a98761031a136448040258aca121c168400d801a009449742119cf20672012c0150aaa0094108818f12021d8419583a509b2153c495432b924e1d842a884d88423009400a8555031e25dc10889fd0ec2136428d854f1421084600a816b0aaa15c43b0838f071a154489d4025928600542aa8025123a08443b192110b2a04bc435884f06560bd44ca827708c22822195c389071e153c251405380a60fb48a1844e842315c43b0868307120e3c1c5838d124e15442c6886910d614d440884210ca2113c8968e271c4612e483a4025923a08443b18555002a00949088657256610b42b587630ae21d841c4838f071a111c2c8913b10d6213c195844f0dce12842f58a0886570e241c5843d085e389c0d48e22804b00542aa82110ae21e0c341802507a2013c3d88710804b00540128554842300542aa891d04220cc4012c4c3065615444fd8025137d0cae00a85550ae20cac28f893e866315c43b0868307120e3c1c5838d07a2013c89d8e2720ea388a108c91d085a15c43b086830196195c05d819d00ca0e941088447235e18f4195871305fa147c198891a888f153c4758447256609d44ca4575879243ea261c4870aca130c3819365027e4a1485684c68a7f2aec22745318136140a00ac683002a24ca0a5c42d0ad64e2c2274015927e052c2a7892b0296154400a8926892b1a6c1ee4015892a052c0068015074a153c2a88a3313fa10d4508414b801a00544a184950ad6052c2b689468297052c48e44c38ad6121c381813f05a31484261414b892a0b444a385810a620cac2b9814b050215d429f896e8aeb4cac3ce89388a630bf4182830f120a246c39983710c9e073440b89010d8650ba168c4950a3e251c19585730a62) (q (ReplayFast.packedGroup 6 0x1c6438e47b78dca00bc1e387b588ce46e2372c48d0dc91e4e2c5819d0be2160c3b1856b0e6e1e4c3da81790646162c39b91ab033a1edc91b81e28f6f162c0ce80dd01ea032421684c900a21edc3d88ec5020a3a4a3dbc67104911e4e2c587370ad61d8c0ce85830f261ed624781530a961e8c83a8455065a48dc9e347a39592140c282879f8e2618f23c9c58b033a17c43cf47918e6e02048d5856b01ba1e4c3c887b100611e7e2c58737235615c40bf85930d0a21a446389850e261e4c91b85750f3700640f44575828610b405c802d00ca15d23c9c7370ad61d8c2c1818101ba1e443d8919d0cee1c3424685308f2319c43bf478f80361e160a1842c8eff03240da82488be315c42c585a90be205e4915835704f60df41a1834718e117c610e92970efe0dcc05a82ab071516a610e83730e6e17c427385a90eff054c922476b85da2b223b3c58b09011d7624690508eb70d0c9f445f1843a0db412385f10f6220bc8ce869f8cee1c322f8c6710d3e113c2f8870c8e9319c47b7474797ae14545dd4745a0ea140a3a0c29509cd1b562bf8ac920a613e2323c7130d0a43ea006c647118e49247a98597267e500c33f86d50ba6491c00646659ada33ac66a866519c90f065dd8b7f16d62f5c28a82ff06860f02047cd6d17722df40478bd48e6f20bc22786710f610dee2c587ad063a3464385837a8e4f35346b691af1a551c9614e858b0ed60b8c3d6870b06f6350238ec26916811c666b6871904d22d2a38cc48310d609a47ab917116a91bae2fd8b828d2f153c2a88c228ccb45c47c88482897312e40dc465f94ba297c3038a6a861b0c3430e8ee08c5b01041a04621848209242f08e668b1b03740ac839f80ca0104310437b86f634b42c68d1a86f715c41bd8d291a1e0e7c695437b8ae21634778837b1a2916366a18be68ab7345c1368cd48aab15c45e244a9a642422c167422f83663da41248777258104c6223813107aa15ac3758a4b0b1a0f5409884470f4e12a49d5831b27961d041178bc115fe2d845ba93cf178912a622383d5026215ac37585548727025490d4255804600640a1422f84760f52098c44707aa15ac12a8f99105e17a45258131045e10b43b187250e32032411e93ab06ce17941a092f703f212a418f425587aa066c5de83d5070604c42238a4b04aa113c39283930e310efe7788b74872700a43ad425587aa0e0422387a1026208bc21687410ec6292c39287190cee032411e83bf06820a54071855a8263111c1ea856b02623e649e58a4b03360b94117842d0e8209541c98367077e18b43a343bf819e08f43c243938ece033c38e4255888e0b541ea41318e820f5422387a11496066c5de8227070208bc2168255089e04c41c9804d0be2072c06782390e9221a47a988c7077e0be43c88b4c89530a54071439383361e845de84a907261c740e6862d8c5a233c42385950bd7449413c90988953197c92d8746877f17ac0e684a887271e840cd8bbd019e496c3b341319496111c1ea8741045e066c3d08bbd04aa0e0c1c0856b26ca195c2ca88691ea6231c098833b118e2bfc5e08bc51de222245ba41318ec6408c25481310eb909563bb87a1085a066c113825507260efc43488c70e3a1d1c0e6862c877f16543a48505280d0e4e1df81cd0e3909563d08777070210b40cd80cf0f261d9a117c4470ad6292c0b6866504aa20bc3bf83d50cca0d9c2238255033620bc7f2839302da1d8c9e5921306820874111919b0c321cec32b8ef91da23d0c117873684ab19940b684470ad6292c12a877f04aa0f541c18665088e292c22783a70e49122634282ec874f0d9c0b6821d00520904926812284ab19940e682551496111c3a083d5033605b4332836707261ddc7b787450df21bfc3b192130f1d09561ea83930cca0d9c0b6819b0e82111c52582550f2607345de92850d2e1414438844f0ad61d8c3938675074e12fc9e284890f1f074404f47278f1e088c30c46978b2a21a446384a90c5b1c9c316869724911e4e7b6821d0f2307343c7cbbd0f0b089c3a48869118e12a49f28bc484ab111c1ea83930cca0d9c0cd8741149609540918745839a0efe32b8bbd0b2a0efc43488c7095218b639382790e8a4922254cc35095230c2091c21d0c5a048c273425587aa066c32b8527070619940b68135027609523c1c1cf04610956525825501c608c40358ad68eff1c9410e880c87270f543328367088e15ac1c947678bd6089c3b387488bd730942a885ea8edf04dc26c80488e931d242c985511ae51d9e4348f530ebb0be45a643938b0a0e4a3a0c18f07a9195ea0f8bbc87ab0f542358bbd07aa11843a08b870cae292a3a8c54f0aa235a23a0c44707aa1d445c38a4b033a1d043a4c5fb17491d06997876310d221d446387c717823bc49f182690e82337c3a48cd68ea30f54223875117891d6e10e92828ea34f240ce45eb8bd630d224fc48b093d0f565258751170d046e1ba821d09ce1d8c90c922725c24aac33b811b07a91d5633b8667005d1d2618b81b3051e1d2493947538aa206c23a8c281177d1d369ef92868e970c5c0d9828f22461d2699081d3269e087c09a802c83e70d0c0f94747985e09e45fa47459b0a360469c47418e8231fc1348c5c8e8309ec1328ce68e6f1a5c66747279b0a09e466747258e4a313c13c8ca08e4b09fc1388cca8e3b) (ReplayFast.packedGroup 6 0x23c031852115a214142c5839f02e6067429c85370302135c281818307831c4c19c439f826a04ec2c5833d81ba067219cca550c7a33bc5484063897a162c031819c825b19e4334802e813b0ce40164063813a018c09685832566033c2b4845d00120cf47e984e0867b117400480630ad210440d440d9863a1c2c7a08f0b154a182455840b38a2a294204ec063025a48dc2c192b3019e469c09a833d06f63e6a031c12d02ea033c20d808f0b1608ac3d6845d148a0e7c7688edf1e560274059806301b21f521cfc58b085e14aa183c5530a9e2b72096c58b025a06720f1cac515862b045548607153d04b62c1845d0012162c959820d025a033c2b481e3087e14ac2558415009108360c0819c83c7162c07a819c825b4acc2c5819d234e04d406e408f811e04b406781e30b1606742c184d7234e0cf491b837b24da08340d983070a564c6a183c45d011d08360ce858303160cdc12041e3825a023c8d3858b037f067426b80dc811f162c0ce812d09ae160c1e0808f037e05b405c80c906f600b406e8109079248dc19a8337041a1cdc37d830703c606cc8678648860f14ac8dc84fb1ee60bb2106d2370792160c183832103660b34106864323710c1e7b18613091a140a106d2370792160c166864321f6140c246870708ce40fa0f1c2c70642075c3aa8242837f023c1e0858b033a04b426b81e3073e037407781bf00ae0fdc2954057837e05cc29c84d70b0613ec27e82e1078e083402b80970c4a0c1c29e439f8b06135c0c18173085a48dc0c58335066e461429e852b20ea317c233839e8a7b05cc29c842d09f613f41e4864303be06fc166418382e614f4216829106f617c47af81bf030609220f1c08f0b16067409684d70b0604ec1bd80dd021248dc19b824103661de40f1910f0389129637684a4841b46a410647198b360902314c00126ad0e7e019824481571b3c122408f8782162c0ce812d09ae06042c6808f0a560e7c0b9853b015606fc1fbc40307ee015a0c1d07f2855023e096858b033a135c0c0858d02b2060c15e87ad0782023c3a38628811f162c0ce858d025a135c0ac818303020af43d683c1011e4274314c88f1da1023e096858b033a135c0c0858d0c5205cc29d80ab037e05640c182bd0782056c1ab921926420bf4190877f0ca246f404746298b1604b40ce839f83020e7a055c15900ca0104055439f82760e7a15ec42d02761cdc02082bd09cd163605c871c8783162c0ce812d09ae160c2b2813d03e204fc94280b900ca00b41bd81c30a4218a41e4833523721de430a81b3279a0b32194c5530aa22eb20e1c48706522672096c12d0b1606740ba83c1248a16340e187191f122f5c5ec8b6b17762d5c18583531ed51c6683a819d0b061d8c2b587370e32152c28193c7088a48da38cc737235614ac24687550c93467423387b0838704b42c5819d0b1a1d1c1e0924502ea070c7c4859510d63d5c1348648838704b42c5819d0b1a0f0492287372356070c196d23701ea1c640f241c38b161cdc8d58583278e0cb427e84ff091a0f2438687550aea070c85a458d878249142c18175090e159409e87270a0a148400485110b2a106443588751eae1f1c3c887930b1a48dc07a80dd0092421a3c9cd1b1a9e46446a847918aca002428884170b161cdc01b83c723721cd42c68f888e4f1594243863f05c20f2400485110832012410743c182b606041cf813d02ea0f047c4439f82b2054c1cf472581ba123c04d8ac8885314e424784288c93342c67e92251a1916365558bd719ee2daa1bdc3730c9104b62c5819d025a15a406792b3097a11843d7837b087e10bc2c5845d0a5510fe2088583087e123c2a582e1001110fe2c184e1085e104442e843f08ba112c33c8669001213fc30a8ca889c310bc208845d0012152c246848f10ba10fc33c8669005e0f1c9ba860d09fd0dee21784110b06054c0c0814310ba1174022843f00123f4c33c84e10a964dd474d848d0d0a04747be8ff50aa6153c6ac434f8dde004219ec1590302019419cc0411ff904b609685530aa22eb4096855106f604f42b284870b1606742c187630a96106420b80650e6e00dc1e3863f0a0614143898b831a7e2612096c37b027a162c0ce812d02a61632096c37b027a1594243858b033a160c19e818b066a0ce41a7854b0832156c1e4802d009204b22adc4870b0618fc28185050e2648c219ec37b027a1594243858b033a160c92280ef01ea0374024812d067a156c298809b0e2618fc2828cef16890dee277837a8e3b032403246eb84d219961408b508be3087494b4575828600b405c842c8ab7026c3d1437b8b1606742c185f10dd64274434886b118e3d5c2ba837b02b61c749228665050e33bc2ad871322be1ed238ec37b246e056c385858b0dd621ac7ab8869118e42742c192450cca0a1c67787130ab61c7406e848f0f21156e2ad8d4b1056352238ed2970efe0cec110866d0f6d0dee84e831d06f61c9439345758be242742c5819d0b061cdc2d4871d0f7248dc9e3879b0f2615d23cdc0190f351ee639b91ab033a16a407a81e48f371cdc8d581e48e3b162c39b85830e3248dc9e3871d0f27123c0a987918e8a0cb238ec58b0e6e1c6491b93c7235616a43cd8575828615d4216868501722b1c1a7838a8e3315ac3b185830f22123c222854a8be3162c0ce85f10f26)))) (q (q (ReplayFast.packedGroup 6 0x3ee403a81d709ca140c8138311082e276a202c58b09020f0c2bf805707021c9c3e68747080a022c04687cb0ec612b40b684a90f724b347da848f09ce13e411c933a8f73054c02087b88f9715fc1c08fb90f551d1e2c584810f9a0f0c2bf805707021c9c3e5816d0fa6013c20486310c6a12a4272943089131d1c24494148b6f11c431881e889131b5424485b68fa715fc1c092a30f551f2e2c584810f9a051402b872715ae1f2c256c22f031e12b421647cb8b161eac6b687cb262e50523e6c3c309fe0b8481382ec8f97129c1f28b428f271e4c17d47c9836e11c23c9c29503a60272254c1b309510ace2c0838108e2497c0db8fb90566075c3c947bf8b021ccc281800f08511eee14b81128f734ca430184f88f6f0f6c0b687b582aa020a2a1c72d0a851ebe5aa882b16811b9612482410cf20cec15986e5054607fa3d1c48f0082180a3cfc2e3094e33bc584479ba58e0b823c9c4e50a051e46a0291548f170a640174779a28a0902316c3692256054c14d862c8b4b15fc1e1845d0812169424390110e9b43c4828463f8c7e129c632833c8e4f0e0c02b443b8e7e10ea38ec367043a3dbc30481690cf91c1e1c083408deb39a412446e383664b047b4469f8a2609b475046699612129c5ab41e19f36463488781e121ee4c72171cb4b16822d5c1718b548c93192474081051d79040e75881031dbd192608181011cf5144e5a58513168d17be30482450bde19f2321cf8915e206c4581463f97de2f740d88be88c672c342538aec8c4b09040038609848a17b4120460782860af49eb434fa1121ad4096834e8a7b180c2bf90510a7a00241a046059ada16a458446038a8e1b8c1a045a98ae23fd415f832516f2303c7cf8c188b1f154c2a88cf88b1b0b8437a8ac889cb123437192ed005d120e6b684e51612120c0d8886b180e163c61e455b82aa0104177453d8dc613e427e83c91f691396301859310d23d4c17c8c2d036230aa256c2551f6112ae2c0919287fb4e1c07142bd82ba055404e42b38f160ff20e0c57f0d420acc3f383dd26220af415483350e52044c0e08705283910fe35682a3025a4a8220ac56703ed0ff62dd831087ef15c491593e2875316041d443898e660e221f1d2f504910f1629c848d0efa1a7c7cc43c18ac615fc98886a70d5a00dc3c091350ea902f62b184870afe1ca43978755078a00dc3c0409d813a02f4016434f8442091219cc765043a139202bc58b033a015c1a783390e66409407a8fa520610e3e122824900a201021a7c0570b1606747d2815b262d0cf62b9921c86730ddc3a640818cce0204227432d80e215d208bc56b022e1ab4227875506620f8a106c58121f6116c394872f082e1d540fb408f811e0e7c10642bd8d42413c1ee872900f6044c31986d2806b402c01a420d96f60c2c5ac41c385022de2009c12d0025023e1cf8b6c80c709b45c5405780ae023c52a40578b1606742c580570e6e083409e848703860d5c2b5876300c6023c2c1854b082e106401b8065078e156c2a88a46841b023c059820c854b2ac428a8aac841b162c0ce81c3011e018c568924310ea1f1c31e858b00ae1cdc10691ab0b520a941968ab127c62a72152c357073e1c5c1be8343154508360e1808f00c62b4431e858b00ae135c0f18a41246e0dbc06e80f501920af20f1c71714a1070e0478a4281b30d5c434927910e90356028817280e7299c8b88a5c80af035402b858b011e018c06c8a4515aa01ca06ac58b033a0354290848700ae023c0318ad50b0648dc0e181e3041a2a9c5758ae9156a1bbc24e420d8ae20d5c1068ab115460e7c14583c307f9083651f8a530c0e29020e1c56509ae04fc942858d03860f6a06ac057011e018c06a41bf954a3d020c1c539229d03562c58ad501aa036691b819c81ab02cc039ca550ae2164443a87c714a246bc55486051565015e06a8057090e15942564025a36e411c01240578b161eb404780b301b214ac0df808f00c62b5406980b30306162c06c852b0302035403984d707b6083400d813b00ad083656a80d3016603740c141bf8e1629541068f4081b30f0c06ac0d50b16018c047819d030218fc19c80d88307037c2c8886910d63d4c7ab8183140e4794562418394ce2984535922514d90356282818301a6162c047806315aa14ac24381bf067a0a9420a871301aa140a152c2a50c7a2b0c560834f153d0a965628aeb15d20a94553433d827a15942c58173026e0cf20dfc1bf2509060e1c781830b16018c04783c101b3162c3d68ad101661c2c52a80d91e8206740ad8aa509fe1e7c560438f83060ce619c858b071e0f060ce81810c7d0e3e06480d30b16018c0478ad1016610540ce84ff09ae02d41e040b38166292219cc58b033a160c0c084d709f614e40b9813b01b9060e069858b00c6023c282852115a2060c064841507ee05b40ce8ad10b060ce41c7850286732954282871309be0ce431e80b5210e078a20ac08f028a16346718a6114d629b47418a6e87ef162c0c181bf819206fa0c1c08f00c61484568858b030605cc0ce85390a6e060452a87a3148508365528ae715460b8c56d41838b16067410692450b1606742c1820d0306023c031852115a2141419c87130a0610a4028846715a20924328859510d63d5c1fb940314a50fde5628abf15862a7c55c85710bc50e7e30b86088307) (ReplayFast.packedGroup 6 0x4e34590432b8bc24eea189c55105be2f92084c5812621028e0c0806e8103015c02080810012162c2bf844502121e9c24092330ace028c066938700e200b2084c081089615fc020858b06261eac3678a650b1606040844313810211442bf804126220782037ca9310fa4d24037902326da40e48464239963e2c341438b24836b457c084d3632371020602080970afe010402b858b070604243d287a709ba1b443648461010204e48af81e108b60bb491b862d083214142ca886b1eae21a44638f530aee457c2c5852b027a457428b80750c0e140a040c51d031e295c040859310d63d5c0da919118c6129c5f641b598ae129c5ef4109a49e0af400492110625020663084a717d5019e81881e90c2243ea020c0410102019c084901d20721b92084c58b0082020402b83810e4e160c0c081090472119c0338091036a010c124866d05dd0426020818100ae162c040806707021c9c11c832b01220424195c1b500860904124833b25be1eac0ea86770f7108e6040858b00ae01042c18181045e02341c081098212123c201858c845f4ce47cd91b881030204020805707021c9c2c5822f0472119c168c57f04b6002416882ee84730af40408487008208e4290879a8473010443e80810b160af42b28057045e13742bf84610f4e1e942438381001208e429882f58a0a1c4c17a42ef85de1cb439a811285df46e417d83c70f750af60c78056845f10bc2438381031e15fc24085210f360f0c27c82e10e660bcc9a484e70f55056e7cd92232371020602080570e4e162c0ad808082bf3c540f490391ffe16f47b48c9082b71184055c3810156056c0c784bd0786057c24f87aa82b702ac1c0852b02b62a4c0af822e82b700240ad83890f56159c33d93dd0e4902ae22e852b0155020615e84670b160af4020805707021c9c177818f15263c541e1815f08b246fc24f87ab065613f431887b9048e408c0408ca489fb01c492f857486570cac3e4449f95264fe43df445987860b8427f854726bd057e78a8a9300de4d2481c936d048e18241208f69093615d4179815f0f550bbe15e804100ae21f4202845905de06cc03885b685df0f0c2bf93f908520bba22cc057057a010443e8583080a0e041e18109091e0bbe9118502857b1c9c02b858b0a860af2168c06f03023ffc17742bd80ae1d9c2c5852b001201041c0887d031e08e678a84dd0472180c0388ffe847315fc27e82d10e7e31e2117c52b0156063c78a82390f564fe41178784847315fc988873308b102ae7cd887d244613fa020c041015608e415e85210116023424f809c886f1ccc3d542bd847210dc02042398156010415e82390c5d1b9610182408c5f04f40e980908473022c04687b704710bd62ca886910d63d4c4638f5705e90af602080ab057a119c09e84bf80d602421c7c563090e46dc25f81210eee0e3a15ec0ab0082162c15e852109010af624382bd00861634034809120a20f0c8138c5f07f605b48db42bda49e022c04682398aca1dbc0b94155886a1eac33d85bf27ba0af43c987350f7249d2055c041085e010402b83810e4e162c11c81550156148431740ab84b6002433180ab0d9e0cec12481b503aa074c089855b27b5198e0e987b682ab121c24085210cc61eac2b185a505c2414431883f902ba055431b872d0eaa0e3c8db46638a42198a31bc15d0f6d08e602080570b1608e429082550c5f18dc2d242558a42121c2d290510c6218d41fc902713b6105c7518311006e1eaa11cc04100ae0e04393858b00121d9c3d287a704b609541d986c90afe13747cd8c5f08b618b420c850507161654434886b1ea6231c7ab823921f6181e38982f585ea10fe578924916ad0bd617c8c2919de310c6059191188108e611c80751f6205ca11cc16d0f4e121c1c084c727de1b441a0823908e1095600c81b50c5e11c2036c019036a07a4305847080831c9c02b858b008201b421f80cf09c24acc12a804508e60fbc15e87bf0f55095606782f50ce64c2412a9146887f010422e843e89c319ec9ee8f6d0702033c959822f010209248d58607036e1d7221fc06d246e0104189c58b019e14ac56b8513282a129c2a78bb70a322e5217ac52b019e00242bf841106264acc2b482f5228e13842a587ab2332123421f43139d8e0c4c0da93dd27d619ec99087ab0e161b92036c04108ba01b2202c019036a16da036c04108c201042c58f9b0afe4dd4813861103d201d48dc404180ae1c9c2c584050f9601b420183ef011602343db80410d9e080c1244041808210b4117903d08521632020c57f0f5617bc3df8155008101b6295924f0d9e1b243bf80911d8e01b4176858c8f970e042a187470d9e096c22b877f03aa074c2ad87b701561ee619d822105f61d76396802e8e8f15fc1e18747237e1004238925f036a06dc0ea81d30ab61edc21487bf0a061eac3968081005d1d1e1e183810b4a18c431a87470f561d8c3ae8221204602023aec6b5005e276c39685408e8f15fc98887330eba0a8a2d2c5a508e1150e92787a704b6137438581d5022612342a14405880a1b242c58f9b26f218b62bf845b05da150487884fa880b162c02b83810e4e12041e18405237e100c200847124be06d40db84a90f5612b40408f0d21f644149e386e10936113a256c07503d216f48d586110c5a317c7da849b0f0112a624083c30afe)) (q (ReplayFast.packedGroup 6 0x1c02b80130afe0da40c5838502a6056404e80cd040e1922082c57f06d61e640a68679036e033c124406f9d62041476840698bce0782003c06f02420af403484670026001c02b918701a604e4189406980de0f0c090800718be06d482e88a100d21daa0dac06f000e0f0c0908057002619240f083650c6e0e1417590fa80df0024090858b057a015c2bf823d231a0d9403781b4847b048404b80570026001c32481e106ca1edc31b8385079243e487d41218026015c090820f86363a742d74121841e119c107805700264f2c15e8007230e0484963857f0a46111411e87630ad60f142a5423d9ada079417141218b160af402b8013000e461c9e5820f13b60f0c2a2853b0a92106417a882f047a022c04683fb080600b43b59051024246dc9e3423da33a19dc4178649047a08fc19a84010a420854386837f0bc90cd61e1833485eb0f0c17a8403066b1d343b542f58c9205b417a81030a4235b4171c2e3020e120a17ac3c30a0a1dac8288145004a1222107c05700264f2c2c582bd000e461c0048767252a083c963857f089611148dc94010e2635b40f2879e841f0af402b8767252a004c9e58007230e083c9858f9b05e9083e94a8009230e19240b6820f07660e1419a918f07b60f2417ac76b05ea43ea1d9d3cb06fe08247cd80670da643ec011823d2065083e324817102da03242bf929500124f2c8c3858b028a3f4c176845b041e040c295849f04b60ecc26387090b7a4d2a24fc64900124f2c1bf82092816437c369420f8a0a083c24444518e724f349524313862618fa221c5e50ea9001e228800688533ffc81c824087db115c945838487630dac2be42458636497a0e4c22125a105361b583ec80671cb4019411386ca091a003c113000e015c94a8013031e162c23384430012025ca008d6d0a5607940814113800e1b1c0a680070d3a15fc0e48001036e044c221848d222907260a6805700264f2c003869d26a60c6c36280c927961a7494a857f08ae090c2338443066e50040b8870b0762152c2fa84e4829b015c00993cb000e063c2c5864908ce110c3628009261650043bf9309085214ac2c64007893e422481f801309be001a019c6370a05001e26e80070192127c02b80130066053481f85e7039212ba0a6c4dd03c1001e24f9089207e15fc0098057000e20bc8ce856b085a05344068235066e0e1497b90b7221a1c32003c49f207e015c009857f0b1600cc37a8245066e08841c286b5000e0f1c30681730a7213e424084030c91137624f9089207e004c26e84df8112467226ec0570026063c24f93cb0066115c25781b30d0a110ca008d6d0c0a079425382e2895f090c1108f0c893f015c009818f1ff215fc1b587970d5a1a9c2d587650b16127c0b884b32546120422185230a9635b40f284df0205127e009805706d60e1480f864888ab110ca0043d3843a3ddc9f581d10f16038a14bc1d9052e0d02179c3e70f550b862a88c8e84cb460404e404186ce0b8422b821d25160d04132860307860102132c34124224a2c295826485c319cc1e940418afe0cb407b8fb50a061b841d340138026015c020858b02470af4041c38300520d9c10e80830786119c3d584e70246121c290852320a20bcc132412386ce08742738123085a032417082f18afe0d9c10e8603065a03dc178432d8afe40bc358940b2162140a041c2ab070600a42bf8367043a00241a080830f561a9481780f7052e180c132852b280204f422a82f181c60a641d34297852e076c29f408386ce08740048341055600a42bf856b05e2121ca00813d082e0cb407b809b01c6012414c83a70ab6020a1d3cfb5220a140a196c2ab205e1ac401b844f029618641d342f186ce08740048341024614ac216826505c30a540ec83da84cb15fc29e86030dc2320439c83c709f5004e02090db0e5e1ca402b839501ee034c1f3821d1f5a1e843d287650afe0d9c1c180290682004c3018fb50e7e07fc29182e11ada14142ca886b1eae11149c381711ede194413282f1067a0c941ad877316f90bc6583882b201e1bb4602426597aa1dcc192834b239630220ffc05707ce436c3b28367043a162c3978729002612020f2c51709b904e613f826516a1028e3b180a281ab13fc3b582f10c2a327a051c5630a2102063b284ae8083020428e858b0102119c0f287ab0ec611742bf849f00ae0e041c1804101aa034c22280a3057a2a4c78a856b0a9613bc0ff813909be205c196413987864d8c27f40d58b16020423381e50f561d8c22e83c3093e015c1c18041057a15ac0f085430a0a100c200813901aa13bc2ca8869118e0de433486432492191c8c445438082020402b83830b16119c0f287ab07020af40f0856b0ec60f0c2a18ac909fe1dac246873523ee40fc22787b90fc5150e0a2863702ba12242a140d58c6e057406a855a8a8f15442a78d6a8a87228456b453197ae2d4c0d88bce83cb02040f2851d890e13f6290874d0a4507fe1328af116860d6c19e41e589fa0104040805707060e0424f87a103fe11746b685170b2a21ac7ab81e503c21ccc40b82650f5d07962bf81e12622057435681e48a2f1454a0a84a7169513f6020808100ae1e840ff845d1ada2d4c2538b0489bb50542538b5283ff015c26e845126c607fa26ed23703c1127e040845d00820af4189863288b332c415f8c7a8713) (q (ReplayFast.packedGroup 6 0x116044805700262b34233809703660c6c02284be81130044003801300ae1bdc15e87a514aa022c0448091a33e28da045c46115a90226003801300ae291400886f70f4a0af452a808b01be162c2c8886910d6231c7ab80890d0a02ac1b194272396051406988c724921c4c04890fa81ab2a5c54c919115190246048915e815729ac52e919114d902461c1836501224d341684091827a15941c1857f06ca18bc12d866305de05cc0ae876e81170af402b80130f4a004437b8007147a294c2a98081148a29548cf865e8103037c2c88a5510d633bc7ab81e315622a748c88ab28023004402b808100d3083c03440818102015c0098007057a4a54059830701be295451e859110d221ac7ab84e300e5021653591af14bd00460428013262a0044566801280e701cc536408580ae004c3d3838300220214365930902da49c2042c1b324be01ac042941b26a60a3c3db82c71ed2087c0cf40858366497c022806b046202e4371401180261b44003805700261e9c18380b3010229545288aa500221c4c385858b07064de40424089958e46241b08a5a810b3c1c799401199de004454c4045808a4c8485f408180ae08ec0094025806600941b1835f153501b61c281e10afe457c87c82e90a05004e0038013147a099c5274013800e004c51c403d8d160e1a012c33d0065004e012805700264f2c0c792c7007a148c2c580092422120201ec081004a015c009857f27960dac9118796804b015c009820f007a0f0c2bf806d070a0cdc1b58081090e14842b284f90112121c1e1857f0a4213e42b2845d004a05b42f7406d802600f403680850101022611a8334810b121c27e803c8103015c009818f007a11749e5800715a202cc06f8a5514a216448d78a3710d2138c547406d80ae083c1e1857f079e001c115876506d61e5c3cc872f0d4e0ec42d585c9036e11540f58a510e162a9477f8f2f010a081c75b40678ed23b0a01ec0130ece4884003800900ae083c9088a450b1614ac528870b037d00ce5348a5b036229ba009c03308ba004a019c0330026015c2c5803d00120c6490880aa807b00cc01e858b021e4d342c1822e807b0024019805707023e6c0368071244607a4305815f048a160c0c087a30a0500ce009845d0026015c2c5803306320d940ea803d02aa13843d5403d886a033c20885690102123409683e28067004c7cd803309664e12019c0331f36004c9c28611019e0d3a019c05707021c9c7cd80130b024a8c7dc82b303ae18e4067832a80472b94536918b15d5004e02b858b057a004c1b2802303aa01c47f1936d2072182412380890eaa04243d5402380ae004c18c83650b16008c3b3808d01161edc0ea82030482092419d833f0ab61ee417d8677086d008e02b80130b161d9c0e9831906ca0f0c0118635040a00cc3d5840107f21d1c06a8637071d00ce2bf87a126220a8c310848d0065008e18c85a50a421d1a009c2bd00ae004c78a80711fc64db481c842903d23da42de829b0702126a009c7270b16004c7cd84b30406082c99c93530b66008c2bf8c5f13b643ec201854907fd008e03580910086011421686f480271d9c1e1857f00ae162c1c0840504aa4aec00987cd00ce100401181d708e209140a181b7095213943d58503087610b2009c40507020f0c2bf8075254616dc3d581b30959001e02b800700260d9c9d58121007a087409c807709720c7a03bd3ab06ce087492e83ed05b2486403b8fd501264b842338008829b07f40f78efa8273091c955831e8243015c009800727560d9c01e80b183a2087410081cf1faa496c1ed829900f500f602b8013000e4eac10e803d0162044695980cf0c4902c601e80570026001c9d5809d86ce08749f5809d2566033c7ea80011002038a04ec31b043a4fac7bb8367205e0994308820105320724017405f80d602c201ec007007a03dc04e805f016308741fa877880bf027401e8057000e004c2658767079e0f0c01a821d06ce0d0407b80f1275604840588719063d00d622b81111b4e397c72485b903fa017c2fe80350a0104869d58105843a06e2066c0f701e215fc9d58367043a0fb416c92190482084c071817120fe123c2908e86816303241ed81af052a0c7a04dc21d06ce180c07c87630ad6026c273409d80ae001c1b3821d007a03e400985f101c60a649e593ab0636180c0f580f71f3a15fc2658767079e0f0c0e88201041244141d3925b20360d0472f8e491cee0164732867d1cea17243a183ba8137026c178403d80ae001c00993ab205e184404e869306ce08743b383cf0786148c02c871d07ea00f202cc763233a15ac221403da75640bc30886930f221aac3428f9d06ce087411584cb0c9225b4064816d0682169c17881e7053a02c41f682d925ee114415b80590b9217846b6860110d200f4066827f17a503369f285a8807b116424b81ab0fee1ffc80587d10a023a9401e8eec813b015c00380131f3a4eac1b3821d039a0c6c10386030ece0f0c15e832d12da0d02003c00708ba027404b800708c2001c22e8007082215fc009858b00123f6c067852b0d3e01ba04ec00708ba02742bf805700264f2c2c5887d02b502760038411013a4664003845d00264acc06791470c9102760038461013a001c22e80090b16015c0098105082215fc9e590891ee63f6c067852b0c92112498584fe813b) (ReplayFast.packedGroup 6 0x35e32a940281572d545ab8af106ae15c40bf8c4926ee164c434886b10ea3d4c7ab87c702f601840064057826a047c09683550ae6021403b858b16922d4c2a883f70b264ddc0bf8c49168221a406986850e263d4c0bd814501ae015c237809c80af162c02b80c30e6e19c405540d796a21ec413b882f233a2c9c37d80d6826b021403b8b56825b021401a8af0823f02145a241178092052a06bc1c50ea902ae162842c81131ed405f4085810a0d4c03b8035022e02242a8854f06522eac5d184c316be04d467b4089806a01dc04281170996129c06b808917b204b4529408980ee021401a811701560974253808908de28ea055c077010a00d408b84a70ae6164c43488c710ea1f1c08f83530a6233dc1318239027202ac5b581b116c902ae12e80ab167206c459f40ab851e0c5c2b9859310d2015c0d9826b17a602ac444413996fe06c45bc411f84ba1d6c08f81431de204e45b5414381122cea09cc25d1de2098c52a8b3f164a19c40619308823f14c4778809a822f2bec584855103622c0c12e808915dd021603b803517062e4457b85510362129c5c5846f148501de0428155022e01dc2b9858f0b2621d43e3886b1eae2d245aa83470d721dc459386e716a619fc17e834709223b641878b411686499c5864077822e055404284cb00ee0ca406b8bac80ef154403b40d786aa15cc2c988691ea605ec43a87c710d63d5c9bb80d702d61d7c1a387710cfe093440f86d70542047a044c46f00ad01de04281550ae6129c08b808908de01da044c59310ea1f1c2c587b31ff202241358bd1096a2f3a08bc117169204e408b8091010904d62b98823104e3d4c423817b0b2a45f40a285191746148c5c9411782aa15cc2a8859310ea1f1c0428135022e1e743118ff9164e2d0c1a28ed916a5045e09a808502aa0d542b985510b2621a47a9817b26ee2d4413b8b2700ae05142a8859310ea1f1c0698b5319ee2d040618116826b04e4042815504ba04d41358b38826b15449bb83550ae6164c4348f5302f6051406985810b16015c09a93110e66050a09ac0570b2621d43e380c3022e023c135837d06862d9208bc1170269055601a8afb006a2bc4042803502aa02f41a9825d15de2c1458385510b1610cc57a815b060a07047b58afc82b72c141cf832f15e50556042803502aa056a09cc6a107a21e742c081390551056e12e8aee82ab021401a8623017b09ac5814085968a02f455e803502aa001c53a8573094e021455c4155817a05545c1815d08de056a0aec573021d056e55e85730b2621ac7ab8b8f171619542f1900f16b6030c9428b850dda2e320aac03515ed02f601a858b033a2d1405e8721171602c401a80bd15ee0d7c2c093110e66162c1e08cdb213a509c0a28142817b160405e86a10f3a0f44827813987ba16aa05ec0bd01622e2a05ec035017a15445c140bd95ee0d7c2b9859310d23d4c0bd858b017a05142c0856b0662050a05ecaf706be15cc2c988691ea605ec43687c5067a034c0a28b8d018604d404780bd1f3643ea05ec139017a427209ac42d0ad6083409d8135079213640ef414388d211248dc41398e261cbc39487590eaa1b02096c1b108de2f42091c4691735048635c91770cba14cc75a410f97062e3c35c8b2c819b097c5964035819a063401a8a3c82131c5c61040cd831a001c066803522a1041612e8b3881bf2c9c13b8b5081ab15ac3b187b1233a20bc2f486810b82192c03387e2819b063401a8a428163098459640ab866e009a04ed4171479026e1358bd2812309ac5d4408b868a3b62044c26b16f1021656186b91501020e380877a810306ec1664077800e454451e4073984201a65b68717171900d60348007006901b659d8ef1165501a60039416809b067c216404194fe505c01acb2d04be2d12009c1cb00a2013421640118afe028c7a4400780ae00441b38013070a001c10e809d0221001e02b801100260d9c1c28007006a119c0048104806b0044009800700ae0d9c1c2821d0d4a02c436f85bd00ee0c7a003c0570022004c0038367070a4f2c02f84cb020a00241e783c30069001e02b801100260d9c1c2821d008203c407b800725ee48640d780cd0011001e02b8011002603e40698f9d06ce0e1410e8007063e17c404d80e315aa295452982990cbe0d8c88291cb0a0a14f2020c01300223e742bf80570b160d9c1c2821d000e40bc3588069041e0fb495587f10d263e547b9875523722b54291804114a901a6003801300223e7402b821d06ce0e1481786b1063e080492d8fd5057a01640b8816d15aa399452a938b0081011610e82968027015c00980110f4a162c9978082808300440038057205e1a1402082bf0549010622680848027004c02b801106ce08742c5804100520c5418d939d0f561d8c7b082b50519010602b80110b16063c02087a101050106008858b00261eac86d81ff06723204291401380ae004410e80070b16004c0148315063602cc9ce87f100822b440228a548027015c008858b0026048a022cc8f0109004e02b8011043a001c7d6916f07ce1e840598a5101a62a94183859510d63d5c039833d064a0d6c3b88ab28023015c008804500d1004615e804500ae004c0088007252629540368091148901b6003801300ae004437b804525260af404580df090e16444358f5701aa02041b293cb00d9))))) (q (q (q (ReplayFast.packedGroup 6 0x81c9bb80d30d660202045cbcf1672022c5bc40818ad60dd42c08ff104b20204397833b044a0c840259394840f15445c58b6d165a0d6c139833d1626034c359808186ea16040408ff0840700940cb85510ae6164c43a87c710d2202c2c08203171a2d6c1038b6d051605e41ad86b327863fc2103c197004a081c087420386aa080c13b8b3b19ee2ca2101cbcf19ee2d92087c5510ae6164c4358f57021e019c13b80d7167907f600691690049045e012800d0ae6078c1d484ab0f3a07f4003811683fb003401284ab0f3a0ea40f185730066045e2a88593021e21d43e381170d720d145ea8ed916f9045e59e8b3b096a2caa019c0250b020f5c397872903f900362c58117033a045c01985730aa200940068b9117a6494c9bb886b10ea034c7ab87c701ae09dc5ec8b3f0b8a08745bf875b16d6030c7b4827d164907ae17e9409165500360068033098a21a44639249022e00942c5808900da01a41a2803b84ee03645bc400d8066131443481170aa23d4c8f28025118e4624a09821d249217fc9c9806101fa132c2c5800d0f6215ac06180270e6e46740b99323225a0b0c4068051011e1f3c78181eb04063b14787803b1d261af42e783e10861045e0198197000e045c5e98a5504f22cfa08bc033032e15cc2a8858b0b2608bc434403380664a6a006c363067a15cc2c988691ea64e4c03088750f8e21ac7ab8c211fea01a40068bd50e2e2df2019c46f000e15cc2a8823d0f4e4674328811714aa2cfc057859310d6204421284230816028c2338032822f11bc012823d0b161e9c8ce8661275615cc2a88593022e21a211ec0070ae608f45ec86b9167d08f600380250ae615441b1823d18421ae45298bd50e2e2df411fc1cd04e22c8a11ec3630aa22cf459d85fb184221a443587171eae2cac4159409062a2ca211cc31b275508d62438565027e148c659422f83761202107c36d204508362649350822f082c08b90750381082e3d38699041306b40ed81d1063d01be234806e804f0874013408184b246d4394872f039e0cec1128099033e012c04042078b1603561b680eb07ce171406a42058ad646740a7807683ff000402241f78ec60db414783410446406c2b581db03b207dc025804d033e19ac14241fd80f61e320c1d23b0c52009a072c0c30e91022646392490e2646243428f53272605148f280d306da0224a0481d9039a46d4191819f0f6a02fc0b985390a6e1d140c1408986da15949f2822303b20124044817281831e7425540b78ec60db410e87490b8a030405b80e5005a20043da41e981d617120f3c7a70bcd078e2c0870e80af0c540144037a7ca4e6201ac367043a465a012c0251692015c012803503c615342a78329148e2e8c2b6818f090e2ebc57d803703ce141436a41e7a55207967a982ca83c7009402b8a47006a129c0c78afa83ab11e402a41cb8a322e4a012c0250396078c0ea80af16aa04862a8812083ab078c0e58057004a00d40ea8a9883c7072c02b8007164d07860c78b06839700d401280570396097c0e580070aa2129c0c78aee83af2cec28a8b328397072c52981d58d7215cc0c78a368397001c51d41c984be2bba0ddc3c3038106e611d8b56836b2c1c8bb8aee80df2c1428c8af880cf2ce48bb8bd0809f195432c8b3c804b009402781b9036a29f41b08571006a06dc03387a70ac63e643be86510aa2162c2c98c2110d61c4c408806e83732d1c28c8b52809f00d403387a7004a06d43b185510b2a21ac40881b9031e4a548ce8651032e013c0dd94010816109452a84a7015e2fda0ddc067006a1e9c8ce92950aa200940dc818f0b1620bc0cb804f0ca21654435881119de1c4c037c763280200dc2058541084a430429a404fa33a162c295804f0d8a1b3479e8f3504a2093c76f91cb08964d3496d8ecb00de298a0dcc59510d62044434803500ce1e9c01281b50ec615442c5856b031e4a548ce8651032e06e40dd8a9b197614440579354837700d403387a7233a194494a818f0aa215ac3b18511006e102c0e0842514b602bc5f841b9a33a14ac0278f2303722d5c08bc57f038249541e3848d00b9019e01280570ecd00de3b194010832158c03383c7079200dc08b41b997f60e6c5fe4057832e00d2019cba107362eea012c467037215c42348007078606d42a8859310d207040e481bb006600942b5919d105e07940a7805683930f0c0dc85510ae2164c43481c108d2001c01a8763037615ac0128505282a121c29184c30146019c82884190452320438340258aa20f0c0dc85710b2621a40e081b508d200cc0038025039230020e0c8c71ea615fc6089393038249220e4c551039209e45f841c98ae2164c4348f530afe30447549393038315142e840258aa206e423483c3036a0d840d88cef1fea1c4c3428025037f129c58140258ae2164c4348f53004a00cc069850b272506ee0c78034837306d42348a5516ae001c12f8b3e836f29cc5ce8515172906d601a81ab8ad615b20c5cb4b0a2a2d4a0bcc61716d9057e283839082bb0de40bc415b86760aea0aac3652045052e0038130828715fc1ff413986aa0ef209ac6710f0104b6061842c823f3d3c77840ab8aa602aa042c79d07a20212055c34709d1021603b804b0a721dec335805d06224af203bc04b0ef9015e0338036806b00d42658077010a047c02b858f0155) (ReplayFast.packedGroup 6 0x2bba0dec16f05023e9451b4179850228ea0b7c347230623143e3826b0eca09dc33f8281147628f40b78a411ebe29441858a3e82df23143e38ed914a104260348b8903322e2c5c18a43023e2cb408481bd0231054e0e68b12823f09e4521410990922e2c5218109023309b45a2410996da0d6c3b2837506720a24084880b21b61c4c5c68119055608742f881cf035e05e416d41098caa156445c93e10eda2d6c10e83750eca0aac5c686ed04fe2e14589813d039e06ba034c069179a2e445e9828103322952034c16f00d22f2c073c19902a501a60b780e702122e240e5884917062db408f8a430caa15640f1884511721db43738069119e1fcc8f2810108460e6414f8b85073611945c041e3918e01a603492488397072c42441d384f22cb20e5ca4326b62d140dec1cd023309fc589410981ce05bc0ac81190502290452681090303064451b40e781ce06645c440e782de039c0cc8ba681cf06341ab8277068e460c45c826b118a1f1c1be82fd01ce0664580810916ed039e0c080e728120664580418183322d3a0b7cb8b178e05bc5bc8181032b0644581418197a22e2c2bc84cf179d05be0cc816e82ef09ec58f4119850209ac13e8a3d039a28e2073c177032a039c08c8b3682ef06545a7416f949e09a45a8827b02c3073458f41598502291a0a9cb8f0502294a099cbc302432f649ae8b7c823f4d745c38bbf021315641a392eb01ad03ae8ce866b0c4615ac1e8876506e201dc0758108815348b4054873c818b154ca0140778f3a0f4403b85b30189045e94281cd03b2056c05f82e9159d043e37c86ff02dd02560cb844681071cac04a805d0105031634d83de81533fec34a92f1245a0ddc3b286d90dc21d3c1a0822901520312084c3df0d3604cc0d6805d048e44a43c7822881eb065c098404586de087402240ef83b2067a075c3d10f3a0e4c3358f9881c34a7c94240dd824e409206acc3d1f4a3422062c021204902e600d80190192013205bc00d0261028e147813f250a40ec18b8626811b1e842f340478eca0dd4970821d0dd2442c070804723b606ba044c3710eca0a3c1a0821f25da0c549a7851f046201d400740878cee1ddc3338177226a05ba039c0c3062e06cc7b49321043e074c0cf4045808a091c25b404586de3dbc22b80b90089012609e85650c76060407a80ef01ba012486c406f96f20a1c547406d801e031403a9041038d00ae01591828067076c3aa402b864a4352012cf1117f24d6460b400d801a00cc5c1806f08de00345d480331706010c0129169001a00cc5c1806f001a2ebc015800d00da01cc2a78ba309862d7c012818d15f600cc5c1858b17564f8c41188c701123bc45b84073801a00cc5c18357175601cc0848b7080e700340128ba900662e0c075806d0b8a010e13b8b30805700345d7802500da00340198b8317560394598834500860034012818d15f62eac036803317060d5c2c580890056208c78c8cf71746130c5af404380862dc2037c007148e09d4598406d801a2eb41948033170602045d540659ff20ea43d94043823e3b62015c869005621d2019c033001a2ea4012858b00ca2ebc0cb8007166206ac5d68ee30ae6010c57d4065801a2eac019858b032e063c57d822f10d201940e5859480cb15c4006919f22fa2e8a027c45310d500ce0c78197000e00cc01281e30d6e003412593ab124a2bec5d78bab148e2cc42b983630b0e2eb48ce8661009e2dc410587171746153c610404f96624f2c1388b168067063c01281e3001a2ebc0068197000e1e9c35b8025049615c44928afb175a161c598400d809e0034012858b00ca00cc0214065804a0034a02804f00da01940c782750aa22e445b6835d00e501962a88a550ae2164c43a87c7031e0194521406da80a001c59f85fb10d2231c0364065868a09d41418a41060a2942027c18d0019010e2c1924507ce436c35980f913b6054c0ac84f709d613c42408417083200b418885cb0756023431a84088067160c1eb872f0e521a8c1d484ab03c649142ee80f909ee0c7422d8c5f0da2105c20c802f00ca3edc0de82150086021a006c00d009e2bdc0198007146e09d45774033814600cc0068b03009e2bdc0128b0522d22bbc1a2806f07ce436c2348af50e262be41a88305083d00ce051800d004a2c140278af707522bd4182835109561e745838033237a197457740a3801a009402780b71606028c57b8b090ae215442c98869118e03ac13b8aef0b8a2bd47788b04816f028c584857115ee15442c98869118e2c147788af5016e0734577826f15d9028e5848b070aa22bdc58280818ae2109c2c9404f801a013c0408007146e2bbc05181ab160d028e057812081030034012804f0b02020458386b302c102060068025009e078c581808115de0154461884700de1652040c02522d2013e0068b090ae2065c0038a3715de013c006800715de2c0c13c8a36809f02bc2a886b9160e1e9c8ce85930ca221ac40884250846102c0518afd0736119c57c400d8102162c0ce8117010200340d585510ae6164c4358f57000e0094033804f07ce035408782030ae6164c4358f57000e28ec59e8b2b04fe403c1f28b0b0dce1bb40a2831b046a2cca087c573021e080e35c81fd84f2294a087cb3d0bc62ca206acbd51dc62cea040c00d022e065c012858b03fa043c10180d50aa2)) (q (ReplayFast.packedGroup 6 0x85e2a791ae842b290c5c88b8d042a118403142158ae200345c183d50aa2143c8d693588417015451d42078a92104a101cf1116d907e622e8c5883db141c5dd41e384d62d920e5c50f169900de0c68036837b09ac5df41a1a1aa15c428791ac81ab09ac1318b1e806f068401b8b4080831c0c425866f0f6100de0d08a3d03420104569814b16a6143c00380370bba199201bc3790b1603545ab80371692154431e40d58ace19ec23083f2808306840de81cb0bba01040a5856f01aa0d1c1cb8b5116963e7c9368b4881ab17740ba828101a901060e583790bba01020e5c1cb02962d5c28783570e2a3a0c918858f0a9e49b467d41cb84ea32e42a98cb9010232ea0decb53034309a40d08a3e835b118400641a58166130c25841a184d206841a98379034a02b452741a586f2020c230800d07aa12c45288a55148e1c542a8923083474d9421c9284834309a41a981a10296001c2b784b114a2294c2a98081015629541878a39060a1d2c52041a184d20de45288a530aa6020454385dd151506663918c20832b09a452a4191947e060613a8b288153030c2b5882f1ed22032041c79d00ee3fec041869b015100c630a803081d71e7407540ff8efa3e642f480fe82cf118c01340138ad645ec009408586760a4c0fc403187a2486c8c985370061020e3ce8495010901de1e8879d00ee059c398808282fb1ddc9b541618f6205820bcc33b0879043e2b18781021e08849814161a33a0fa44174033843a0dd42e2810b1ede091c019411f861605f2082c1a103461faa060c6ef0696175205cc72316f502c624284a4815f1bb424291788117022c0828b8a811709ac058406996761c5459a403796a61c545a6403597aa1c545e14027806a11ac0134035804e01a4057932f004e022c03480af252a2f2c5d38559006a29340a08b63043a0d9c58093bf179a00dc5e440af8116063c5d380af179615645a7808b004e2c0405c8a4d02822d8c11d8bcd25521fbc7ab882b179102e62378026815f022c013929500d3009c05c8027011603045d38069031e2cdc5e58b0108de29345e486ef0eea22e4463823b179a45045bb81cd100d01a6045818f160205ac060808b004e1e9c9d58763166e0d2414e8367174e2f240cb8a4d015e15ac8ce882f0ca219ac330816116ee0d6c034828b04162f345d9870d0ec2179410b881f109a4be408f4161966e293404580270f4e4f2c403411f88ce2e62060cb4f01162cdc12f940e81732d8c0a0846f1499022e5c48ba7004e2f242378a4d02822d8c04580b91796156423f86ef04ea2c0424e8b37008a2dda05cc08b17122f24013846f149a05045b1830b017208dc5e683570bb24f8c5de8823101650145bb828b0e2e4a3205cd1a5004d022e5c4802708de4c7c526406981821e7408f8bbc804f022c0348027179202e452682e50f422f340b08179169e06040c78b0083030d9c10e84e7051205045b1836302262ddc38b8fee822708740de811303b607641ed87551edd05e604580b91e9629320b0c08b178e02e49d88a4c823f0b741e68b6310962eca05cc197004f022c5e38b89004e0a04526402781162f1c03480b9171215ac1c6812f018609f41358b1d169e08740f480271ed22ddc0d28b6306860bfc3ad828b055a209205cc08b17122f1c13b8b368117066c03480b9023e2e2c04582a7020a2d42045c11f17162f4c59c808b04ba2d42045c11f17162f3c59c81911606022c46392490e2e05845bc408b9672208c045816184de058208fc179165a11b408f417988da05c613b8178817305c405c8b51171609a42368a4e82e311b40b880b917162c7c13d8a4e82e301a405c8b8b179e0a9c5e9821d0ec605c40c88b03039a2de438b9249119a234440987c71db20c9c96e417186160c145b2820f16f102e62d080b882db187c0b8415984d62d4a05cc069033202b423281810b3a15ec0c8821d033215747cc877d02b202e4991824102da06520acc21d1f32199c3be85e923561c342d580590db60db42208541063a023c098816302b1065610e86670ec6012c10783a303a20c820c0c55d1f32087492886670efa17a40d686f9023a06542ce8180837b08741b68740832b0aac10e816d0c3220320c0c13d085a130424583db01c60f2c17641718c362c820b7c7dd030e07b20accf0b099a3c5a095cbd7061e2c92084cb4516a60c3c58640ad815a2d14064c6eb147902b6135826d148501a60348109178e02b459b819704f22932056c16f02122f2c5d38bc700d20564526814116c64f8445c80ad179a063c1c08b0126b62d3c10e93e4815b01a40848ba7178e05645268bcb0caa05045b193e111820dac3b2881d11723d4c2ac818f1602060405680c902e210942058533014e16145a7854b043a0ce4359812b012506060848ba7178e05645268bcb02822d8c9f08bc904fe2c7445f880f1e5a2f2c377834b06723f5414481a5055e0c040e68b7682df04241728a4d02b3065c0344109833601a2073c27f164501a60348bcb01ce2f42034c069021205645e3826b247a2d3a0acc069021211b40b78159175105be3b2816f149e06045bc8371179e065413a8b390ab211fc5b2828f1eba1baa0c0c195179e0d442ac8347060a3b647b5849910462ed437386ef1ea62d949378bbf027e3a320b7c26b02de06040de819115e106060c082750322) (q (ReplayFast.packedGroup 6 0xe412c40e9831a01d40c7803d09960a7400283730b16149ca0f8e55024616544358f5702860a3c0ab901b01d205462b78205014e05c4052414386424d1c7858eb102064012091c18d031e469c957912102a23ac40818321200a3c2a08dceef1e5613547a140d197aa2f3c7cf8baa80eb048c068858b018a00f4265829d000a063c3d987b101f2063408d8373204a03741a08223039a12ec03a804c82470a7400280f9053a001409190251f6e436a06ec28f01b9048e2c5818f0f61035602681f52759034614e80050b16063c97e87b0818b1d943b187aa816b074404c403d831e00f201cd2ab007102c620a8675005d023614e80f9000900f60c6829d000a0f54006837309ae469c05a92af07150096265941f0a5e15442a384db16e1008e5e78b79079a2ed2007c5071745001601e802300b600dc012800f032e02c418a828f06ca079c002808d024500165828b07000a2c22058c365062a065c14781ab011a21a40af80b1014603ea058cbb514924d6c5dd408d9ea6222493b8a54801f00f411d8025007a008c02d8037011a003a057ccf524a62eaa007c197001d02960338ba8801f03ec18a828f001e448c942813f02b632ac052913903660344057886910d63d4c7ab9277149e082c529400f862a0a3c2b784cb283e0354434886b1ea6213c062835f24ee05ec5288a53060e29240a280b1001e04bc30940c5960a2c1c0578178804b00f40cb803700b6008c01e81430346009443480c48113022457e40c589961cec0f280fa804b3d4c46380c5004a2c220f2c4cb02c6162c34c87a70a4e507c7778f4309aa3e6c79541a3832e068a0e5cb7b26ba2f5a0d1c56f035603147a9886902be02249298095034603ea0d5cb03160a2c242878d3f2669050e0a181970079050e01e823b006e008c01e82d500b603ec4348f53018a050a0bccafd083a2bea091c86901f715bc7a685930aa62f5206ac15f0ade132ca0f85910aa62ee2062d26f05f22902057c56f16062c14583850f0aa63b8c2ca8aef10d649b4959884f015e2bf203bc7650b0a434201ec037253600f202acb6d26ba2e42020c58b171a01545c2823700822e445c180738aa2068202ac54f079a06845b68077172100f6011805b006e0154062803d06a6162c07080bd04d605e45da82690a0e293ca1380d5029201cc5bc403d97162bdc5c782c11486154c1af84cb0b1603845c280fb02be509c01e886d02922e443e28b6d00e60dc45898b8d074a1bb430e8756818b0154011805b006e031206fcaf724de2db2062c58b01c215ac06280df176a153c0af8507090a041c4358a4f109e12f41c68ba9025e128c1cd812281bf162c07080c504d615ac265858b01f62e142a7815f090a041c43584bd1486213c5c1838d025e11a4251839b1701031605e8af6814f2e2c5968ee3171d02565b8935d175d02265b9935d177501bea13814916f22db413b8b2a80ab022c02d40238112015401180950b161e9c73c86990ea22f0432b85e716ea46bc2d64055811201540cb814a80ab016c0118b3504c22efa011c0df046a022402d8037035a06ac02a800d085e008c03784a70aa6153c0bc935b1afd01be0fc800c804700340d5842f0046029c183402380aa06ac0068569000e0d7c2b9810723961644a138869028a117446380090046031451d8a5504320d3416b806e8357130c00381cb0356153c0538ad904c22a12053c57303ca029a0e5c4c3001a06e622e81b6835700343b1856900aa001c1af8573020e509c8e58591028a21a406288c714aa462c677806f0e2e2b8a02ac00d085e00342c085f9001a001c2b981ab0aa611740db81070b2221ac7ab8a3b00aa29c456c86ed15c506ae006845d036e51140838a5282872c0c1368a3681bf022402d8037035a037a031caef160e2bf40318b0881bf08d40038aef001a037c2178b07160650540ea40df89862bf42a784c3282a1d8c00685690b16037c1b0803d24622b1c61d87130e2e1a1460a845d02aa003c2958fe30285037e0d58b088113037c044846f07a9037e00680df08c60f5206fc0df001905e62a9854f1af9037e01b8463243d022602d823d046a06f45c3405b968200dc02d819701122bc406f80b716a614940dc40df88c2022606f80b715e22d4c5a88b490ade494c2a8852510d221ac5ab8f531eae49bc5a182d516aa05e432a85f70111037e06f8b53040e001c0a5926d2566072c2b78109025e1644435884f16aa02c45a5420795e2062e2b9817996a22c9c7718b548213154c2a78cfa81bf2d4c0d18af10ae6159c3b1818b169608cc43488c7076e10fc5ab871716860c540bc8154818b034c1b2828f02aa003c103872d09e64e1481f864d0071016e01b823d00b62d1406f800d169a2bc45a98b490ade087c1aa85510b22509c0d0886b02922d5c7ab8b4300ee2d5423e80ab018a45dc37382fd0212194479b8b2681bf11dc02dc463001a2d145a68af116a22d2410f855100b6052406f827d168601cc586423d806e487a10fc4cb03962d4a01bc18f006d018e1a6821e806f018c01b8b4480c7018c01b818f16b500162878715000908de3ce884a80c70634031423588c60032114c545045108be22e8b9e80c7063c03142298ac2183c263421584c228ea031c215006e17740318a428443143c5c64215831a085210fc571072d085601b818f0429) (ReplayFast.packedGroup 6 0x1489181cd0446056c03580ef0c2501be5b88b2b22ee2df2025c1b515f500960068aff174a2efc59a84071785008e2b780ae8007000c011829d000a009418b804b16160444596404b809609bc026c277163d012e5898273171500963b1820f04460a3c0ec804d039a4eb2011c019002a00340b18003053a00142c5819d0046212c99e802480470034a0f8022804b4d94942813f0e062b3c08580bf02d21a042f682cf039e0c82011c12300960094011404b95ee2c0c016c27715dd008e037802186aa0d6c5b64003800600543b1800d00320a740028155044607342b585e7062a0a3c03593ad272a013438086fb21e601c404c4003800600540cb801b90960a7400280b71f3a00e2001c7a10706065c00a800d000617ac0d24003802a006405b829d000a165443488c70172006c010936520764a14381814f19a2000c2da8114804302dc04480210a9e09e4011802c8037005400d8f2926c9006e010804b003501b60b68b1e80d70a3c036402d987e30548d78c3a802b118c016829d000a3e7414e80050b1600640ce802d04720054425813f00d601dc1138075026101de2828561090e4a3c55b80970c8203b4a10406b805a162c00c819d0bce005421781310e761174294807e805b00542c58019053a00140ce8367018a0e0c035802d0f5501d684c91250a1e3b8c5ea402da50a02ec8d385850d663b5c245802d0126073c0ad406ba50a02ec8d393650e0616fc81d823100e2021200ac29d000a00547ce829d000a01ac0e6858b003215a400a819d07063d1c14e800500ea161420890db00ee1b0c24981250c2501d68d38569002a1d9414e80050b02104435980b509da4dd2035c58b0032469c0ce8383002a0a74002806b051e448c0e3822301dd01ae2c58019234e15a40ce8383002a1d9414e80050b0a104435984ed26ea02d407880f702c6124c074404b84fe09c459c40158032162c0ce80150bce162c3d58015062a0a3c14e8005039a469c2b3817d272a4eb438083b4802b020c00a8039026100562c58019234e0e0c3d580c5053a00141b3804b0b161eac041801902c6507c293829d000a0d9c1c191a700ea046c7ca806b03ba0054782845d162a014c093407581e203dc06a404b839e074405892af00ea08c4112804a81070a7400280830ad2469c21080b481630d9c7f1825703a24aac1d780b0816b15fc20883fc813f4f945924083853a001404f85e70472020c7ca938481070a74002809f0472179c0dc86850b16117429580970206020a04fc29d000a027c95791a706361e0c2c587ab053a001438086fb025202d478941298b161eac380829d0592001204fc58b0f560a740028367013e171c33a808507064daa04fc58b0f56031414e800506ce1c0437d8129051e076c04f41298706162c3d586fb0e020a740028367234e04a408d811d01333c4c0ee80988253162c3d58701053a00141b391a70eee4e6c19d93ad0769049e3ee816f030e0f641f54123801a2efc5c38277166904060808b3e822309f459c4101975e1ae45ec40f984ea2e3a079c21d022103b60a68e8a81bb2c541818b6e81732cac7888b3e811b080c5c8408394aa2924520854f057d01fe00e8f428073132c39d801d0079006601c846f003100f62c58527283e3d0a00ed02901722f5a00cc019007200f4265829d000a162c00e81f10a4e507c72a820f04a6132c2c581f10a4e507c148807f05d2491203fc1cd051e07649d68f0b041a19248028eb0803b00e403f8019053a001414892f1007a132c041801d2509020e265873b283e008407c858b0996507c2938edf0206040476884bb20c20fbc0464021948229543e08a508033006401c829d000a162c0c780f9039a0a440fb80dd0f59006603f8039007a132c14e800500320a44942818d003b12ec9224019807201fc01e829d000a063c00c818d01f2132c1b981d10042162435183d7204a073c8da8fc7003a08c410082128043132c2c587ad248a0a4401084bb039e013200cc18f007a132ca0f858b0a4e00e403f829d000a0c840c6801901da03cc0c4819f0246020c1eb93b3264d048e190858b0f5a006c2b588a1255a3c1200cc039053a001400c80dd8b120f5c7db90248033063401c829d000a0a44190858b007a132ca0f852706e61eb400c80dd0035046e9c8833b044603a69d681de803729ec5888b25235e2c8200cc01b003204ec9c8804d06764e0206ec6d123e63c12035c06b228a4e44264932080ff118401c4075a34e06ba01cc29d000a03e414e800500ea00e401e84cb0b1606340e680e90aca4a1409f807f0eca16247fd922d204a037419c86a90d5e4a9c25d873d19521bf4114407f853a001492280e9007a132c14e80050072073439d85d7027e4a140c68373024e046c25d821d1f4606cc121807f0599046e14e8005007a132c01c81cd003a03a409f85650236117400482d30e0a0eb208dc03d0996162c29640e9853a001401c81cd00ea00f4265858b0a4e507c72a829d000a491401c8239031a0dcc093932d203603a408d80fb1f22054208dc075007a132ca0f858b0a4e0a740029245030a39542b484110a9604a40b240e986e6406c72a932d0ad620bc102841126f50236265858b0a4e507c08d404380862e0a01cc08d053a0014922803d09960a74002818f01d20dcc09f81f10642049c0ad937f2036)))) (q (q (ReplayFast.packedGroup 6 0x19c03188b881374d7409080a316f101ae01685732826128200fc01f00062d7c0068061974a17645d5401f805a017c0018573001a1544237806116c24d749298b5910d207a402e801f165101860168573001a0d0c0308bbf24a609dc43480d9166a504c5ba406186861544016806100c6154401685731f79018e9ae805d00d6007c0f54061805a0d0c9ae855106c6092c2b980fd0456030c0f48f6f16f224643289253067a3fd4610886910d60184437405f80be2d5c5c8846f0135017e016806308de031c02f809181222d2202fc02d0aa2017c2a880bf005a15cc07e805b121a2d441a1925304ee0cf47fa8c2110d221ac43786bb00c31a1c34486bd1ea601742cb806100d500b60cb802c81af068458240bd801a2efc06b8092805b000c006818d15f62bfc57b8af30ade02f457880db1606178c9298b0710ea1f1c3ad8af503d200b206dc18d15f615440018af315ee003457f80db16120374583847b160903760018af3068603ac5828af506a201ba06dc18d00062bcc57b800d15fe176458240bd831a2bdc23780bc81af178c5e140d596922d442f18b54818f2e0c5a28753171502fe0068b4d177e1d4c04940bb966a2cfc2ec8b3a81732d345aa847b16a502de5a680b5968a2d5c2ec8b5281631ec418e808f003a4e8a057c35300dd02b62b98355023d02a667b8f5b232102962a9875f06aa15cc0b5834326ee164c126886b10ea0ccc7ab87c726260a848e240618ec201840b584d3028e1c6c3de840d01b61f6c10d868d08560ccc1ce81a70542177a051c3470aa615cc28d8ae0810f158c07f8087021d02860068afe813f00345c340998d6e02b204ac557056101de9dc8076812700345d2406386aa018a044c4ef004d02161948026800b0a7400240838af2161a03bc33b05ed01d62a7856f0f861bc2038c5731dc6129c2c3406b8ae201aa037c56f0a1e170a008c411002101b62cc815e80d70d5c274406386c60d7c67640398ec2143401c405fa6ee09440bf405d9ea6231c268939280430bfc0104057808e176469b40479e223d3c3ad403b8bd2004201cc00b0cb601aa014c50f005100d608e80e304b1007e1aa83450ae616442748035003e21a201ac3450ae600ec2c840318d461e74018879480530d6c0a484db0a5e509a010c149027100663d393aa802b16242af922c8007000c14e8005003600541b6821d0305005600d8003053a001410e80190b1600d402b80391ef2011c0068329044e03843c686510052008400a8133237a0d1c3b988b911863d4c46388470b2e164488c924900ed00a60068aff15ee01d4014403980060a74002801b22d2015c01a858b0f66000c00c805f00ba038401c405f80ae00d42c587b300060a74002801b043a031c7b4832124da11d432081b70a563cd478581fb00da037202bc003053a001400d80e500060a74002801b006a45a402b405d801a00d4001829d000a006c10e8b87177e09f43158b1a80af000c14e8005003608742c587b1015100d60cb801a80532c242f98af480370a7400280030032162c00d80570339006e00c858b033a000c14e800500520c6c9ce8003053a00140148367043a00d42cd831b0296001c00c873b003a0e0c02f801b1e023ae407d81ef10d2027c57640358032162c0ce8003053a00140148383005208e4079400380060a7400286bf006901060068a76806b01c40068019044e017484c8041006a143c5d586b917a900d60318041006a01c40068019053a001457f80b7178a020c04488b880c7017400c80630a1e072c582406380e20104194800d00322bfc05b8bc1178a2f0c0cb80810029010601a80a3000601c401a800d00320a74002858b0e76058c2eb8acf00810176038800d0032089c01a829d000a162c02e806f06521644434886b118e3d5c0258063033a020c0428089175e45dc59f408986da045c9f2408597aa340c5ec4083974a2f0c8bb8b3480df0174051803480bb01c40068019044e00d4001829d000a162c39d81630bae2b3c02083290b2221a44358f531eae012c037943524de02245e24041a50a1a649b2819d00ba077405f403580060a7400286bf00e2003400c8227000613bc35b829d000a092ca0f8035010601042c8886910ea3d4c3e3808516122f1459f926f068a2dfc8e281cd025502160018071053a001412580190d6e0034a0f8035010601041138357010a07dc044c00d004615442c8923110d2007446383bf178102160068b0515fe1a5c0d0408380e20034a0f829d000a092c00c80030d6e00d43d381e7032e00e405b407f95fe143457c407783da2f1203acafd0a0e2bfa035c16b0b2221a47a9886b06c62b1c91891e527260b9c32285ff0e36134c2d8913b0142103a031c29d000a0a3c18a8d46806b511c031822702d61644035886b0ec20d8c7ab8ac7246217fc01a8069069a002c3b882e70ca6174c347407188c2000a035cbd717b22cfc3418bba80c7018c582404180322bdc5c3804106c62e4202ac58b042100965e88b3d04ee2e3a011c00d012a2e9200ac055170d000e00c801500060ca4012856f004621ac7ab806b014e029413b8b3d01ae2cc2035c01500060ca400c8025004621ac7ab88691ea6012c937806f051e0a74002836d0ade0c544448101002a000c1948019004a008c4358f5710d23d4c025926f00de0c54147800d053a) (ReplayFast.packedGroup 6 0x1ae004803e80a7002401f8af10362153c57e403f802a2c22010c01500122c24578875315f5002600180a100d600fc01080ab00a6111c217857306c604242b4859310d23fd4342833d01a610442bf81bb03824664004851303524e1c0658173228e2b5a029c053015602740104053804202ac050806b014a0d8c2b9859318420cf47fa88690e261a147a99393028a034c098803b8ace1d8c208857f08ba07148cc854b270e014c03c80cb00764bca055c0a10a4a01ac5a940a9969601b45aa40a58a9e2d2a050c07500d7008401f82f900d64d6c05080a51ea621a42ca842f224902962a78bb48143129c01f4091a80204c2035c03f05f23d4c4348021094e0244035809d885e04c2035c54f00d5024600a8f4d17ad01ae00a8bba807f28f4033802100d6294c01f809080d7293c25e821480cf005452a402180ce01ac5a4800d026200540104075802a2d5a035c71100d64d6c5d4406b8e2200545d74067947a005452a8a4f0ea6291a014c06715810056001804d005200540c8806b00e900a6014801516b501d60268074811715445af4075802a00dc03a40659706178c5c74015809a01d4032801527922f3c0148b8d05022942032c04d00ca00549e4808b00ee4f240a58f4d10ea1f1c67b83531f4a0322045c065002a4f240148a431716074c00a80650052290c9e48b8b00523e9408c407782e2293c13a8b3880cb013403a405f8dce1a4200ac04d00be01941a5829d0052001c0a580870ade11ec0368b8d176e01d400a80d10c9e09a405c40158b1204f40148b8d0b164acc09b826916a6005419c8c8106f5019e69e87111839019602f806516aa45a402f806516aa08745ea8029171e0d0c529800705022f4437480d3015a193c583406580be00a45c7804d17aa0d4c67b8827108e0d0c0a583a1015e2e7c22e808480bf013402f8a51167600a413a8b8c80bf019c2a980290b1611ec377813100be02a424e8353013a019459582751481017e033919108f604c400688b900ea0d2c3af829d0052162c59692fd085e1174219805f213a14ac18e808f1c2101d6014921e80cf2cf403a802901f1017e5a2805f16d900a60268067005201ae00390db00ee0ce2014c18f00ce4e5c014823b00c7000c5b48b2916ca176c5794029831e019c9cb808b029615bc035823b00c600cc014834b08f60342014c06700522df40e680e6811701ac00680a1088d01ae033808b04761d940508447014a02ac027857300d5013e2a98ee30b26013c59d40ab8eca08ec0508447014a07f459e40a597a22c0c5e7834b0ae60e5c9088bb4814308ec03180330142028e13c8b3c814315bc771847b1675022e10e836b0eca0e5486d86b30b760f4c9af859e80cf0b54045819300cd027e2b78bd1021a2f3a033c067000e022c04f80a1006e09b405c40a1811600dc033800700c6111a04fc067000e111c0458037047600ce0198bd08117019c0cb80070116026e05c805a8117019c0cb8007088e15bc002823b0eca022c048809b05822bcc03685e306962bf457d8ae10aca4acc06786510b0a10441f8409b832e001c04384468123154c0df8a4e8117019c0cb8007088e2c1c5299277094e3d4c0428869074208ba043c063147d01d60268a5280df4644377830c80cf063c11d876500d6019c0c5406b80062c145798b0715de2c0c23d81d5014203d4908941480cf065c001806700d60b0451f406b8ae6065c1a5806b05823e7c5288063148e0e5c07a9211149101ae5e78a4f23221fb417c406797aa294c17c84a71ea60214a238869085e11745cb859480c7294c23d8a508037006c51f40618ade155202fc21906b100a6583802917a9007e230801e809b118c00f404381762cb2019c47b179d00c65ec847b17ad00b60428b5f175e2eb40608baa803f065c00f40218aa22d5c2848b52803b05d40b19435003a1cec779814916fe06845bd401f8006007c0108b8316b600b42b9846f1716178c5c78175013e494c4348f5301be00c45a28033165a09cc0a94031804200b40ba809f170615cc2378b8b24a621a47a980df00062d6c2f18b8f003e022c1108b8d00062d6c0438b8500ea04bc0964021800600b4006802116c200c45ac802916cd00c602f8021000600c45b4802d0ae600345b083550086143c05581cd02b90086018802d004200345e18491178100861a18031010a00b41aa857300de00845bd804380be010c59d826f039a2c82021c01f22d2017a018c05f005a0d540018573001a010c5af8b610aa200c45b2925304ee0cf44348b2901a63d4c2e2926f16b100c602f8031003d010e02f802d003e15cc0068343006201345d28ba900422dc40198042809b1544016801f0006017c1a180310ae6164c43a87c7238a0c240478033039a0134585405f88de017c001806680bf11bc02f802d0ae6035413580a517a1017e006805f169a11bc0de405f800600b402f846f00c22d9413b8b2880c301845a4825d166101861a1806080bf000c02f806300cf078c02d406380be02441a1805f005a01861aa855100de05645e7405f8c46007e00f8b91005a00345e2800316d60d0c5d7855106aa01bc5eb401f805a0d8c00f8b83013e00962a881a11719007e001800d003e01845af401f803e000c016846f004a2d940518b68804b11bc00f808500be00b42b98343017a026c03580250146)) (q (ReplayFast.packedGroup 6 0x3f40068131003a00445b3804716f500460078009000e03f40068131003a004c2b58003000a09d40088b3a803b0d5c00185d90116068200cc28102ed004e00380fd0012000c0028037003201dc1bc836d0092004a00cc00906f200fa009c0150b161ec441781612356087402c400980261184009800f000e03f40068131003e1e9c417919d031e19ac33087a7001a005400c80090046154400e4019800a00643d39295001a000c9e582090e1a1b6401e871500d209c4590401f800e003c07e800d0262007c00180130ad600140088b2d00aa09c45894013804a004c5c58039179e001c07e800f0a4a04c4217800701fa003c292813106c6000c01d8bb4802701340218005004a0ee40078003031e004c2b880150b162d6c5b68b2d171a1ec4047831d0692467470f8ef7181a10e41168ec4809b010c0128005000e03f41dc800f04f2013404e805a80bb304c7de403b8a9e145401d405b96762cac0eb82171665015e0c78af280870094021818f000e03f402b813100aa001c00283b900b610bc02e827315d901761398007001e0d8c00182df071200ee19e8ea91fea509c06987130d0a051401d405b81fa162c59d8b0b085e2ccc22e8b2f0a56025c320807c80af00141dc800f009a0154139805280ab0734002405396421494576404d95de149459d4043800a001c01283b903a500960078003000e00140128b5b16ca2d7c2a8818f15e6323c13c8b28803f0054046801f170500fe2d18006804b001c07e800d0262003c01b8025179e2e2c2928039831e2c0a01bc00701fa0034098800f000600542c580b1031e00249ae852516f5002657d8b050012510457a4025800e03f40068131004a00dc0c78007001a005413c8042806f00140e6818f171a00dc4588f4c806f00542c58b13171a088402f8736804b001c07e800d0262003c012802904f22bba014c0050a4a2cec0e6827316410096002800701fa0034098800f0042044c57b4021800a0d8c292802505c22eaa007c0150042003c0188028804300540108b091f0e00545d78551000e0034030859310ea1f1c0108b0900062dac002875b16fe00c45e9804504ea2cfa018c281000d00a600a8f890043001c2b98021005200540018b6b17b20d2c07e803117ae111c1cb8036805305d400380fd0b1600a40ce4037885e2eea014c007002a001401083b9167e39e413c8bd2804315cc00a800316d6001c07e8005001a2ebc09885510b2621a47a9926f16fe00845ec81010bc6006c5e94021802a001c07e800d02622ebc2a885730b2621a47a9926f16fe00140108b3f04ea2e4413c8bd30f4e4f2c1388b24804305d407e858b0226067200fcff30bf5006e155821d06da091c0ed81ff00f6090a007c46117a5001e0268007002a000c52a8a510036294c04385710696292c1cb806d1491001e026801b009a003c0368131002a001c0c78a3714aa14945284007801e01b40038130801f003c00f800f002a0084003818f1cf228dc52a836300a500860d68a4a800f001c03340118ce204d410e81cd2505003e026829d00ce003c0c78011149629240598a37001a153c22683632396509c342923101a60514389803a802329245288a370a9e1422007c067053a15ac00a858b0f6220bc8ce85e9000e052c525801102c1001e0148a42800b00140c78005031a003c01c8005006e001c00a80b4801f001c0028b51031e00140c68098800f00140c7803f004203f40078007026210bc1348b8508c2153c0d88b8a800f00fc010800f04d211845c5845d050e2e0400388ce807f008401f8054804b00945c1405584d2033201fc021000a03f400683d5001e00dc01f855101122e0c0248056807f03f400683d506c206841348b8c805317645284021800a063c002818d0052008401cc1ad026100a60078361009a008423080528043290c1358a4e801f001400a818d032a05d400a8f88800b01340024007908e0e82002c005000e2bc2004c50f1609001e0048005000e003c0e48361029600842a980d6804311840148b07252a0082014c029160d00860a5836114f20084601807318110086010855118361764613402186c20684010402986c2052c34b81a1252a00861348028801f001401f4007946e0016010800f00120014003807900b615cc35b807500aa106c2398b550aa60d2c5a38039164d01561b1805b0b1e2d245aa800b0bf5001e0038021000a026a005c34b0ec215cc0b5886910d6231c02e81051eae1e243c3800b0ee21c7c38d802d8c8a1bcc15c4005801e01e40028021001201543888461002a00b202ac005010e0086007800900aa00840358079826201b6217800c80d70d8c0358e7916a601cc5a4406b8996016c00a80b680ab00242c580550e2201ac108809280d7002402a802105f21fcc467871126b2487c73c8baa80ab0d7c004858b004201545258211001901562c5821100a729440398a46804300242c582110041003e004805300aa11840068447001e02a402d400f801a003c223405580a60024230800d088e00145248a3f00da294a029c05300aa0022029c00d0262022401083630342014c5a9800f81121c44007810680a702240108363001a04c45248a3d0a0e0e1c12891ca804300545d78b570e222952004c009160601ac029809d004101ae010800900d62bc42658287119e211c2ca845d00fd) (q (ReplayFast.packedGroup 5 0x2c72005c003149900260018026800f0c0404a40058282000e002800700060044005801316b6002427a81808013003c004800300162da42a9801316b6001c07e8005001a04c4624827b0e462c3c0e68b588027003c0058003000a00440098b5f09ea2ca40048b6912261adc125808300ad004e008800506ce0024001800b16d2003c2b885fb0d7221a4594821d00324f945ac804515e5002e008800f000e0014009800b002a154c00d84f50ae2164c13a887503e62caa00dc00f001600542a983430026004435b800701fa0014125800d0262011c48c8b710bf605fc624886b0e3e1c6c7ab8771005a1dca00ac00b001e004c0048b7d000e03f40238447001a1184008400b8036154c0088009001e15c400380fd0b26002c0d68446801721a4463801b0aa6004c00886b7001e001412580151e2202340c78af506c6002a00dc009171e0024009818f160e2df400793cf17a90066007835d0022002400380fd000a052c27a8723010a3082009c00f000e004c00c801b0aa6020413a8b3a80370024003827516790066009800f000e006400e818f0aa615c42c9886b1eae464459d893d0035007600c8553001e15c42c9886b1eae46445c6401b80e22c1200cc0130012001c002823f1679004e002801b0023003c00380fd0026004400e81c3008e052c03b40118012003c2b88021014e004400c800917a2008459c8937001e15c405380050496020c01c40198042003c2b8804f001e00240098007003200142b88021014e0d9c07e8b3d16fa0d2400f8447031e2c1c217944700b9007e0078013001215c401080a7002a007a00cc571003202f2010c0130012003c001800701fa052c011802116d22d642a9835d0331008e00380fd0296004c0078b8b16f24d7401c4021800e03f40a58009001e15c40028019019e00841a58f7515c1008600380fd0296002400a8b8f003f04840f040198ae202142c98869118e3c445be85e316e1004e00380fd0026007400c8076803b000c1408b648033004c00380fd0296002401880328027002400785710026029c0088007001e15c40048013014e00645e889371672154c03880388033001c00785710012004c02780a28027004c002800186da087412392b3019e0904304800100a2200401a4013800e001400981cd0031004e0048085001e15c400380fd0b2621ac7ab8869118e00340988003003a027c00980650052063c025401d96d22d945af802b16cd004e2c5801500121eac00380fd001a04c4042800f0ae2027c03280212796063c0298b05160e01040374011831e018a004c01108c2001400380fd00220ee403b8008802300240078003000e) (ReplayFast.packedGroup 4 0xc401a80370092002c00080090822132c0078029018a00ac07e800301224acc0088021000a04bc00380188017007c01483790f660de407e8038800b00040098047000a03f4179803c800b066c07e8003005a00f2001c0fd0f521e9c0c780050006004c3d0802726b60052002c00b0f421ea4002400b8f521e9c024400584560024012867b0ce6005a001c0230006004c006919d0f4200cc00e80270082003c9e7801880070674011919d089e325410e80330ec600ec01f86dd0b9a07440174001800600242308031001601140078005003a006c0c7802705ba006402180010011010e0048463006e00c4021404980920092021c0430049012613c8044801b073400640018002011e1368022808b00c40094043801609e400940418012117c00a400d801a09cc012403f8eee4a0a01ec029001500ee10e8367068100e6005801f001200e401183b904ea009201cc00b04d2007a01bc461001100d6001800a8067000c002c005001500c622f8008805b39e4004402b800a0072001c00302cd005e00180168053000c172402780062c02012c003166d008e0018b4e8043000c5d9401f80062e2200ec00316c5006e0018bbc8033000c5bb401580062f32009c003178d00460018bca801f000c5e4400d8006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35762 : (runProg 6 (evenMask 217) (s35762,get4 s35762 0) p35762).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1.H4 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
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
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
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
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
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
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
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
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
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
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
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
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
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
  have Z2548 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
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
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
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
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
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
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3958 := (m.poolC true [55] [16, 32] 0 1 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4059 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4069 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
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
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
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
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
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
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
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
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6505 := (m.poolC false [27, 43] [12] 0 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6529 := (m.poolC false [27, 63] [12] 0 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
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
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h12 h24 h64 h76 h78 h80 h83 h88 h94 h103 h104 h124
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u83 := posOk (f:=f) (i:=83) ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mpr h83)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u16 := (R u80 Z777 80)
  have u19 := (R u83 Z936 83)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u40 := (R u104 Z2030 104)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have u81 := (R u113 (R u83 (R u65 Z872 65) 83) 113)
  have good : Claims4 f s35762 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3496,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u83 Z1017 83),Z4620,(R u83 Z1017 83),(R u83 Z1017 83)⟩,⟨(R u104 Z1861 104),Z5231,(R u104 Z1861 104),(R u104 Z1861 104)⟩,⟨(R u49 Z2587 49),Z6380,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R Z163 u12 12),Z3794,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u24 Z1221 24),Z4802,(R u24 Z1221 24),(R u24 Z1221 24)⟩,⟨(R u104 Z2082 104),Z5368,(R u104 Z2082 104),(R u104 Z2082 104)⟩,⟨Z2783,(R Z6747 u64 64),Z2783,Z2783⟩⟩,⟨⟨(R u24 Z356 24),(R (R Z4055 u12 12) u76 76),(R u24 Z356 24),(R u24 Z356 24)⟩,⟨Z1417,(R (R Z4932 u12 12) u76 76),Z1417,Z1417⟩,⟨Z2240,Z5575,Z2240,Z2240⟩,⟨Z2990,(R Z7566 u64 64),Z2990,Z2990⟩⟩,⟨⟨(R u80 Z755 80),Z4276,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u80 Z1642 80),(R (R Z5002 u12 12) u76 76),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u109 Z2420 109),(R Z5857 u124 124),(R u109 Z2420 109),(R u109 Z2420 109)⟩,(R Z3209 u94 94)⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3613,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u93 Z1077 93),Z4688,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1945 u40 40),Z5276,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨Z2648,(R Z6532 u64 64),Z2648,Z2648⟩⟩,⟨⟨(R u1 Z207 1),Z3850,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1311,Z4831,Z1311,Z1311⟩,⟨Z2157,Z5404,Z2157,Z2157⟩,⟨(R u103 Z2821 103),Z6851,(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4083 u12 12) u76 76),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R Z1464 u76 76) u124 124),(R (R (R Z4949 u12 12) u76 76) u124 124),(R (R Z1464 u76 76) u124 124),(R (R Z1464 u76 76) u124 124)⟩,⟨Z2270,(R Z5614 u124 124),Z2270,Z2270⟩,⟨Z3017,Z7752,Z3017,Z3017⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4360 u124 124),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1735,(R (R Z5020 u12 12) u76 76),Z1735,Z1735⟩,⟨(R u104 (R u80 Z2481 80) 104),Z6016,(R u104 (R u80 Z2481 80) 104),(R u104 (R u80 Z2481 80) 104)⟩,Z3294⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3651,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z1142 u88 88) u94 94),(R (R Z4739 u12 12) u76 76),(R (R Z1142 u88 88) u94 94),(R (R Z1142 u88 88) u94 94)⟩,⟨(R u104 (R u103 Z2004 103) 104),(R Z5311 u124 124),(R u104 (R u103 Z2004 103) 104),(R u104 (R u103 Z2004 103) 104)⟩,⟨(R Z2679 u124 124),Z6584,(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨Z285,Z3877,Z285,Z285⟩,⟨Z1348,(R Z4856 u124 124),Z1348,Z1348⟩,⟨Z2184,(R Z5440 u124 124),Z2184,Z2184⟩,⟨Z2867,Z6985,Z2867,Z2867⟩⟩,⟨⟨Z505,(R (R (R Z4112 u12 12) u76 76) u124 124),Z505,Z505⟩,⟨(R (R u93 (R Z1499 u77 77) 93) u94 94),(R (R Z4966 u12 12) u76 76),(R (R u93 (R Z1499 u77 77) 93) u94 94),(R (R u93 (R Z1499 u77 77) 93) u94 94)⟩,⟨(R u109 Z2319 109),(R Z5735 u124 124),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3051,(R Z7831 u64 64),Z3051,Z3051⟩⟩,⟨⟨Z927,Z4444,Z927,Z927⟩,⟨Z1789,(R (R (R Z5044 u12 12) u76 76) u124 124),Z1789,Z1789⟩,⟨(R u113 Z2515 113),Z6128,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3328⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3733,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u24 Z1205 24),Z4773,(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨(R u104 (R u103 Z2059 103) 104),(R Z5337 u124 124),(R u104 (R u103 Z2059 103) 104),(R u104 (R u103 Z2059 103) 104)⟩,⟨Z2762,Z6676,Z2762,Z2762⟩⟩,⟨⟨Z329,Z3999,Z329,Z329⟩,⟨(R Z1385 u19 19),Z4893,(R Z1385 u19 19),(R Z1385 u19 19)⟩,⟨Z2219,Z5531,Z2219,Z2219⟩,⟨(R u113 Z2934 113),Z7165,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z560 u76 76),Z4216,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u29 Z1568 29),(R (R Z4985 u12 12) u76 76),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 Z2360 109),(R Z5783 u124 124),(R u109 Z2360 109),(R u109 Z2360 109)⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨(R u83 (R Z983 u81 81) 83),Z4552,(R u83 (R Z983 u81 81) 83),(R u83 (R Z983 u81 81) 83)⟩,⟨Z1834,Z5196,Z1834,Z1834⟩,⟨(R u113 Z2549 113),Z6224,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3417⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3547,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u83 Z1024 83),Z4659,(R u83 Z1024 83),(R u83 Z1024 83)⟩,⟨Z1868,(R Z5244 u124 124),Z1868,Z1868⟩,⟨(R u113 Z2604 113),Z6396,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z167 u12 12),Z3800,(R Z167 u12 12),(R Z167 u12 12)⟩,⟨Z1254,(R Z4810 u124 124),Z1254,Z1254⟩,⟨(R u109 Z2115 109),(R Z5379 u124 124),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2792,Z6800,Z2792,Z2792⟩⟩,⟨⟨Z380,(R (R Z4063 u12 12) u76 76),Z380,Z380⟩,⟨Z1424,(R (R Z4936 u12 12) u76 76),Z1424,Z1424⟩,⟨Z2244,Z5582,Z2244,Z2244⟩,⟨(R Z2994 u124 124),Z7716,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R u80 Z759 80),(R Z4301 u124 124),(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5007 u12 12) u76 76),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u109 Z2424 109),(R Z5869 u124 124),(R u109 Z2424 109),(R u109 Z2424 109)⟩,(R Z3235 u64 64)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3619,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1091 u81 81),(R Z4709 u124 124),(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨(R u104 Z1951 104),Z5283,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨Z2652,Z6543,Z2652,Z2652⟩⟩,⟨⟨(R u65 Z232 65),Z3856,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1323,Z4838,Z1323,Z1323⟩,⟨Z2165,Z5410,Z2165,Z2165⟩,⟨Z2828,Z6864,Z2828,Z2828⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4088 u12 12) u76 76),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u29 Z1471 29),(R (R Z4953 u12 12) u76 76),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R (R Z2293 u76 76) u124 124),Z5656,(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,⟨Z3037,Z7776,Z3037,Z3037⟩⟩,⟨⟨Z904,Z4388,Z904,Z904⟩,⟨Z1753,(R (R Z5025 u12 12) u76 76),Z1753,Z1753⟩,⟨(R u49 Z2495 49),Z6036,(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3306⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3675,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z1147 u88 88) u94 94),(R (R Z4744 u12 12) u76 76),(R (R Z1147 u88 88) u94 94),(R (R Z1147 u88 88) u94 94)⟩,⟨(R u104 (R u103 Z2009 103) 104),Z5315,(R u104 (R u103 Z2009 103) 104),(R u104 (R u103 Z2009 103) 104)⟩,⟨(R u113 Z2713 113),(R Z6600 u64 64),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u78 Z290 78),Z3881,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R Z1355 u94 94),Z4861,(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨Z2188,Z5488,Z2188,Z2188⟩,⟨(R u104 Z2874 104),Z7002,(R u104 Z2874 104),(R u104 Z2874 104)⟩⟩,⟨⟨Z531,(R (R Z4120 u12 12) u76 76),Z531,Z531⟩,⟨(R u29 Z1505 29),(R (R Z4970 u12 12) u76 76),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2325 109),(R Z5747 u124 124),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3060,Z7844,Z3060,Z3060⟩⟩,⟨⟨(R Z933 u81 81),(R Z4460 u124 124),(R Z933 u81 81),(R Z933 u81 81)⟩,⟨(R u103 Z1809 103),(R (R (R Z5048 u12 12) u76 76) u124 124),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨Z2522,Z6148,Z2522,Z2522⟩,Z3341⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3758,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u24 Z1209 24),Z4780,(R u24 Z1209 24),(R u24 Z1209 24)⟩,⟨(R u104 (R u103 Z2063 103) 104),Z5343,(R u104 (R u103 Z2063 103) 104),(R u104 (R u103 Z2063 103) 104)⟩,⟨Z2770,Z6684,Z2770,Z2770⟩⟩,⟨⟨(R u103 Z335 103),Z4016,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨(R u83 Z1394 83),(R Z4902 u124 124),(R u83 Z1394 83),(R u83 Z1394 83)⟩,⟨Z2224,Z5537,Z2224,Z2224⟩,⟨Z2947,(R Z7291 u64 64),Z2947,Z2947⟩⟩,⟨⟨Z564,Z4228,Z564,Z564⟩,⟨(R u93 Z1582 93),(R (R Z4989 u12 12) u76 76),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u109 (R u78 Z2364 78) 109),Z5796,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R u83 (R Z988 u81 81) 83),Z4573,(R u83 (R Z988 u81 81) 83),(R u83 (R Z988 u81 81) 83)⟩,⟨Z1847,Z5204,Z1847,Z1847⟩,⟨(R u113 Z2553 113),Z6252,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3428⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3572,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1031,Z4667,Z1031,Z1031⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5252,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u113 (R u83 Z2614 83) 113),Z6505,(R u113 (R u83 Z2614 83) 113),(R u113 (R u83 Z2614 83) 113)⟩⟩,⟨⟨(R Z189 u76 76),Z3818,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u93 Z1286 93),Z4815,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z2128 109),Z5385,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R Z2811 u39 39),Z6837,(R Z2811 u39 39),(R Z2811 u39 39)⟩⟩,⟨⟨(R u104 Z386 104),(R (R Z4068 u12 12) u76 76),(R u104 Z386 104),(R u104 Z386 104)⟩,⟨Z1435,(R (R Z4940 u12 12) u76 76),Z1435,Z1435⟩,⟨Z2250,Z5588,Z2250,Z2250⟩,⟨(R Z2998 u124 124),Z7725,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R u80 (R u78 Z807 78) 80),Z4332,(R u80 (R u78 Z807 78) 80),(R u80 (R u78 Z807 78) 80)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5011 u12 12) u76 76),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R (R Z2458 u16 16) u64 64),Z5968,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3254⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3635,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u24 Z1108 24),(R Z4724 u124 124),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R u104 Z1961 104),(R Z5300 u124 124),(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨Z2664,Z6556,Z2664,Z2664⟩⟩,⟨⟨Z270,Z3863,Z270,Z270⟩,⟨Z1330,(R Z4846 u124 124),Z1330,Z1330⟩,⟨Z2174,(R Z5416 u124 124),Z2174,Z2174⟩,⟨(R u103 Z2832 103),(R Z6868 u64 64),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R (R Z480 u12 12) u14 14),(R (R Z4100 u12 12) u76 76),(R (R Z480 u12 12) u14 14),(R (R Z480 u12 12) u14 14)⟩,⟨(R u29 Z1476 29),(R (R Z4957 u12 12) u76 76),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u45 Z2299 45),Z5668,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3043,(R Z7796 u64 64),Z3043,Z3043⟩⟩,⟨⟨Z908,Z4408,Z908,Z908⟩,⟨Z1760,(R (R Z5036 u12 12) u76 76),Z1760,Z1760⟩,⟨(R u49 Z2505 49),Z6064,(R u49 Z2505 49),(R u49 Z2505 49)⟩,(R Z3315 u124 124)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3710,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u24 Z1158 24),(R (R (R Z4748 u12 12) u76 76) u124 124),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R u104 (R u103 Z2013 103) 104),Z5322,(R u104 (R u103 Z2013 103) 104),(R u104 (R u103 Z2013 103) 104)⟩,⟨Z2734,Z6644,Z2734,Z2734⟩⟩,⟨⟨Z296,Z3886,Z296,Z296⟩,⟨Z1360,Z4869,Z1360,Z1360⟩,⟨Z2199,Z5499,Z2199,Z2199⟩,⟨(R u104 Z2883 104),(R Z7021 u64 64),(R u104 Z2883 104),(R u104 Z2883 104)⟩⟩,⟨⟨Z550,Z4199,Z550,Z550⟩,⟨(R u29 Z1554 29),(R (R Z4975 u12 12) u76 76),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2331 45),Z5752,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3067⟩,⟨⟨(R u83 Z969 83),Z4499,(R u83 Z969 83),(R u83 Z969 83)⟩,⟨Z1820,(R (R Z5052 u12 12) u76 76),Z1820,Z1820⟩,⟨(R u49 Z2526 49),Z6172,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3357⟩⟩,⟨⟨⟨(R u83 (R u65 Z126 65) 83),Z3762,(R u83 (R u65 Z126 65) 83),(R u83 (R u65 Z126 65) 83)⟩,⟨(R u24 Z1213 24),Z4785,(R u24 Z1213 24),(R u24 Z1213 24)⟩,⟨(R u104 Z2067 104),Z5350,(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨Z2775,(R Z6700 u64 64),Z2775,Z2775⟩⟩,⟨⟨(R u103 Z342 103),Z4028,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R u83 Z1401 83),(R (R Z4923 u12 12) u76 76),(R u83 Z1401 83),(R u83 Z1401 83)⟩,⟨Z2231,Z5547,Z2231,Z2231⟩,⟨Z2962,Z7390,Z2962,Z2962⟩⟩,⟨⟨(R u80 (R u78 Z712 78) 80),Z4240,(R u80 (R u78 Z712 78) 80),(R u80 (R u78 Z712 78) 80)⟩,⟨(R u93 Z1592 93),(R (R Z4993 u12 12) u76 76),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u45 Z2385 45),Z5805,(R u45 Z2385 45),(R u45 Z2385 45)⟩,(R Z3181 u64 64)⟩,⟨⟨(R u24 Z1002 24),Z4588,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨Z1852,Z5208,Z1852,Z1852⟩,⟨(R u113 Z2557 113),Z6276,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3463⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3585,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u29 Z1044 29),Z4679,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5256,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2628,Z6520,Z2628,Z2628⟩⟩,⟨⟨(R Z193 u76 76),Z3830,(R Z193 u76 76),(R Z193 u76 76)⟩,⟨(R u93 Z1299 93),Z4824,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2151,Z5399,Z2151,Z2151⟩,⟨Z2817,Z6842,Z2817,Z2817⟩⟩,⟨⟨(R u104 (R u80 Z394 80) 104),(R (R Z4073 u12 12) u76 76),(R u104 (R u80 Z394 80) 104),(R u104 (R u80 Z394 80) 104)⟩,⟨Z1444,(R (R Z4945 u12 12) u76 76),Z1444,Z1444⟩,⟨Z2259,(R Z5605 u124 124),Z2259,Z2259⟩,⟨Z3009,Z7734,Z3009,Z3009⟩⟩,⟨⟨(R u80 (R u78 Z818 78) 80),Z4347,(R u80 (R u78 Z818 78) 80),(R u80 (R u78 Z818 78) 80)⟩,⟨Z1712,(R (R Z5016 u12 12) u76 76),Z1712,Z1712⟩,⟨Z2473,Z5996,Z2473,Z2473⟩,Z3261⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3642,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1127,(R (R Z4735 u12 12) u76 76),Z1127,Z1127⟩,⟨(R u104 Z1966 104),Z5306,(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R Z2675 u124 124),(R Z6567 u64 64),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R u78 Z281 78),Z3873,(R u78 Z281 78),(R u78 Z281 78)⟩,⟨Z1341,Z4850,Z1341,Z1341⟩,⟨Z2178,Z5429,Z2178,Z2178⟩,⟨Z2841,(R Z6883 u64 64),Z2841,Z2841⟩⟩,⟨⟨Z495,(R (R Z4107 u12 12) u76 76),Z495,Z495⟩,⟨(R u93 Z1492 93),(R (R Z4962 u12 12) u76 76),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2314 109),Z5694,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R Z3047 u124 124),Z7825,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨Z923,Z4423,Z923,Z923⟩,⟨Z1765,(R (R Z5040 u12 12) u76 76),Z1765,Z1765⟩,⟨(R u113 Z2509 113),Z6084,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3320⟩⟩,⟨⟨⟨Z88,Z3724,Z88,Z88⟩,⟨(R Z1198 u88 88),Z4769,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u103 Z2022 103),Z5329,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2750,Z6660,Z2750,Z2750⟩⟩,⟨⟨(R Z322 u39 39),Z3983,(R Z322 u39 39),(R Z322 u39 39)⟩,⟨(R Z1381 u19 19),Z4885,(R Z1381 u19 19),(R Z1381 u19 19)⟩,⟨Z2211,Z5517,Z2211,Z2211⟩,⟨(R u113 Z2921 113),Z7138,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z556,Z4207,Z556,Z556⟩,⟨(R u29 Z1564 29),(R (R Z4979 u12 12) u76 76),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2337 45),Z5772,(R u45 Z2337 45),(R u45 Z2337 45)⟩,(R Z3075 u64 64)⟩,⟨⟨(R u83 Z979 83),Z4531,(R u83 Z979 83),(R u83 Z979 83)⟩,⟨Z1827,(R (R Z5056 u12 12) u76 76),Z1827,Z1827⟩,⟨(R u49 Z2530 49),Z6200,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3382⟩⟩,⟨⟨⟨(R u83 (R u65 Z130 65) 83),Z3767,(R u83 (R u65 Z130 65) 83),(R u83 (R u65 Z130 65) 83)⟩,⟨(R u24 Z1217 24),Z4793,(R u24 Z1217 24),(R u24 Z1217 24)⟩,⟨(R u104 Z2073 104),Z5358,(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨Z2779,Z6724,Z2779,Z2779⟩⟩,⟨⟨(R u103 Z346 103),(R Z4040 u124 124),(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R u83 Z1406 83),(R (R Z4927 u12 12) u76 76),(R u83 Z1406 83),(R u83 Z1406 83)⟩,⟨Z2236,Z5557,Z2236,Z2236⟩,⟨Z2978,(R Z7551 u64 64),Z2978,Z2978⟩⟩,⟨⟨(R Z746 u16 16),Z4248,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1606,(R (R Z4998 u12 12) u76 76),Z1606,Z1606⟩,⟨(R u45 Z2398 45),Z5842,(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3196⟩,⟨⟨(R u24 Z1006 24),Z4608,(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨(R u104 Z1856 104),Z5223,(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R u49 Z2576 49),Z6360,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3519,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u83 Z1018 83),Z4652,(R u83 Z1018 83),(R u83 Z1018 83)⟩,⟨(R u104 Z1862 104),Z5238,(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨(R u49 Z2589 49),Z6384,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z164,Z3795,Z164,Z164⟩,⟨(R u24 Z1223 24),Z4803,(R u24 Z1223 24),(R u24 Z1223 24)⟩,⟨Z2083,Z5375,Z2083,Z2083⟩,⟨Z2785,Z6772,Z2785,Z2785⟩⟩,⟨⟨(R u24 Z359 24),(R (R Z4056 u12 12) u76 76),(R u24 Z359 24),(R u24 Z359 24)⟩,⟨Z1418,(R (R Z4933 u12 12) u76 76),Z1418,Z1418⟩,⟨Z2241,Z5576,Z2241,Z2241⟩,⟨Z2991,(R Z7696 u64 64),Z2991,Z2991⟩⟩,⟨⟨(R u80 Z756 80),Z4280,(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u80 Z1651 80),(R (R Z5003 u12 12) u76 76),(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R u109 Z2421 109),Z5858,(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3211⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3614,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u93 Z1082 93),Z4691,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z1947 u40 40),Z5278,(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨Z2649,Z6533,Z2649,Z2649⟩⟩,⟨⟨(R u65 Z221 65),Z3852,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1318,(R Z4835 u124 124),Z1318,Z1318⟩,⟨Z2158,(R Z5405 u124 124),Z2158,Z2158⟩,⟨Z2822,Z6852,Z2822,Z2822⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4084 u12 12) u76 76),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R Z1465 u76 76) u124 124),(R (R Z4950 u12 12) u76 76),(R (R Z1465 u76 76) u124 124),(R (R Z1465 u76 76) u124 124)⟩,⟨Z2273,Z5616,Z2273,Z2273⟩,⟨Z3018,(R Z7753 u64 64),Z3018,Z3018⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4364,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1736,(R (R Z5022 u12 12) u76 76),Z1736,Z1736⟩,⟨(R u49 Z2490 49),Z6020,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3298⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3665,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z1143 u88 88) u94 94),(R (R Z4740 u12 12) u76 76),(R (R Z1143 u88 88) u94 94),(R (R Z1143 u88 88) u94 94)⟩,⟨(R u104 (R u103 Z2006 103) 104),Z5312,(R u104 (R u103 Z2006 103) 104),(R u104 (R u103 Z2006 103) 104)⟩,⟨(R Z2680 u124 124),Z6588,(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨(R u78 Z287 78),Z3878,(R u78 Z287 78),(R u78 Z287 78)⟩,⟨Z1349,Z4857,Z1349,Z1349⟩,⟨Z2185,Z5448,Z2185,Z2185⟩,⟨Z2868,Z6987,Z2868,Z2868⟩⟩,⟨⟨(R Z509 u76 76),(R (R Z4115 u12 12) u76 76),(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R u29 Z1501 29),(R (R Z4967 u12 12) u76 76),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2320 109),Z5736,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3054,(R Z7832 u64 64),Z3054,Z3054⟩⟩,⟨⟨Z928,Z4447,Z928,Z928⟩,⟨(R u103 Z1796 103),(R (R Z5045 u12 12) u76 76),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2516 113),Z6132,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3331⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3735,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u24 Z1206 24),Z4774,(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨(R u104 (R u103 Z2060 103) 104),Z5338,(R u104 (R u103 Z2060 103) 104),(R u104 (R u103 Z2060 103) 104)⟩,⟨Z2764,Z6680,Z2764,Z2764⟩⟩,⟨⟨(R u103 Z330 103),Z4007,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨(R Z1386 u19 19),(R Z4898 u124 124),(R Z1386 u19 19),(R Z1386 u19 19)⟩,⟨Z2220,Z5532,Z2220,Z2220⟩,⟨(R u113 Z2939 113),(R Z7277 u64 64),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R Z561 u76 76),Z4219,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u29 Z1569 29),(R (R Z4986 u12 12) u76 76),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u109 Z2361 109),Z5785,(R u109 Z2361 109),(R u109 Z2361 109)⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨(R u83 (R Z984 u81 81) 83),Z4556,(R u83 (R Z984 u81 81) 83),(R u83 (R Z984 u81 81) 83)⟩,⟨Z1838,Z5198,Z1838,Z1838⟩,⟨(R u113 Z2550 113),Z6228,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3422⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3555,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u83 Z1025 83),Z4660,(R u83 Z1025 83),(R u83 Z1025 83)⟩,⟨Z1871,Z5246,Z1871,Z1871⟩,⟨(R u113 (R u83 Z2605 83) 113),(R Z6400 u64 64),(R u113 (R u83 Z2605 83) 113),(R u113 (R u83 Z2605 83) 113)⟩⟩,⟨⟨Z177,Z3811,Z177,Z177⟩,⟨(R u29 Z1255 29),Z4812,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u109 Z2116 109),Z5380,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2796,(R Z6805 u64 64),Z2796,Z2796⟩⟩,⟨⟨(R u80 Z381 80),(R (R Z4064 u12 12) u76 76),(R u80 Z381 80),(R u80 Z381 80)⟩,⟨Z1426,(R (R Z4937 u12 12) u76 76),Z1426,Z1426⟩,⟨Z2245,(R Z5585 u124 124),Z2245,Z2245⟩,⟨(R Z2995 u124 124),(R Z7717 u64 64),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R Z776 u77 77),(R Z4304 u124 124),(R Z776 u77 77),(R Z776 u77 77)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5008 u12 12) u76 76),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2435,Z5956,Z2435,Z2435⟩,Z3242⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3620,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1095,(R Z4712 u124 124),Z1095,Z1095⟩,⟨(R u104 Z1954 104),Z5294,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨Z2653,Z6544,Z2653,Z2653⟩⟩,⟨⟨(R Z244 u77 77),Z3857,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨Z1327,Z4839,Z1327,Z1327⟩,⟨Z2166,Z5411,Z2166,Z2166⟩,⟨(R u103 Z2829 103),Z6865,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4095 u12 12) u76 76),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u29 Z1472 29),(R (R Z4954 u12 12) u76 76),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R (R Z2294 u76 76) u124 124),Z5661,(R (R Z2294 u76 76) u124 124),(R (R Z2294 u76 76) u124 124)⟩,⟨Z3038,(R Z7781 u64 64),Z3038,Z3038⟩⟩,⟨⟨Z905,Z4396,Z905,Z905⟩,⟨Z1754,(R (R (R Z5026 u12 12) u76 76) u124 124),Z1754,Z1754⟩,⟨(R u49 Z2496 49),Z6040,(R u49 Z2496 49),(R u49 Z2496 49)⟩,(R Z3311 u124 124)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3677,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1148,(R (R Z4745 u12 12) u76 76),Z1148,Z1148⟩,⟨(R u104 (R u103 Z2010 103) 104),Z5316,(R u104 (R u103 Z2010 103) 104),(R u104 (R u103 Z2010 103) 104)⟩,⟨(R u113 Z2714 113),Z6632,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u78 Z291 78),Z3882,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨(R Z1356 u94 94),(R Z4865 u124 124),(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨Z2189,Z5495,Z2189,Z2189⟩,⟨Z2877,Z7016,Z2877,Z2877⟩⟩,⟨⟨(R Z533 u12 12),Z4192,(R Z533 u12 12),(R Z533 u12 12)⟩,⟨(R u29 Z1507 29),(R (R Z4972 u12 12) u76 76),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 (R Z2328 u77 77) 109),Z5748,(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,⟨Z3061,Z7846,Z3061,Z3061⟩⟩,⟨⟨(R Z934 u81 81),Z4468,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R u103 Z1810 103),(R (R Z5049 u12 12) u76 76),(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u49 Z2523 49),Z6152,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3351⟩⟩,⟨⟨⟨(R u83 (R u65 Z117 65) 83),Z3759,(R u83 (R u65 Z117 65) 83),(R u83 (R u65 Z117 65) 83)⟩,⟨(R u24 Z1210 24),(R Z4781 u124 124),(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨(R u104 (R u103 Z2064 103) 104),Z5345,(R u104 (R u103 Z2064 103) 104),(R u104 (R u103 Z2064 103) 104)⟩,⟨Z2771,(R Z6688 u64 64),Z2771,Z2771⟩⟩,⟨⟨(R u103 Z336 103),Z4023,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨(R u83 Z1395 83),Z4903,(R u83 Z1395 83),(R u83 Z1395 83)⟩,⟨Z2225,Z5540,Z2225,Z2225⟩,⟨Z2952,Z7344,Z2952,Z2952⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4231,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1583 93),(R (R Z4990 u12 12) u76 76),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u109 (R u78 Z2365 78) 109),(R Z5799 u124 124),(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,Z3158⟩,⟨⟨Z989,Z4576,Z989,Z989⟩,⟨(R u104 Z1849 104),(R Z5205 u124 124),(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨(R u113 Z2554 113),Z6256,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3430⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3575,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1035,Z4668,Z1035,Z1035⟩,⟨(R u109 Z1905 109),Z5253,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2615 113),Z6508,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z190,Z3820,Z190,Z190⟩,⟨(R u93 Z1287 93),Z4816,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2133,(R Z5387 u124 124),Z2133,Z2133⟩,⟨(R Z2812 u39 39),(R Z6838 u64 64),(R Z2812 u39 39),(R Z2812 u39 39)⟩⟩,⟨⟨(R u104 (R u80 Z388 80) 104),(R (R Z4069 u12 12) u76 76),(R u104 (R u80 Z388 80) 104),(R u104 (R u80 Z388 80) 104)⟩,⟨(R Z1437 u12 12),(R (R Z4941 u12 12) u76 76),(R Z1437 u12 12),(R Z1437 u12 12)⟩,⟨Z2253,(R Z5595 u124 124),Z2253,Z2253⟩,⟨Z2999,Z7730,Z2999,Z2999⟩⟩,⟨⟨(R u80 Z811 80),Z4336,(R u80 Z811 80),(R u80 Z811 80)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5012 u12 12) u76 76),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R (R (R Z2459 u16 16) u40 40) u64 64),Z5976,(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R (R Z2459 u16 16) u40 40) u64 64)⟩,Z3258⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3637,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u24 Z1111 24),Z4731,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R u104 Z1962 104),Z5301,(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨Z2667,Z6560,Z2667,Z2667⟩⟩,⟨⟨(R Z271 u14 14),Z3864,(R Z271 u14 14),(R Z271 u14 14)⟩,⟨Z1335,Z4847,Z1335,Z1335⟩,⟨Z2175,Z5420,Z2175,Z2175⟩,⟨(R u103 Z2833 103),(R Z6873 u64 64),(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R Z483 u12 12),(R (R Z4103 u12 12) u76 76),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u29 Z1483 29),(R (R Z4959 u12 12) u76 76),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2303 45),(R Z5669 u124 124),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3044,Z7820,Z3044,Z3044⟩⟩,⟨⟨Z920,(R Z4412 u124 124),Z920,Z920⟩,⟨Z1761,(R (R Z5037 u12 12) u76 76),Z1761,Z1761⟩,⟨(R u113 Z2506 113),Z6068,(R u113 Z2506 113),(R u113 Z2506 113)⟩,(R Z3316 u124 124)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3716,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u83 Z1186 83),(R (R Z4749 u12 12) u76 76),(R u83 Z1186 83),(R u83 Z1186 83)⟩,⟨(R u103 Z2015 103),(R Z5324 u124 124),(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨Z2743,Z6648,Z2743,Z2743⟩⟩,⟨⟨Z300,Z3958,Z300,Z300⟩,⟨Z1363,(R Z4873 u124 124),Z1363,Z1363⟩,⟨Z2205,(R Z5503 u124 124),Z2205,Z2205⟩,⟨(R Z2888 u88 88),Z7029,(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨Z551,Z4200,Z551,Z551⟩,⟨(R u29 Z1555 29),(R (R (R Z4976 u12 12) u76 76) u124 124),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2332 45),Z5768,(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3068⟩,⟨⟨(R u83 Z970 83),Z4516,(R u83 Z970 83),(R u83 Z970 83)⟩,⟨Z1821,(R (R Z5053 u12 12) u76 76),Z1821,Z1821⟩,⟨(R u49 Z2527 49),Z6180,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3359⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3763,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u24 Z1214 24),Z4787,(R u24 Z1214 24),(R u24 Z1214 24)⟩,⟨(R u104 Z2068 104),Z5351,(R u104 Z2068 104),(R u104 Z2068 104)⟩,⟨Z2776,Z6704,Z2776,Z2776⟩⟩,⟨⟨Z343,Z4035,Z343,Z343⟩,⟨Z1402,(R (R Z4924 u12 12) u76 76),Z1402,Z1402⟩,⟨Z2232,(R Z5548 u124 124),Z2232,Z2232⟩,⟨Z2964,(R Z7397 u64 64),Z2964,Z2964⟩⟩,⟨⟨(R (R u78 (R Z722 u77 77) 78) u94 94),(R Z4243 u124 124),(R (R u78 (R Z722 u77 77) 78) u94 94),(R (R u78 (R Z722 u77 77) 78) u94 94)⟩,⟨(R u93 Z1593 93),(R (R Z4995 u12 12) u76 76),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u45 Z2386 45),Z5806,(R u45 Z2386 45),(R u45 Z2386 45)⟩,(R Z3182 u64 64)⟩,⟨⟨Z1003,Z4595,Z1003,Z1003⟩,⟨Z1853,Z5211,Z1853,Z1853⟩,⟨(R u113 Z2558 113),Z6284,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3465⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3589,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1065,Z4680,Z1065,Z1065⟩,⟨Z1924,Z5259,Z1924,Z1924⟩,⟨Z2645,Z6524,Z2645,Z2645⟩⟩,⟨⟨Z194,Z3843,Z194,Z194⟩,⟨(R Z1304 u81 81),Z4825,(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨Z2152,(R Z5400 u124 124),Z2152,Z2152⟩,⟨Z2818,(R Z6847 u64 64),Z2818,Z2818⟩⟩,⟨⟨(R u104 (R u80 Z397 80) 104),(R (R Z4075 u12 12) u76 76),(R u104 (R u80 Z397 80) 104),(R u104 (R u80 Z397 80) 104)⟩,⟨Z1450,(R (R Z4946 u12 12) u76 76),Z1450,Z1450⟩,⟨Z2263,Z5607,Z2263,Z2263⟩,⟨Z3011,Z7735,Z3011,Z3011⟩⟩,⟨⟨(R u80 (R u78 Z819 78) 80),Z4348,(R u80 (R u78 Z819 78) 80),(R u80 (R u78 Z819 78) 80)⟩,⟨Z1723,(R (R Z5017 u12 12) u76 76),Z1723,Z1723⟩,⟨(R u104 Z2478 104),Z6004,(R u104 Z2478 104),(R u104 Z2478 104)⟩,Z3263⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3644,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1128,(R (R Z4736 u12 12) u76 76),Z1128,Z1128⟩,⟨Z1968,(R Z5307 u124 124),Z1968,Z1968⟩,⟨(R Z2676 u124 124),(R Z6568 u64 64),(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨(R u78 Z282 78),Z3874,(R u78 Z282 78),(R u78 Z282 78)⟩,⟨Z1342,Z4852,Z1342,Z1342⟩,⟨Z2180,Z5430,Z2180,Z2180⟩,⟨(R u24 Z2844 24),Z6894,(R u24 Z2844 24),(R u24 Z2844 24)⟩⟩,⟨⟨(R u78 Z502 78),(R (R Z4108 u12 12) u76 76),(R u78 Z502 78),(R u78 Z502 78)⟩,⟨(R u93 Z1493 93),(R (R (R Z4963 u12 12) u76 76) u124 124),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2315 109),Z5718,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R Z3048 u124 124),(R Z7826 u64 64),(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨Z924,Z4428,Z924,Z924⟩,⟨(R Z1786 u39 39),(R (R Z5041 u12 12) u76 76),(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u113 Z2511 113),Z6092,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3324⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3726,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u24 Z1202 24),Z4770,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R u103 Z2029 103),Z5330,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2752,Z6664,Z2752,Z2752⟩⟩,⟨⟨(R Z323 u39 39),Z3984,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨(R Z1382 u19 19),(R Z4886 u124 124),(R Z1382 u19 19),(R Z1382 u19 19)⟩,⟨Z2212,Z5522,Z2212,Z2212⟩,⟨(R u113 Z2927 113),Z7153,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z557,Z4208,Z557,Z557⟩,⟨(R u29 Z1565 29),(R (R Z4980 u12 12) u76 76),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2356 109),Z5775,(R u109 Z2356 109),(R u109 Z2356 109)⟩,(R Z3077 u64 64)⟩,⟨⟨(R u83 Z980 83),Z4536,(R u83 Z980 83),(R u83 Z980 83)⟩,⟨Z1828,Z5193,Z1828,Z1828⟩,⟨(R u49 Z2531 49),Z6208,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3384⟩⟩,⟨⟨⟨Z141,Z3769,Z141,Z141⟩,⟨(R u24 Z1218 24),(R Z4796 u124 124),(R u24 Z1218 24),(R u24 Z1218 24)⟩,⟨(R u104 Z2074 104),(R Z5360 u124 124),(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨Z2780,(R Z6730 u64 64),Z2780,Z2780⟩⟩,⟨⟨Z347,Z4043,Z347,Z347⟩,⟨Z1409,(R (R Z4928 u12 12) u76 76),Z1409,Z1409⟩,⟨Z2237,Z5570,Z2237,Z2237⟩,⟨Z2979,(R Z7556 u64 64),Z2979,Z2979⟩⟩,⟨⟨(R Z747 u16 16),Z4252,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u24 Z1611 24),(R (R (R Z4999 u12 12) u76 76) u124 124),(R u24 Z1611 24),(R u24 Z1611 24)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R Z5847 u124 124),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,(R Z3206 u94 94)⟩,⟨⟨(R u24 Z1007 24),(R Z4611 u124 124),(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨(R u104 Z1857 104),Z5225,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u49 Z2577 49),Z6364,(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3528,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u83 Z1019 83),Z4655,(R u83 Z1019 83),(R u83 Z1019 83)⟩,⟨(R u104 Z1863 104),Z5240,(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R u113 Z2602 113),Z6388,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z165 u12 12),Z3797,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R u24 Z1224 24),Z4806,(R u24 Z1224 24),(R u24 Z1224 24)⟩,⟨(R u45 Z2084 45),Z5376,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2787,Z6795,Z2787,Z2787⟩⟩,⟨⟨(R u24 Z365 24),(R (R Z4059 u12 12) u76 76),(R u24 Z365 24),(R u24 Z365 24)⟩,⟨Z1420,(R (R (R Z4934 u12 12) u76 76) u124 124),Z1420,Z1420⟩,⟨Z2242,Z5577,Z2242,Z2242⟩,⟨Z2992,Z7712,Z2992,Z2992⟩⟩,⟨⟨(R u80 Z757 80),Z4296,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R (R Z1654 u88 88) u94 94),(R (R Z5005 u12 12) u76 76),(R (R Z1654 u88 88) u94 94),(R (R Z1654 u88 88) u94 94)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z5859,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,(R Z3232 u64 64)⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3615,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u93 Z1083 93),Z4696,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z1948 u40 40),Z5279,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨Z2650,Z6536,Z2650,Z2650⟩⟩,⟨⟨(R u65 Z226 65),Z3854,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1321,Z4836,Z1321,Z1321⟩,⟨Z2159,Z5408,Z2159,Z2159⟩,⟨(R u103 Z2823 103),(R Z6855 u64 64),(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4085 u12 12) u76 76),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u29 Z1468 29),(R (R Z4951 u12 12) u76 76),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R Z2290 u76 76),(R Z5635 u124 124),(R Z2290 u76 76),(R Z2290 u76 76)⟩,⟨Z3021,Z7761,Z3021,Z3021⟩⟩,⟨⟨Z883,Z4368,Z883,Z883⟩,⟨Z1737,(R (R Z5023 u12 12) u76 76),Z1737,Z1737⟩,⟨(R u49 Z2491 49),Z6024,(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3299⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3671,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z1145 u88 88) u94 94),(R (R Z4741 u12 12) u76 76),(R (R Z1145 u88 88) u94 94),(R (R Z1145 u88 88) u94 94)⟩,⟨(R u104 (R u103 Z2007 103) 104),Z5313,(R u104 (R u103 Z2007 103) 104),(R u104 (R u103 Z2007 103) 104)⟩,⟨(R u49 Z2682 49),Z6592,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u78 Z288 78),Z3879,(R u78 Z288 78),(R u78 Z288 78)⟩,⟨Z1353,Z4858,Z1353,Z1353⟩,⟨Z2186,Z5464,Z2186,Z2186⟩,⟨(R u104 Z2869 104),(R Z6991 u64 64),(R u104 Z2869 104),(R u104 Z2869 104)⟩⟩,⟨⟨Z512,(R (R Z4116 u12 12) u76 76),Z512,Z512⟩,⟨(R u29 Z1502 29),(R (R Z4968 u12 12) u76 76),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2322 109),Z5742,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3055,Z7835,Z3055,Z3055⟩⟩,⟨⟨(R Z930 u81 81),Z4448,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨Z1800,(R (R Z5046 u12 12) u76 76),Z1800,Z1800⟩,⟨(R u113 Z2518 113),Z6136,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3333⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3737,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u24 Z1207 24),Z4775,(R u24 Z1207 24),(R u24 Z1207 24)⟩,⟨(R u104 (R u103 Z2061 103) 104),Z5339,(R u104 (R u103 Z2061 103) 104),(R u104 (R u103 Z2061 103) 104)⟩,⟨Z2768,Z6681,Z2768,Z2768⟩⟩,⟨⟨Z332,Z4012,Z332,Z332⟩,⟨(R u83 Z1388 83),Z4899,(R u83 Z1388 83),(R u83 Z1388 83)⟩,⟨Z2222,Z5535,Z2222,Z2222⟩,⟨Z2942,Z7285,Z2942,Z2942⟩⟩,⟨⟨(R Z562 u76 76),Z4220,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u93 Z1580 93),(R (R Z4987 u12 12) u76 76),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 (R u78 Z2362 78) 109),(R Z5786 u124 124),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨(R u83 (R Z985 u81 81) 83),Z4564,(R u83 (R Z985 u81 81) 83),(R u83 (R Z985 u81 81) 83)⟩,⟨(R u104 Z1845 104),Z5199,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u113 Z2551 113),(R Z6232 u64 64),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3424⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3564,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1029,(R Z4663 u124 124),Z1029,Z1029⟩,⟨(R u45 Z1880 45),Z5248,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R u113 Z2612 113),Z6496,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z183,Z3813,Z183,Z183⟩,⟨Z1278,Z4813,Z1278,Z1278⟩,⟨(R u109 Z2121 109),Z5381,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2809,Z6832,Z2809,Z2809⟩⟩,⟨⟨(R u104 Z383 104),(R (R Z4065 u12 12) u76 76),(R u104 Z383 104),(R u104 Z383 104)⟩,⟨Z1428,(R (R Z4938 u12 12) u76 76),Z1428,Z1428⟩,⟨Z2247,Z5586,Z2247,Z2247⟩,⟨(R Z2996 u124 124),Z7721,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R u80 (R u78 Z805 78) 80),Z4308,(R u80 (R u78 Z805 78) 80),(R u80 (R u78 Z805 78) 80)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R (R Z5009 u12 12) u76 76) u124 124),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R (R Z2456 u40 40) u64 64),Z5960,(R (R Z2456 u40 40) u64 64),(R (R Z2456 u40 40) u64 64)⟩,Z3243⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3632,(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨Z1101,Z4716,Z1101,Z1101⟩,⟨Z1957,Z5297,Z1957,Z1957⟩,⟨Z2654,Z6548,Z2654,Z2654⟩⟩,⟨⟨Z247,Z3860,Z247,Z247⟩,⟨Z1328,Z4842,Z1328,Z1328⟩,⟨Z2171,(R Z5412 u124 124),Z2171,Z2171⟩,⟨(R u103 Z2830 103),Z6866,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R Z455 u77 77),(R (R Z4096 u12 12) u76 76),(R Z455 u77 77),(R Z455 u77 77)⟩,⟨(R u29 Z1473 29),(R (R Z4955 u12 12) u76 76),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2297 45),Z5662,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3041,Z7789,Z3041,Z3041⟩⟩,⟨⟨Z906,Z4399,Z906,Z906⟩,⟨Z1755,(R (R Z5027 u12 12) u76 76),Z1755,Z1755⟩,⟨(R u49 Z2497 49),Z6048,(R u49 Z2497 49),(R u49 Z2497 49)⟩,(R Z3313 u124 124)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3679,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u24 Z1151 24),(R (R Z4746 u12 12) u76 76),(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨(R u104 (R u103 Z2011 103) 104),Z5320,(R u104 (R u103 Z2011 103) 104),(R u104 (R u103 Z2011 103) 104)⟩,⟨(R u113 Z2720 113),Z6636,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z292,Z3883,Z292,Z292⟩,⟨(R Z1358 u94 94),Z4866,(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨Z2197,(R Z5496 u124 124),Z2197,Z2197⟩,⟨(R u104 Z2878 104),Z7017,(R u104 Z2878 104),(R u104 Z2878 104)⟩⟩,⟨⟨(R Z536 u12 12),Z4195,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u29 Z1509 29),(R (R Z4973 u12 12) u76 76),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨Z2329,(R Z5750 u124 124),Z2329,Z2329⟩,⟨Z3062,(R Z7848 u64 64),Z3062,Z3062⟩⟩,⟨⟨(R u83 Z967 83),Z4472,(R u83 Z967 83),(R u83 Z967 83)⟩,⟨Z1815,(R (R Z5050 u12 12) u76 76),Z1815,Z1815⟩,⟨(R u49 Z2524 49),Z6160,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3352⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3760,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u24 Z1211 24),Z4782,(R u24 Z1211 24),(R u24 Z1211 24)⟩,⟨(R u104 (R u103 Z2065 103) 104),Z5347,(R u104 (R u103 Z2065 103) 104),(R u104 (R u103 Z2065 103) 104)⟩,⟨Z2773,Z6692,Z2773,Z2773⟩⟩,⟨⟨Z340,Z4024,Z340,Z340⟩,⟨Z1396,(R (R Z4921 u12 12) u76 76),Z1396,Z1396⟩,⟨Z2229,Z5541,Z2229,Z2229⟩,⟨Z2958,(R Z7369 u64 64),Z2958,Z2958⟩⟩,⟨⟨(R u80 (R u78 Z708 78) 80),Z4236,(R u80 (R u78 Z708 78) 80),(R u80 (R u78 Z708 78) 80)⟩,⟨(R u93 Z1590 93),(R (R Z4991 u12 12) u76 76),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2382,Z5800,Z2382,Z2382⟩,(R Z3179 u64 64)⟩,⟨⟨(R u24 Z1000 24),(R Z4580 u124 124),(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨(R u104 Z1850 104),Z5206,(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R u113 Z2555 113),Z6268,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3460⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3579,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z1041 u88 88),Z4672,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R u109 Z1906 109),Z5254,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 (R u83 Z2616 83) 113),Z6512,(R u113 (R u83 Z2616 83) 113),(R u113 (R u83 Z2616 83) 113)⟩⟩,⟨⟨(R Z191 u76 76),Z3821,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨(R u93 Z1292 93),Z4822,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2136,Z5388,Z2136,Z2136⟩,⟨Z2815,Z6839,Z2815,Z2815⟩⟩,⟨⟨(R u80 Z390 80),(R (R Z4071 u12 12) u76 76),(R u80 Z390 80),(R u80 Z390 80)⟩,⟨Z1440,(R (R Z4942 u12 12) u76 76),Z1440,Z1440⟩,⟨Z2254,Z5601,Z2254,Z2254⟩,⟨Z3005,(R Z7731 u64 64),Z3005,Z3005⟩⟩,⟨⟨(R u80 Z812 80),Z4343,(R u80 Z812 80),(R u80 Z812 80)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5014 u12 12) u76 76),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R (R (R Z2460 u16 16) u40 40) u64 64),Z5988,(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R (R Z2460 u16 16) u40 40) u64 64)⟩,Z3259⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3639,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1114,Z4732,Z1114,Z1114⟩,⟨(R u104 Z1963 104),Z5302,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨Z2670,Z6564,Z2670,Z2670⟩⟩,⟨⟨(R u78 Z275 78),Z3866,(R u78 Z275 78),(R u78 Z275 78)⟩,⟨Z1336,Z4848,Z1336,Z1336⟩,⟨Z2176,Z5421,Z2176,Z2176⟩,⟨Z2835,Z6876,Z2835,Z2835⟩⟩,⟨⟨(R u78 Z491 78),(R (R Z4104 u12 12) u76 76),(R u78 Z491 78),(R u78 Z491 78)⟩,⟨(R u93 Z1489 93),(R (R Z4960 u12 12) u76 76),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2312 45),Z5673,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3045,(R Z7822 u64 64),Z3045,Z3045⟩⟩,⟨⟨Z921,Z4416,Z921,Z921⟩,⟨Z1762,(R (R Z5038 u12 12) u76 76),Z1762,Z1762⟩,⟨(R u113 Z2507 113),Z6076,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3318⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3719,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u83 Z1187 83),(R (R Z4750 u12 12) u76 76),(R u83 Z1187 83),(R u83 Z1187 83)⟩,⟨(R u103 Z2016 103),Z5326,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2748,(R Z6652 u64 64),Z2748,Z2748⟩⟩,⟨⟨Z308,(R (R Z3975 u12 12) u76 76),Z308,Z308⟩,⟨Z1370,Z4874,Z1370,Z1370⟩,⟨Z2209,Z5510,Z2209,Z2209⟩,⟨(R u49 Z2895 49),Z7061,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z554,Z4203,Z554,Z554⟩,⟨(R u29 Z1556 29),(R (R Z4977 u12 12) u76 76),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 Z2334 45),Z5770,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3072⟩,⟨⟨(R u83 Z971 83),Z4520,(R u83 Z971 83),(R u83 Z971 83)⟩,⟨Z1822,(R (R (R Z5054 u12 12) u76 76) u124 124),Z1822,Z1822⟩,⟨(R u49 Z2528 49),Z6192,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3372⟩⟩,⟨⟨⟨(R u83 (R u65 Z128 65) 83),Z3764,(R u83 (R u65 Z128 65) 83),(R u83 (R u65 Z128 65) 83)⟩,⟨(R u24 Z1215 24),Z4788,(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨(R u104 Z2069 104),Z5353,(R u104 Z2069 104),(R u104 Z2069 104)⟩,⟨Z2777,(R Z6708 u64 64),Z2777,Z2777⟩⟩,⟨⟨(R u103 Z344 103),Z4036,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R u83 Z1403 83),(R (R Z4925 u12 12) u76 76),(R u83 Z1403 83),(R u83 Z1403 83)⟩,⟨Z2233,Z5550,Z2233,Z2233⟩,⟨Z2965,Z7516,Z2965,Z2965⟩⟩,⟨⟨Z724,(R Z4244 u124 124),Z724,Z724⟩,⟨(R u93 Z1594 93),(R (R Z4996 u12 12) u76 76),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u45 Z2394 45),(R Z5840 u124 124),(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3183⟩,⟨⟨Z1004,Z4596,Z1004,Z1004⟩,⟨Z1854,Z5216,Z1854,Z1854⟩,⟨Z2574,Z6288,Z2574,Z2574⟩,Z3467⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3591,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u93 Z1070 93),(R Z4683 u124 124),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1930,(R Z5265 u124 124),Z1930,Z1930⟩,⟨Z2646,Z6528,Z2646,Z2646⟩⟩,⟨⟨(R u1 Z195 1),Z3847,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1307,Z4826,Z1307,Z1307⟩,⟨Z2153,Z5402,Z2153,Z2153⟩,⟨(R u103 Z2819 103),Z6849,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4079 u12 12) u76 76),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R (R Z1462 u76 76) u124 124),(R (R Z4947 u12 12) u76 76),(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨(R Z2266 u12 12),Z5610,(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨Z3012,(R Z7740 u64 64),Z3012,Z3012⟩⟩,⟨⟨(R u80 (R Z828 u76 76) 80),Z4352,(R u80 (R Z828 u76 76) 80),(R u80 (R Z828 u76 76) 80)⟩,⟨Z1731,(R (R (R Z5018 u12 12) u76 76) u124 124),Z1731,Z1731⟩,⟨(R u104 (R u80 Z2479 80) 104),Z6008,(R u104 (R u80 Z2479 80) 104),(R u104 (R u80 Z2479 80) 104)⟩,Z3292⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3647,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1131,(R (R Z4737 u12 12) u76 76),Z1131,Z1131⟩,⟨Z1969,Z5308,Z1969,Z1969⟩,⟨Z2677,Z6576,Z2677,Z2677⟩⟩,⟨⟨Z283,Z3875,Z283,Z283⟩,⟨Z1343,Z4853,Z1343,Z1343⟩,⟨Z2182,Z5433,Z2182,Z2182⟩,⟨(R u24 Z2847 24),(R Z6900 u64 64),(R u24 Z2847 24),(R u24 Z2847 24)⟩⟩,⟨⟨(R u78 Z503 78),(R (R (R Z4109 u12 12) u76 76) u124 124),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R u93 Z1495 93),(R (R Z4964 u12 12) u76 76),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2316 109),(R Z5722 u124 124),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R Z3049 u124 124),(R Z7829 u64 64),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z925,Z4432,Z925,Z925⟩,⟨(R Z1787 u39 39),(R (R Z5042 u12 12) u76 76),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2512 113),(R Z6100 u64 64),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3325⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3729,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u24 Z1203 24),Z4771,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R u104 (R u103 Z2057 103) 104),Z5334,(R u104 (R u103 Z2057 103) 104),(R u104 (R u103 Z2057 103) 104)⟩,⟨Z2754,Z6668,Z2754,Z2754⟩⟩,⟨⟨(R Z324 u39 39),Z3988,(R Z324 u39 39),(R Z324 u39 39)⟩,⟨Z1383,Z4887,Z1383,Z1383⟩,⟨Z2217,Z5525,Z2217,Z2217⟩,⟨(R u113 Z2928 113),Z7156,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z558,Z4211,Z558,Z558⟩,⟨(R u29 Z1566 29),(R (R Z4981 u12 12) u76 76),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 Z2358 109),(R Z5776 u124 124),(R u109 Z2358 109),(R u109 Z2358 109)⟩,(R Z3078 u64 64)⟩,⟨⟨(R u83 Z981 83),(R Z4544 u124 124),(R u83 Z981 83),(R u83 Z981 83)⟩,⟨Z1832,Z5194,Z1832,Z1832⟩,⟨(R u49 Z2532 49),Z6212,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3395⟩⟩,⟨⟨⟨Z160,Z3780,Z160,Z160⟩,⟨(R u24 Z1219 24),Z4798,(R u24 Z1219 24),(R u24 Z1219 24)⟩,⟨(R u104 Z2075 104),Z5363,(R u104 Z2075 104),(R u104 Z2075 104)⟩,⟨Z2781,Z6739,Z2781,Z2781⟩⟩,⟨⟨Z353,Z4044,Z353,Z353⟩,⟨Z1413,(R (R Z4930 u12 12) u76 76),Z1413,Z1413⟩,⟨Z2238,Z5571,Z2238,Z2238⟩,⟨Z2982,Z7559,Z2982,Z2982⟩⟩,⟨⟨(R Z748 u16 16),Z4256,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R Z5000 u12 12) u76 76),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u109 Z2411 109),Z5848,(R u109 Z2411 109),(R u109 Z2411 109)⟩,(R Z3207 u94 94)⟩,⟨⟨(R u24 Z1008 24),Z4615,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨Z1858,Z5228,Z1858,Z1858⟩,⟨(R u49 Z2578 49),Z6368,(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3531,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u83 Z1023 83),Z4656,(R u83 Z1023 83),(R u83 Z1023 83)⟩,⟨Z1864,Z5243,Z1864,Z1864⟩,⟨(R u113 Z2603 113),Z6392,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z166 u12 12),Z3799,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R u24 Z1226 24),Z4809,(R u24 Z1226 24),(R u24 Z1226 24)⟩,⟨(R u109 Z2110 109),Z5377,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2789,Z6799,Z2789,Z2789⟩⟩,⟨⟨(R (R Z375 u16 16) u40 40),(R (R Z4060 u12 12) u76 76),(R (R Z375 u16 16) u40 40),(R (R Z375 u16 16) u40 40)⟩,⟨Z1422,(R (R Z4935 u12 12) u76 76),Z1422,Z1422⟩,⟨Z2243,(R Z5581 u124 124),Z2243,Z2243⟩,⟨(R Z2993 u124 124),Z7715,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R u80 Z758 80),Z4300,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨Z1659,(R (R Z5006 u12 12) u76 76),Z1659,Z1659⟩,⟨(R u109 (R u103 Z2423 103) 109),(R Z5860 u124 124),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,(R Z3234 u64 64)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3618,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u93 Z1088 93),Z4704,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R Z1950 u40 40),(R Z5282 u124 124),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨Z2651,Z6541,Z2651,Z2651⟩⟩,⟨⟨(R u65 Z227 65),Z3855,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1322,Z4837,Z1322,Z1322⟩,⟨Z2164,(R Z5409 u124 124),Z2164,Z2164⟩,⟨(R u103 Z2827 103),Z6863,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4087 u12 12) u76 76),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u29 Z1469 29),(R (R Z4952 u12 12) u76 76),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R (R Z2291 u76 76) u124 124),(R Z5640 u124 124),(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,⟨Z3023,(R Z7762 u64 64),Z3023,Z3023⟩⟩,⟨⟨Z903,Z4384,Z903,Z903⟩,⟨Z1749,(R (R Z5024 u12 12) u76 76),Z1749,Z1749⟩,⟨(R u49 Z2492 49),(R Z6028 u64 64),(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3305⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3672,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1146 u94 94),(R (R Z4742 u12 12) u76 76),(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨(R u104 (R u103 Z2008 103) 104),Z5314,(R u104 (R u103 Z2008 103) 104),(R u104 (R u103 Z2008 103) 104)⟩,⟨(R u113 Z2708 113),Z6596,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z289,Z3880,Z289,Z289⟩,⟨(R Z1354 u94 94),Z4859,(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨Z2187,(R Z5470 u124 124),Z2187,Z2187⟩,⟨(R u104 Z2872 104),Z6994,(R u104 Z2872 104),(R u104 Z2872 104)⟩⟩,⟨⟨Z525,(R (R Z4119 u12 12) u76 76),Z525,Z525⟩,⟨(R u29 Z1504 29),(R (R Z4969 u12 12) u76 76),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2323 109),Z5743,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3056,(R Z7842 u64 64),Z3056,Z3056⟩⟩,⟨⟨(R Z932 u81 81),Z4455,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R u103 Z1808 103),(R (R Z5047 u12 12) u76 76),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 (R Z2521 u81 81) 113),Z6144,(R u113 (R Z2521 u81 81) 113),(R u113 (R Z2521 u81 81) 113)⟩,Z3339⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3756,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u24 Z1208 24),Z4777,(R u24 Z1208 24),(R u24 Z1208 24)⟩,⟨(R u104 (R u103 Z2062 103) 104),Z5342,(R u104 (R u103 Z2062 103) 104),(R u104 (R u103 Z2062 103) 104)⟩,⟨Z2769,Z6683,Z2769,Z2769⟩⟩,⟨⟨Z334,Z4015,Z334,Z334⟩,⟨(R u83 Z1391 83),(R Z4901 u124 124),(R u83 Z1391 83),(R u83 Z1391 83)⟩,⟨Z2223,Z5536,Z2223,Z2223⟩,⟨Z2946,(R Z7286 u64 64),Z2946,Z2946⟩⟩,⟨⟨(R Z563 u76 76),Z4227,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u93 Z1581 93),(R (R (R Z4988 u12 12) u76 76) u124 124),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2363 109),(R Z5787 u124 124),(R u109 Z2363 109),(R u109 Z2363 109)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R u83 (R Z986 u81 81) 83),Z4568,(R u83 (R Z986 u81 81) 83),(R u83 (R Z986 u81 81) 83)⟩,⟨Z1846,Z5203,Z1846,Z1846⟩,⟨(R u113 Z2552 113),Z6240,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3427⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3566,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1030,(R Z4664 u124 124),Z1030,Z1030⟩,⟨(R Z1894 u39 39),Z5249,(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨(R u113 Z2613 113),Z6500,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z188 u76 76),Z3816,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R u93 Z1281 93),Z4814,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 Z2122 109),Z5383,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R Z2810 u39 39),Z6833,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R u80 Z384 80),(R (R Z4067 u12 12) u76 76),(R u80 Z384 80),(R u80 Z384 80)⟩,⟨Z1431,(R (R Z4939 u12 12) u76 76),Z1431,Z1431⟩,⟨Z2248,Z5587,Z2248,Z2248⟩,⟨Z2997,(R Z7722 u64 64),Z2997,Z2997⟩⟩,⟨⟨(R u80 (R u78 Z806 78) 80),Z4312,(R u80 (R u78 Z806 78) 80),(R u80 (R u78 Z806 78) 80)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5010 u12 12) u76 76),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R (R Z2457 u16 16) u40 40),Z5964,(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩,Z3245⟩⟩,⟨⟨⟨Z35,Z3633,Z35,Z35⟩,⟨(R u24 Z1107 24),Z4720,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1960,Z5299,Z1960,Z1960⟩,⟨Z2661,Z6552,Z2661,Z2661⟩⟩,⟨⟨Z263,Z3861,Z263,Z263⟩,⟨Z1329,Z4843,Z1329,Z1329⟩,⟨Z2173,(R Z5415 u124 124),Z2173,Z2173⟩,⟨Z2831,Z6867,Z2831,Z2831⟩⟩,⟨⟨Z459,(R (R Z4099 u12 12) u76 76),Z459,Z459⟩,⟨(R u29 Z1475 29),(R (R Z4956 u12 12) u76 76),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2298 45),Z5666,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3042,(R Z7795 u64 64),Z3042,Z3042⟩⟩,⟨⟨Z907,Z4404,Z907,Z907⟩,⟨Z1759,(R (R Z5028 u12 12) u76 76),Z1759,Z1759⟩,⟨(R u49 Z2502 49),Z6060,(R u49 Z2502 49),(R u49 Z2502 49)⟩,Z3314⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3708,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u24 Z1157 24),(R (R Z4747 u12 12) u76 76),(R u24 Z1157 24),(R u24 Z1157 24)⟩,⟨(R u104 (R u103 Z2012 103) 104),Z5321,(R u104 (R u103 Z2012 103) 104),(R u104 (R u103 Z2012 103) 104)⟩,⟨Z2731,Z6640,Z2731,Z2731⟩⟩,⟨⟨(R u78 Z293 78),Z3885,(R u78 Z293 78),(R u78 Z293 78)⟩,⟨(R Z1359 u94 94),Z4867,(R Z1359 u94 94),(R Z1359 u94 94)⟩,⟨Z2198,Z5498,Z2198,Z2198⟩,⟨(R u104 Z2880 104),Z7019,(R u104 Z2880 104),(R u104 Z2880 104)⟩⟩,⟨⟨Z538,Z4196,Z538,Z538⟩,⟨Z1553,(R (R Z4974 u12 12) u76 76),Z1553,Z1553⟩,⟨(R u45 Z2330 45),(R Z5751 u124 124),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3066⟩,⟨⟨(R u83 Z968 83),Z4488,(R u83 Z968 83),(R u83 Z968 83)⟩,⟨Z1818,(R (R (R Z5051 u12 12) u76 76) u124 124),Z1818,Z1818⟩,⟨(R u49 Z2525 49),(R Z6168 u64 64),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3353⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3761,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u24 Z1212 24),Z4783,(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨(R u104 (R u103 Z2066 103) 104),(R Z5349 u124 124),(R u104 (R u103 Z2066 103) 104),(R u104 (R u103 Z2066 103) 104)⟩,⟨Z2774,Z6696,Z2774,Z2774⟩⟩,⟨⟨(R u103 Z341 103),Z4027,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨(R u83 Z1400 83),(R (R Z4922 u12 12) u76 76),(R u83 Z1400 83),(R u83 Z1400 83)⟩,⟨Z2230,Z5545,Z2230,Z2230⟩,⟨Z2959,(R Z7382 u64 64),Z2959,Z2959⟩⟩,⟨⟨(R u80 (R u78 Z710 78) 80),Z4239,(R u80 (R u78 Z710 78) 80),(R u80 (R u78 Z710 78) 80)⟩,⟨(R u93 Z1591 93),(R (R Z4992 u12 12) u76 76),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u45 Z2383 45),Z5801,(R u45 Z2383 45),(R u45 Z2383 45)⟩,(R Z3180 u64 64)⟩,⟨⟨(R u24 Z1001 24),Z4584,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R u104 Z1851 104),Z5207,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u113 Z2556 113),Z6272,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3462⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3582,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1042,Z4675,Z1042,Z1042⟩,⟨(R u109 (R u103 Z1911 103) 109),(R Z5255 u124 124),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u113 (R u83 Z2617 83) 113),Z6516,(R u113 (R u83 Z2617 83) 113),(R u113 (R u83 Z2617 83) 113)⟩⟩,⟨⟨(R Z192 u76 76),Z3823,(R Z192 u76 76),(R Z192 u76 76)⟩,⟨(R u93 Z1293 93),(R Z4823 u124 124),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2150,Z5397,Z2150,Z2150⟩,⟨(R u103 Z2816 103),Z6841,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R u104 Z392 104),(R (R Z4072 u12 12) u76 76),(R u104 Z392 104),(R u104 Z392 104)⟩,⟨Z1441,(R (R Z4943 u12 12) u76 76),Z1441,Z1441⟩,⟨Z2256,Z5604,Z2256,Z2256⟩,⟨Z3006,(R Z7732 u64 64),Z3006,Z3006⟩⟩,⟨⟨(R u80 (R u78 Z817 78) 80),Z4344,(R u80 (R u78 Z817 78) 80),(R u80 (R u78 Z817 78) 80)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5015 u12 12) u76 76),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R (R (R Z2461 u16 16) u40 40) u64 64),Z5992,(R (R (R Z2461 u16 16) u40 40) u64 64),(R (R (R Z2461 u16 16) u40 40) u64 64)⟩,Z3260⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3641,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1120,(R (R Z4734 u12 12) u76 76),Z1120,Z1120⟩,⟨(R u104 Z1964 104),(R Z5304 u124 124),(R u104 Z1964 104),(R u104 Z1964 104)⟩,⟨Z2673,(R Z6565 u64 64),Z2673,Z2673⟩⟩,⟨⟨Z276,Z3868,Z276,Z276⟩,⟨Z1337,Z4849,Z1337,Z1337⟩,⟨Z2177,Z5425,Z2177,Z2177⟩,⟨Z2840,(R Z6882 u64 64),Z2840,Z2840⟩⟩,⟨⟨(R u78 Z492 78),(R (R Z4105 u12 12) u76 76),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R u93 Z1490 93),(R (R Z4961 u12 12) u76 76),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2313 109),(R Z5677 u124 124),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R Z3046 u124 124),Z7824,(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨Z922,Z4420,Z922,Z922⟩,⟨Z1763,(R (R (R Z5039 u12 12) u76 76) u124 124),Z1763,Z1763⟩,⟨(R u113 Z2508 113),Z6080,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3319⟩⟩,⟨⟨⟨Z87,Z3722,Z87,Z87⟩,⟨(R u83 Z1193 83),Z4768,(R u83 Z1193 83),(R u83 Z1193 83)⟩,⟨(R u103 Z2021 103),Z5327,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2749,Z6656,Z2749,Z2749⟩⟩,⟨⟨Z317,(R (R Z3976 u12 12) u76 76),Z317,Z317⟩,⟨Z1376,Z4875,Z1376,Z1376⟩,⟨Z2210,Z5515,Z2210,Z2210⟩,⟨(R u49 Z2902 49),Z7088,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z555,Z4204,Z555,Z555⟩,⟨(R u29 Z1557 29),(R (R Z4978 u12 12) u76 76),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u45 Z2335 45),(R Z5771 u124 124),(R u45 Z2335 45),(R u45 Z2335 45)⟩,(R Z3073 u64 64)⟩,⟨⟨(R u83 Z972 83),Z4528,(R u83 Z972 83),(R u83 Z972 83)⟩,⟨Z1826,(R (R (R Z5055 u12 12) u76 76) u124 124),Z1826,Z1826⟩,⟨(R u49 Z2529 49),Z6196,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3375⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3765,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u24 Z1216 24),Z4789,(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨(R u104 Z2072 104),Z5357,(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨Z2778,(R Z6712 u64 64),Z2778,Z2778⟩⟩,⟨⟨(R u103 Z345 103),(R Z4039 u124 124),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R u83 Z1404 83),(R (R Z4926 u12 12) u76 76),(R u83 Z1404 83),(R u83 Z1404 83)⟩,⟨Z2235,Z5552,Z2235,Z2235⟩,⟨Z2970,(R Z7521 u64 64),Z2970,Z2970⟩⟩,⟨⟨(R Z745 u16 16),Z4247,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u93 Z1595 93),(R (R Z4997 u12 12) u76 76),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u45 Z2395 45),Z5841,(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3195⟩,⟨⟨Z1005,Z4603,Z1005,Z1005⟩,⟨(R u104 Z1855 104),Z5221,(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨Z2575,(R Z6292 u64 64),Z2575,Z2575⟩,Z3488⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3596,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u93 Z1076 93),(R Z4684 u124 124),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1943,(R Z5274 u124 124),Z1943,Z1943⟩,⟨Z2647,(R Z6529 u64 64),Z2647,Z2647⟩⟩,⟨⟨(R u1 Z206 1),Z3848,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1309,Z4827,Z1309,Z1309⟩,⟨Z2156,Z5403,Z2156,Z2156⟩,⟨Z2820,Z6850,Z2820,Z2820⟩⟩,⟨⟨(R u1 Z420 1),(R (R Z4080 u12 12) u76 76),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R (R Z1463 u76 76) u124 124),(R (R Z4948 u12 12) u76 76),(R (R Z1463 u76 76) u124 124),(R (R Z1463 u76 76) u124 124)⟩,⟨Z2269,Z5611,Z2269,Z2269⟩,⟨Z3016,Z7748,Z3016,Z3016⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4356,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1734,(R (R Z5019 u12 12) u76 76),Z1734,Z1734⟩,⟨(R u80 Z2480 80),Z6012,(R u80 Z2480 80),(R u80 Z2480 80)⟩,Z3293⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3649,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1140,(R (R Z4738 u12 12) u76 76),Z1140,Z1140⟩,⟨Z1975,Z5309,Z1975,Z1975⟩,⟨(R Z2678 u124 124),Z6580,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R u78 Z284 78),Z3876,(R u78 Z284 78),(R u78 Z284 78)⟩,⟨Z1347,Z4855,Z1347,Z1347⟩,⟨Z2183,Z5439,Z2183,Z2183⟩,⟨(R u24 Z2853 24),Z6927,(R u24 Z2853 24),(R u24 Z2853 24)⟩⟩,⟨⟨(R u78 Z504 78),(R (R (R Z4111 u12 12) u76 76) u124 124),(R u78 Z504 78),(R u78 Z504 78)⟩,⟨(R u93 Z1497 93),(R (R Z4965 u12 12) u76 76),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2318 109),Z5723,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R Z3050 u124 124),Z7830,(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨Z926,Z4435,Z926,Z926⟩,⟨(R Z1788 u39 39),(R (R Z5043 u12 12) u76 76),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2513 113),Z6116,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3326⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3730,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u24 Z1204 24),Z4772,(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨(R u104 (R u103 Z2058 103) 104),Z5335,(R u104 (R u103 Z2058 103) 104),(R u104 (R u103 Z2058 103) 104)⟩,⟨Z2757,(R Z6672 u64 64),Z2757,Z2757⟩⟩,⟨⟨(R Z325 u39 39),Z3996,(R Z325 u39 39),(R Z325 u39 39)⟩,⟨(R Z1384 u19 19),Z4888,(R Z1384 u19 19),(R Z1384 u19 19)⟩,⟨Z2218,Z5526,Z2218,Z2218⟩,⟨(R u113 Z2933 113),(R Z7157 u64 64),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z559 u76 76),Z4212,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u29 Z1567 29),(R (R Z4982 u12 12) u76 76),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 (R u78 Z2359 78) 109),(R Z5780 u124 124),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨(R u83 Z982 83),Z4548,(R u83 Z982 83),(R u83 Z982 83)⟩,⟨Z1833,Z5195,Z1833,Z1833⟩,⟨Z2548,Z6216,Z2548,Z2548⟩,Z3413⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3793,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u24 Z1220 24),Z4799,(R u24 Z1220 24),(R u24 Z1220 24)⟩,⟨(R u104 Z2076 104),Z5367,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨Z2782,Z6741,Z2782,Z2782⟩⟩,⟨⟨Z354,Z4048,Z354,Z354⟩,⟨Z1414,(R (R Z4931 u12 12) u76 76),Z1414,Z1414⟩,⟨Z2239,Z5573,Z2239,Z2239⟩,⟨Z2989,(R Z7565 u64 64),Z2989,Z2989⟩⟩,⟨⟨Z750,Z4273,Z750,Z750⟩,⟨(R u80 Z1638 80),(R (R Z5001 u12 12) u76 76),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z5852,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,(R Z3208 u94 94)⟩,⟨⟨Z1009,Z4616,Z1009,Z1009⟩,⟨Z1859,Z5229,Z1859,Z1859⟩,⟨(R u49 Z2586 49),Z6376,(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3495⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35762 ok35762)
